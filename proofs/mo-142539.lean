import OMAStatements.S_mo_142539

open OMA.S_mo_142539

namespace OMA.S_mo_142539_Proof

/-! ### Section 1: Abelian Group, Alternating Sign, and Finite Sum Lemmas -/

private theorem ab_add_zero (G : AbGroup) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_neg (G : AbGroup) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.neg_add_cancel]

private theorem ab_add_left_cancel (G : AbGroup) {a b c : G.Carrier}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.neg_add_cancel, G.zero_add, G.zero_add] at h1
  exact h1

private theorem ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  apply ab_add_left_cancel G (a := G.zero)
  rw [ab_add_neg, G.zero_add]

private theorem ab_neg_neg (G : AbGroup) (a : G.Carrier) : G.neg (G.neg a) = a := by
  apply ab_add_left_cancel G (a := G.neg a)
  rw [ab_add_neg, G.neg_add_cancel]

private theorem ab_neg_add (G : AbGroup) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply ab_add_left_cancel G (a := G.add a b)
  rw [ab_add_neg]
  symm
  calc
    G.add (G.add a b) (G.add (G.neg a) (G.neg b))
      = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := by
        rw [← G.add_assoc b, G.add_comm b (G.neg a), G.add_assoc]
    _ = G.add a (G.add (G.neg a) G.zero) := by rw [ab_add_neg]
    _ = G.add a (G.neg a) := by rw [ab_add_zero]
    _ = G.zero := ab_add_neg G a

private theorem ab_add_four (G : AbGroup) (a b c d : G.Carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  calc
    G.add (G.add a b) (G.add c d)
      = G.add a (G.add b (G.add c d)) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.add b c) d) := by rw [← G.add_assoc b c d]
    _ = G.add a (G.add (G.add c b) d) := by rw [G.add_comm b c]
    _ = G.add a (G.add c (G.add b d)) := by rw [G.add_assoc c b d]
    _ = G.add (G.add a c) (G.add b d) := (G.add_assoc _ _ _).symm

private theorem ab_map_neg {G H : AbGroup} (f : G.Carrier → H.Carrier)
    (hzero : f G.zero = H.zero) (hadd : ∀ x y, f (G.add x y) = H.add (f x) (f y))
    (x : G.Carrier) : f (G.neg x) = H.neg (f x) := by
  apply ab_add_left_cancel H (a := f x)
  rw [← hadd, ab_add_neg, hzero, ab_add_neg]

private theorem altSign_zero (G : AbGroup) (i : Nat) : altSign G i G.zero = G.zero := by
  unfold altSign
  split
  · rfl
  · exact ab_neg_zero G

private theorem altSign_succ (G : AbGroup) (i : Nat) (x : G.Carrier) :
    altSign G (i + 1) x = G.neg (altSign G i x) := by
  unfold altSign
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, ab_neg_neg]

private theorem altSign_add (G : AbGroup) (i : Nat) (x y : G.Carrier) :
    altSign G i (G.add x y) = G.add (altSign G i x) (altSign G i y) := by
  unfold altSign
  split
  · rfl
  · exact ab_neg_add G x y

private theorem altSign_map {G H : AbGroup} (f : G.Carrier → H.Carrier)
    (hzero : f G.zero = H.zero) (hadd : ∀ x y, f (G.add x y) = H.add (f x) (f y))
    (i : Nat) (x : G.Carrier) : f (altSign G i x) = altSign H i (f x) := by
  unfold altSign
  split
  · rfl
  · exact ab_map_neg f hzero hadd x

private theorem finSum_congr (G : AbGroup) :
    ∀ {n : Nat} {f g : Fin n → G.Carrier}, (∀ i, f i = g i) → finSum G n f = finSum G n g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [finSum]
    rw [finSum_congr G (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSum_zero (G : AbGroup) :
    ∀ (n : Nat), finSum G n (fun _ => G.zero) = G.zero
  | 0 => rfl
  | k + 1 => by
    simp only [finSum]
    rw [finSum_zero G k, G.zero_add]

private theorem finSum_add (G : AbGroup) :
    ∀ (n : Nat) (f g : Fin n → G.Carrier),
      finSum G n (fun i => G.add (f i) (g i)) = G.add (finSum G n f) (finSum G n g)
  | 0, _, _ => (G.zero_add G.zero).symm
  | k + 1, f, g => by
    simp only [finSum]
    rw [finSum_add G k]
    exact ab_add_four G _ _ _ _

private theorem finSum_map {G H : AbGroup} (φ : G.Carrier → H.Carrier)
    (hzero : φ G.zero = H.zero) (hadd : ∀ x y, φ (G.add x y) = H.add (φ x) (φ y)) :
    ∀ (n : Nat) (f : Fin n → G.Carrier), φ (finSum G n f) = finSum H n (fun i => φ (f i))
  | 0, _ => hzero
  | k + 1, f => by
    simp only [finSum]
    rw [hadd, finSum_map φ hzero hadd k]

private theorem finSum_swap (G : AbGroup) :
    ∀ (m n : Nat) (f : Fin m → Fin n → G.Carrier),
      finSum G m (fun i => finSum G n (fun j => f i j)) =
      finSum G n (fun j => finSum G m (fun i => f i j))
  | 0, n, _ => (finSum_zero G n).symm
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_swap G m n, ← finSum_add G n]

private theorem finSum_single (G : AbGroup) :
    ∀ {n : Nat} (j : Fin n) (f : Fin n → G.Carrier),
      (∀ i : Fin n, i ≠ j → f i = G.zero) → finSum G n f = f j
  | 0, j, _, _ => nomatch j
  | k + 1, j, f, h => by
    simp only [finSum]
    by_cases hjk : j.val = k
    · have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
      have hpre : finSum G k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = G.zero := by
        rw [finSum_congr G (g := fun _ => G.zero), finSum_zero]
        intro i
        apply h
        intro heq
        have hv : i.val = j.val := @congrArg (Fin (k + 1)) Nat _ _ Fin.val heq
        omega
      rw [hpre, G.zero_add, hj]
    · have hjlt : j.val < k := by omega
      have hlast : f ⟨k, Nat.lt_succ_self k⟩ = G.zero := by
        apply h
        intro heq
        have hv : k = j.val := @congrArg (Fin (k + 1)) Nat _ _ Fin.val heq
        exact hjk hv.symm
      rw [hlast, ab_add_zero]
      exact finSum_single G ⟨j.val, hjlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hi => by
        apply h
        intro heq
        apply hi
        have hv : i.val = j.val := @congrArg (Fin (k + 1)) Nat _ _ Fin.val heq
        exact Fin.ext hv)

private theorem finSum_pair_cancel (G : AbGroup) :
    ∀ {n : Nat} (j : Fin n) (hj : j.val + 1 < n) (f : Fin n → G.Carrier),
      f ⟨j.val + 1, hj⟩ = G.neg (f j) →
      (∀ i : Fin n, i.val ≠ j.val → i.val ≠ j.val + 1 → f i = G.zero) →
      finSum G n f = G.zero
  | 0, j, _, _, _, _ => nomatch j
  | k + 1, j, hj, f, hpair, hother => by
    simp only [finSum]
    by_cases hlast : j.val + 1 = k
    · have hjlt : j.val < k := by omega
      have hpre : finSum G k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = f j := by
        have hs := finSum_single G ⟨j.val, hjlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hi => by
          apply hother
          · intro heq; exact hi (Fin.ext heq)
          · intro heq; have := i.isLt; dsimp at heq; omega)
        exact hs
      have hlast_eq : f ⟨k, Nat.lt_succ_self k⟩ = G.neg (f j) := by
        have hfk : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = ⟨j.val + 1, hj⟩ := Fin.ext hlast.symm
        rw [hfk, hpair]
      rw [hpre, hlast_eq, ab_add_neg]
    · have hj1lt : j.val + 1 < k := by omega
      have hfk : f ⟨k, Nat.lt_succ_self k⟩ = G.zero := by
        apply hother <;> dsimp <;> omega
      rw [hfk, ab_add_zero]
      exact finSum_pair_cancel G ⟨j.val, by omega⟩ hj1lt
        (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hpair
        (fun i h1 h2 => hother ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ h1 h2)

private theorem altSum_congr (G : AbGroup) {n : Nat} {f g : Fin n → G.Carrier}
    (h : ∀ i, f i = g i) : altSum G n f = altSum G n g :=
  finSum_congr G (fun i => by rw [h i])

private theorem altSum_map {G H : AbGroup} (φ : G.Carrier → H.Carrier)
    (hzero : φ G.zero = H.zero) (hadd : ∀ x y, φ (G.add x y) = H.add (φ x) (φ y))
    (n : Nat) (f : Fin n → G.Carrier) :
    φ (altSum G n f) = altSum H n (fun i => φ (f i)) := by
  unfold altSum
  rw [finSum_map φ hzero hadd]
  exact finSum_congr H (fun i => altSign_map φ hzero hadd i.val (f i))

private theorem altSum_zero_of_all_zero (G : AbGroup) {n : Nat} {f : Fin n → G.Carrier}
    (h : ∀ i, f i = G.zero) : altSum G n f = G.zero := by
  unfold altSum
  rw [finSum_congr G (fun i => by rw [h i, altSign_zero]), finSum_zero]

private theorem finSum_shift_zero (G : AbGroup) :
    ∀ (n : Nat) (f : Fin (n + 1) → G.Carrier),
      f ⟨0, Nat.zero_lt_succ n⟩ = G.zero →
      finSum G (n + 1) f = finSum G n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  | 0, f, h0 => by
    simp only [finSum]
    rw [G.zero_add, h0]
  | k + 1, f, h0 => by
    change G.add (finSum G (k + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                 (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
           G.add (finSum G k (fun i => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩))
                 (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
    rw [finSum_shift_zero G k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) h0]

private theorem finSum_drop_last (G : AbGroup) (n : Nat) (f : Fin (n + 1) → G.Carrier)
    (hlast : f ⟨n, Nat.lt_succ_self n⟩ = G.zero) :
    finSum G (n + 1) f = finSum G n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
  simp only [finSum]
  rw [hlast, ab_add_zero]

private theorem altSum_double_cancel (G : AbGroup) (n : Nat)
    (f : Fin (n + 2) → Fin (n + 1) → G.Carrier)
    (hsym : ∀ (i : Fin (n + 2)) (j : Fin (n + 1)) (h : j.val < i.val),
      f i j = f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (n + 1))⟩ ⟨i.val - 1, by omega⟩) :
    altSum G (n + 2) (fun i => altSum G (n + 1) (fun j => f i j)) = G.zero := by
  let F : Fin (n + 2) → Fin (n + 1) → G.Carrier :=
    fun i j => altSign G i.val (altSign G j.val (f i j))
  have hpush : altSum G (n + 2) (fun i => altSum G (n + 1) (fun j => f i j)) =
      finSum G (n + 2) (fun i => finSum G (n + 1) (fun j => F i j)) := by
    unfold altSum
    apply finSum_congr G
    intro i
    exact finSum_map (altSign G i.val) (altSign_zero G i.val) (altSign_add G i.val) (n + 1) _
  rw [hpush]
  let L : Fin (n + 2) → Fin (n + 1) → G.Carrier :=
    fun i j => if j.val < i.val then F i j else G.zero
  let U : Fin (n + 2) → Fin (n + 1) → G.Carrier :=
    fun i j => if i.val ≤ j.val then F i j else G.zero
  have hsplit : finSum G (n + 2) (fun i => finSum G (n + 1) (fun j => F i j)) =
      G.add (finSum G (n + 2) (fun i => finSum G (n + 1) (fun j => L i j)))
            (finSum G (n + 2) (fun i => finSum G (n + 1) (fun j => U i j))) := by
    rw [← finSum_add G (n + 2)]
    apply finSum_congr G
    intro i
    rw [← finSum_add G (n + 1)]
    apply finSum_congr G
    intro j
    dsimp only [L, U]
    by_cases h : j.val < i.val
    · have h' : ¬ (i.val ≤ j.val) := by omega
      rw [if_pos h, if_neg h', ab_add_zero]
    · have h' : i.val ≤ j.val := by omega
      rw [if_neg h, if_pos h', G.zero_add]
  rw [hsplit]
  have hL_shift :
      finSum G (n + 2) (fun i => finSum G (n + 1) (fun j => L i j)) =
      finSum G (n + 1) (fun i' => finSum G (n + 1) (fun j => L ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ j)) := by
    apply finSum_shift_zero G (n + 1)
    rw [finSum_congr G (g := fun _ => G.zero), finSum_zero]
    intro j
    dsimp only [L]
    have h0 : ¬ (j.val < 0) := by omega
    rw [if_neg h0]
  have hU_drop :
      finSum G (n + 2) (fun i => finSum G (n + 1) (fun j => U i j)) =
      finSum G (n + 1) (fun i => finSum G (n + 1) (fun j => U ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) := by
    apply finSum_drop_last G (n + 1)
    rw [finSum_congr G (g := fun _ => G.zero), finSum_zero]
    intro j
    dsimp only [U]
    have hlast : ¬ (n + 1 ≤ j.val) := by omega
    rw [if_neg hlast]
  rw [hL_shift, hU_drop, finSum_swap G (n + 1) (n + 1) (fun i' j => L ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ j)]
  rw [← finSum_add G (n + 1)]
  rw [finSum_congr G (g := fun _ => G.zero), finSum_zero]
  intro j
  rw [← finSum_add G (n + 1)]
  rw [finSum_congr G (g := fun _ => G.zero), finSum_zero]
  intro i'
  dsimp only [L, U, F]
  by_cases hji : j.val ≤ i'.val
  · have h1 : j.val < i'.val + 1 := by omega
    rw [if_pos h1, if_pos hji]
    have hsym' := hsym ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ j h1
    have hsub : (⟨(i'.val + 1) - 1, by omega⟩ : Fin (n + 1)) = i' := Fin.ext (by simp)
    rw [hsub] at hsym'
    rw [hsym', altSign_succ]
    have hcomm_sign : ∀ (a b : Nat) (x : G.Carrier),
        altSign G a (altSign G b x) = altSign G b (altSign G a x) := by
      intro a b x
      unfold altSign
      split <;> split <;> rfl
    rw [hcomm_sign i'.val j.val, G.neg_add_cancel]
  · have h1 : ¬ (j.val < i'.val + 1) := by omega
    rw [if_neg h1, if_neg hji, G.zero_add]

/-! ### Section 2: Cosimplicial Identities in Delta -/

private theorem deltaHom_ext {m n : Nat} {α β : DeltaHom m n}
    (h : ∀ x : Fin (m + 1), α.fn x = β.fn x) : α = β := by
  cases α
  cases β
  congr
  funext x
  exact h x

private theorem deltaHom_comp_id {m n : Nat} (α : DeltaHom m n) :
    DeltaHom.comp α (DeltaHom.id m) = α :=
  deltaHom_ext (fun _ => rfl)

private theorem deltaHom_id_comp {m n : Nat} (α : DeltaHom m n) :
    DeltaHom.comp (DeltaHom.id n) α = α :=
  deltaHom_ext (fun _ => rfl)

private theorem deltaHom_comp_assoc {k l m n : Nat}
    (h : DeltaHom m n) (g : DeltaHom l m) (f : DeltaHom k l) :
    DeltaHom.comp (DeltaHom.comp h g) f = DeltaHom.comp h (DeltaHom.comp g f) :=
  deltaHom_ext (fun _ => rfl)

private theorem coface_val (n : Nat) (i : Fin (n + 2)) (x : Fin (n + 1)) :
    ((coface n i).fn x).val = if x.val < i.val then x.val else x.val + 1 := by
  dsimp only [coface]
  split <;> rfl

private theorem codegen_val (n : Nat) (j : Fin (n + 1)) (x : Fin (n + 2)) :
    ((codegen n j).fn x).val = if x.val ≤ j.val then x.val else x.val - 1 := by
  dsimp only [codegen]
  split <;> rfl

private theorem coface_coface (n : Nat) (i : Fin (n + 3)) (j : Fin (n + 2)) (hji : j.val < i.val) :
    DeltaHom.comp (coface (n + 1) i) (coface n j) =
    DeltaHom.comp (coface (n + 1) ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (n + 2))⟩)
                  (coface n ⟨i.val - 1, by omega⟩) := by
  apply deltaHom_ext
  intro x
  apply Fin.ext
  dsimp only [DeltaHom.comp]
  rw [coface_val, coface_val, coface_val, coface_val]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp at * <;> omega

private theorem codegen_coface_lt (k : Nat) (j : Fin (k + 2)) (i : Fin (k + 3)) (hij : i.val < j.val) :
    DeltaHom.comp (codegen (k + 1) j) (coface (k + 1) i) =
    DeltaHom.comp (coface k ⟨i.val, by omega⟩) (codegen k ⟨j.val - 1, by omega⟩) := by
  apply deltaHom_ext
  intro x
  apply Fin.ext
  dsimp only [DeltaHom.comp]
  rw [codegen_val, coface_val, coface_val, codegen_val]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp at * <;> omega

private theorem codegen_coface_eq (k : Nat) (j : Fin (k + 1)) :
    DeltaHom.comp (codegen k j) (coface k ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = DeltaHom.id k := by
  apply deltaHom_ext
  intro x
  apply Fin.ext
  dsimp only [DeltaHom.comp, DeltaHom.id]
  rw [codegen_val, coface_val]
  split <;> split <;> simp at * <;> omega

private theorem codegen_coface_succ (k : Nat) (j : Fin (k + 1)) :
    DeltaHom.comp (codegen k j) (coface k ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = DeltaHom.id k := by
  apply deltaHom_ext
  intro x
  apply Fin.ext
  dsimp only [DeltaHom.comp, DeltaHom.id]
  rw [codegen_val, coface_val]
  split <;> split <;> simp at * <;> omega

private theorem codegen_coface_gt (k : Nat) (j : Fin (k + 2)) (i : Fin (k + 3)) (hij : j.val + 1 < i.val) :
    DeltaHom.comp (codegen (k + 1) j) (coface (k + 1) i) =
    DeltaHom.comp (coface k ⟨i.val - 1, by omega⟩) (codegen k ⟨j.val, by omega⟩) := by
  apply deltaHom_ext
  intro x
  apply Fin.ext
  dsimp only [DeltaHom.comp]
  rw [codegen_val, coface_val, coface_val, codegen_val]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp at * <;> omega

private theorem isDegenerate_codegen (k : Nat) (j : Fin (k + 1)) :
    IsDegenerate (codegen k j) := by
  refine ⟨j, ?_⟩
  apply Fin.ext
  rw [codegen_val, codegen_val]
  split <;> split <;> simp at * <;> omega

private theorem isDegenerate_comp_left {k m n : Nat} (γ : DeltaHom m n) {α : DeltaHom k m}
    (h : IsDegenerate α) : IsDegenerate (DeltaHom.comp γ α) := by
  rcases h with ⟨i, hi⟩
  exact ⟨i, congrArg γ.fn hi⟩

private theorem degen_factors_codegen {k m : Nat} {α : DeltaHom (k + 1) m} (h : IsDegenerate α) :
    ∃ (j : Fin (k + 1)) (β : DeltaHom k m), α = DeltaHom.comp β (codegen k j) := by
  rcases h with ⟨j, hj⟩
  let β : DeltaHom k m := {
    fn := fun t =>
      if ht : t.val ≤ j.val then
        α.fn ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
      else
        α.fn ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩
    mono := fun a b hab => by
      split <;> split
      · exact α.mono _ _ (by simp; omega)
      · exact α.mono _ _ (by simp; omega)
      · omega
      · exact α.mono _ _ (by simp; omega)
  }
  refine ⟨j, β, deltaHom_ext fun x => ?_⟩
  dsimp only [DeltaHom.comp, β]
  by_cases hx : x.val ≤ j.val
  · have hcg : ((codegen k j).fn x).val = x.val := by rw [codegen_val, if_pos hx]
    have hle : ((codegen k j).fn x).val ≤ j.val := by omega
    rw [dif_pos hle]
    congr 1
    exact Fin.ext hcg.symm
  · have hcg : ((codegen k j).fn x).val = x.val - 1 := by rw [codegen_val, if_neg hx]
    by_cases hx1 : x.val - 1 ≤ j.val
    · have hle : ((codegen k j).fn x).val ≤ j.val := by omega
      rw [dif_pos hle]
      have hxj : x.val = j.val + 1 := by omega
      have h2 : (⟨((codegen k j).fn x).val, Nat.lt_succ_of_lt ((codegen k j).fn x).isLt⟩ : Fin (k + 2)) =
          ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext (by dsimp; omega)
      have h1 : x = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := Fin.ext hxj
      rw [h2, h1, hj]
    · have hgt : ¬ (((codegen k j).fn x).val ≤ j.val) := by omega
      rw [dif_neg hgt]
      congr 1
      exact Fin.ext (by dsimp; omega)

/-! ### Section 3: Proof of Question 1 (Dual Dold-Kan Isomorphism) -/

private theorem cochainDiff_norm (A : CosimplicialAb) (k : Nat) (a : (A.obj k).Carrier)
    (ha : IsNormalisedCochain A k a) :
    IsNormalisedCochain A (k + 1) (cochainDiff A k a) := by
  cases k with
  | zero =>
    intro j
    have hj0 : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    rw [hj0]
    unfold cochainDiff
    rw [altSum_map (A.map (codegen 0 ⟨0, Nat.zero_lt_succ 0⟩)) (A.map_zero _) (A.map_add _)]
    unfold altSum
    simp only [finSum, altSign]
    rw [if_pos trivial, if_neg (by decide)]
    rw [← A.map_comp, ← A.map_comp]
    have h0 := codegen_coface_eq 0 ⟨0, Nat.zero_lt_succ 0⟩
    have h1 := codegen_coface_succ 0 ⟨0, Nat.zero_lt_succ 0⟩
    rw [h0, h1, A.map_id, (A.obj 0).zero_add, ab_add_neg]
  | succ k' =>
    intro j
    unfold cochainDiff
    rw [altSum_map (A.map (codegen (k' + 1) j)) (A.map_zero _) (A.map_add _)]
    unfold altSum
    apply finSum_pair_cancel (A.obj (k' + 1)) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Nat.succ_lt_succ j.isLt)
    · dsimp only
      rw [altSign_succ]
      congr 2
      rw [← A.map_comp, ← A.map_comp, codegen_coface_eq, codegen_coface_succ]
    · intro i hne1 hne2
      dsimp only at hne1 hne2 ⊢
      rw [← A.map_comp]
      by_cases hilt : i.val < j.val
      · rw [codegen_coface_lt k' j i hilt, A.map_comp, ha ⟨j.val - 1, by omega⟩, A.map_zero, altSign_zero]
      · have higt : j.val + 1 < i.val := by omega
        rw [codegen_coface_gt k' j i higt, A.map_comp, ha ⟨j.val, by omega⟩, A.map_zero, altSign_zero]

private theorem cochainDiff_sq_zero (A : CosimplicialAb) (k : Nat) (a : (A.obj k).Carrier) :
    cochainDiff A (k + 1) (cochainDiff A k a) = (A.obj (k + 2)).zero := by
  unfold cochainDiff
  have hpush : altSum (A.obj (k + 2)) (k + 3)
      (fun i => A.map (coface (k + 1) i) (altSum (A.obj (k + 1)) (k + 2) (fun j => A.map (coface k j) a))) =
      altSum (A.obj (k + 2)) (k + 3)
      (fun i => altSum (A.obj (k + 2)) (k + 2) (fun j => A.map (DeltaHom.comp (coface (k + 1) i) (coface k j)) a)) := by
    apply altSum_congr
    intro i
    rw [altSum_map (A.map (coface (k + 1) i)) (A.map_zero _) (A.map_add _)]
    apply altSum_congr
    intro j
    rw [A.map_comp]
  rw [hpush]
  apply altSum_double_cancel (A.obj (k + 2)) (k + 1)
  intro i j hji
  rw [coface_coface k i j hji]

private theorem totDiffEval_degen (A : CosimplicialAb) (k : Nat) (Φ : TotCochain A k)
    (m : Nat) (α : DeltaHom (k + 1) m) (hα : IsDegenerate α) :
    totDiffEval A Φ m α = (A.obj m).zero := by
  rcases degen_factors_codegen hα with ⟨j, β, rfl⟩
  unfold totDiffEval altSum
  apply finSum_pair_cancel (A.obj m) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Nat.succ_lt_succ j.isLt)
  · dsimp only
    rw [altSign_succ]
    congr 2
    rw [deltaHom_comp_assoc, deltaHom_comp_assoc, codegen_coface_eq, codegen_coface_succ]
  · intro i hne1 hne2
    dsimp only at hne1 hne2 ⊢
    cases k with
    | zero =>
      have := j.isLt
      have := i.isLt
      omega
    | succ k' =>
      rw [deltaHom_comp_assoc]
      by_cases hilt : i.val < j.val
      · rw [codegen_coface_lt k' j i hilt, ← deltaHom_comp_assoc]
        rw [Φ.vanish_degen m _ (isDegenerate_comp_left _ (isDegenerate_codegen k' ⟨j.val - 1, by omega⟩)),
            altSign_zero]
      · have higt : j.val + 1 < i.val := by omega
        rw [codegen_coface_gt k' j i higt, ← deltaHom_comp_assoc]
        rw [Φ.vanish_degen m _ (isDegenerate_comp_left _ (isDegenerate_codegen k' ⟨j.val, by omega⟩)),
            altSign_zero]

private theorem totDiffEval_natural (A : CosimplicialAb) (k : Nat) (Φ : TotCochain A k)
    (m m' : Nat) (γ : DeltaHom m m') (α : DeltaHom (k + 1) m) :
    totDiffEval A Φ m' (DeltaHom.comp γ α) = A.map γ (totDiffEval A Φ m α) := by
  unfold totDiffEval
  rw [altSum_map (A.map γ) (A.map_zero γ) (A.map_add γ)]
  apply altSum_congr
  intro i
  rw [deltaHom_comp_assoc, Φ.natural]

private def totToNorm (A : CosimplicialAb) (k : Nat) (Φ : TotCochain A k) : NormCochain A k :=
  ⟨Φ.eval k (DeltaHom.id k), by
    cases k with
    | zero => trivial
    | succ k' =>
      intro j
      rw [← Φ.natural (codegen k' j) (DeltaHom.id (k' + 1)), deltaHom_comp_id]
      exact Φ.vanish_degen k' (codegen k' j) (isDegenerate_codegen k' j)⟩

private def normToTot (A : CosimplicialAb) (k : Nat) (a : NormCochain A k) : TotCochain A k where
  eval := fun _ α => A.map α a.val
  vanish_degen := fun _ α hα => by
    cases k with
    | zero =>
      rcases hα with ⟨i, _⟩
      exact nomatch i
    | succ k' =>
      rcases degen_factors_codegen hα with ⟨j, β, rfl⟩
      rw [A.map_comp, a.property j, A.map_zero]
  natural := fun γ α => A.map_comp γ α a.val

private theorem totCochain_ext {A : CosimplicialAb} {k : Nat} {Φ Ψ : TotCochain A k}
    (h : ∀ m α, Φ.eval m α = Ψ.eval m α) : Φ = Ψ := by
  cases Φ
  cases Ψ
  congr
  funext m α
  exact h m α

private theorem proof_Q1 (A : CosimplicialAb) :
    (∀ k a, IsNormalisedCochain A k a → IsNormalisedCochain A (k + 1) (cochainDiff A k a)) ∧
    (∀ k a, cochainDiff A (k + 1) (cochainDiff A k a) = (A.obj (k + 2)).zero) ∧
    (∀ k (Φ : TotCochain A k),
      (∀ m α, IsDegenerate α → totDiffEval A Φ m α = (A.obj m).zero) ∧
      (∀ m m' (γ : DeltaHom m m') (α : DeltaHom (k + 1) m),
        totDiffEval A Φ m' (DeltaHom.comp γ α) = A.map γ (totDiffEval A Φ m α))) ∧
    (∀ k,
      ∃ (toNorm : TotCochain A k → NormCochain A k)
        (ofNorm : NormCochain A k → TotCochain A k),
        (∀ Φ, ofNorm (toNorm Φ) = Φ) ∧
        (∀ a, toNorm (ofNorm a) = a) ∧
        (∀ Φ, (toNorm Φ).val = Φ.eval k (DeltaHom.id k)) ∧
        (∀ (a b : NormCochain A k) (ab : NormCochain A k),
          ab.val = (A.obj k).add a.val b.val →
          ∀ m α, (ofNorm ab).eval m α = (A.obj m).add ((ofNorm a).eval m α) ((ofNorm b).eval m α)) ∧
        (∀ Φ, totDiffEval A Φ (k + 1) (DeltaHom.id (k + 1)) =
              cochainDiff A k (toNorm Φ).val)) := by
  refine ⟨cochainDiff_norm A, cochainDiff_sq_zero A,
    fun k Φ => ⟨totDiffEval_degen A k Φ, totDiffEval_natural A k Φ⟩, fun k => ?_⟩
  refine ⟨totToNorm A k, normToTot A k, ?_, ?_, ?_, ?_, ?_⟩
  · intro Φ
    apply totCochain_ext
    intro m α
    dsimp only [normToTot, totToNorm]
    rw [← Φ.natural α (DeltaHom.id k), deltaHom_comp_id]
  · intro a
    apply Subtype.ext
    dsimp only [totToNorm, normToTot]
    exact A.map_id k a.val
  · intro _
    rfl
  · intro a b ab hab m α
    dsimp only [normToTot]
    rw [hab, A.map_add]
  · intro Φ
    unfold totDiffEval cochainDiff
    apply altSum_congr
    intro i
    dsimp only [totToNorm]
    rw [deltaHom_id_comp, ← Φ.natural (coface k i) (DeltaHom.id k), deltaHom_comp_id]

/-! ### Section 4: Proof of Question 2 (Cosimplicial Simplicial Abelian Groups) -/

private def horizSlice (M : CosimpSimpAb) (q : Nat) : CosimplicialAb where
  obj := fun p => M.obj p q
  map := fun α => M.cmap α
  map_zero := fun α => M.cmap_zero α
  map_add := fun α => M.cmap_add α
  map_id := fun p => M.cmap_id p q
  map_comp := fun γ α => M.cmap_comp γ α

private theorem proof_Q2 (M : CosimpSimpAb) :
    (∀ p q,
      ∃ (f : { x : (M.obj p q).Carrier // IsVertNorm M p q x ∧ IsHorizNorm M p q x } →
             { x : (M.obj p q).Carrier // IsHorizNorm M p q x ∧ IsVertNorm M p q x })
        (g : { x : (M.obj p q).Carrier // IsHorizNorm M p q x ∧ IsVertNorm M p q x } →
             { x : (M.obj p q).Carrier // IsVertNorm M p q x ∧ IsHorizNorm M p q x }),
        (∀ u, g (f u) = u) ∧ (∀ v, f (g v) = v) ∧ (∀ u, (f u).val = u.val)) ∧
    (∀ p q x, IsHorizNorm M p q x → IsVertNorm M p q x →
      IsHorizNorm M (p + 1) q (hDiff M p q x) ∧ IsVertNorm M (p + 1) q (hDiff M p q x)) ∧
    (∀ p q x, IsHorizNorm M p (q + 1) x → IsVertNorm M p (q + 1) x →
      IsHorizNorm M p q (vDiff M p q x) ∧ IsVertNorm M p q (vDiff M p q x)) ∧
    (∀ p q x, hDiff M (p + 1) q (hDiff M p q x) = (M.obj (p + 2) q).zero) ∧
    (∀ p q x, IsVertNorm M p (q + 2) x →
      vDiff M p q (vDiff M p (q + 1) x) = (M.obj p q).zero) ∧
    (∀ p q x,
      hDiff M p q (vDiff M p q x) = vDiff M (p + 1) q (hDiff M p (q + 1) x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    exact ⟨fun u => ⟨u.val, u.property.2, u.property.1⟩,
           fun v => ⟨v.val, v.property.2, v.property.1⟩,
           fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · intro p q x hh hv
    constructor
    · have hh' : IsNormalisedCochain (horizSlice M q) p x := by cases p <;> exact hh
      exact cochainDiff_norm (horizSlice M q) p x hh'
    · cases q with
      | zero => trivial
      | succ q' =>
        intro i
        unfold hDiff
        rw [altSum_map (M.smap (coface q' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
              (M.smap_zero _) (M.smap_add _)]
        apply altSum_zero_of_all_zero
        intro j
        rw [← M.cmap_smap, hv i, M.cmap_zero]
  · intro p q x hh hv
    constructor
    · cases p with
      | zero => trivial
      | succ p' =>
        intro j
        unfold vDiff
        rw [M.cmap_smap, hh j, M.smap_zero]
    · cases q with
      | zero => trivial
      | succ q' =>
        intro i
        unfold vDiff
        rw [← M.smap_comp]
        have hcf := coface_coface q' ⟨i.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ i.isLt)⟩
          ⟨0, Nat.zero_lt_succ (q' + 1)⟩ (Nat.zero_lt_succ (i.val + 1))
        have hsub : (⟨(i.val + 2) - 1, by omega⟩ : Fin (q' + 2)) = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ :=
          Fin.ext (by simp)
        rw [hsub] at hcf
        rw [← hcf, M.smap_comp]
        have hv' := hv ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        rw [hv', M.smap_zero]
  · intro p q x
    exact cochainDiff_sq_zero (horizSlice M q) p x
  · intro p q x hv
    unfold vDiff
    rw [← M.smap_comp]
    have hcf := coface_coface q ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (q + 1))⟩
      ⟨0, Nat.zero_lt_succ (q + 1)⟩ (Nat.zero_lt_succ 0)
    have hsub : (⟨1 - 1, by omega⟩ : Fin (q + 2)) = ⟨0, Nat.zero_lt_succ (q + 1)⟩ :=
      Fin.ext (by simp)
    rw [hsub] at hcf
    rw [← hcf, M.smap_comp]
    have hv0 := hv ⟨0, Nat.zero_lt_succ (q + 1)⟩
    rw [hv0, M.smap_zero]
  · intro p q x
    unfold hDiff vDiff
    rw [altSum_map (M.smap (coface q ⟨0, Nat.zero_lt_succ (q + 1)⟩)) (M.smap_zero _) (M.smap_add _)]
    apply altSum_congr
    intro i
    rw [M.cmap_smap]

/-! ### Section 5: Proof of Question 3 (Comparison Map & Cobar Separation Witness) -/

private def cobarLookup : (m n : Nat) → DeltaHom m n → (Fin m → Bool) → Fin n → Bool
  | 0, _, _, _, _ => false
  | m + 1, n, α, x, t =>
    if (α.fn ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩).val ≤ t.val ∧
       t.val < (α.fn ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).val then
      x ⟨m, Nat.lt_succ_self m⟩
    else
      cobarLookup m n
        ⟨fun i => α.fn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
         fun _ _ h => α.mono _ _ h⟩
        (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        t

private theorem cobarLookup_eq_true :
    ∀ (m n : Nat) (α : DeltaHom m n) (x : Fin m → Bool) (t : Fin n),
      cobarLookup m n α x t = true ↔
      ∃ i : Fin m,
        (α.fn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≤ t.val ∧
        t.val < (α.fn ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val ∧
        x i = true
  | 0, _, _, _, _ => by
    constructor
    · intro h; cases h
    · rintro ⟨i, _⟩; exact nomatch i
  | m + 1, n, α, x, t => by
    unfold cobarLookup
    by_cases hgap :
        (α.fn ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩).val ≤ t.val ∧
        t.val < (α.fn ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).val
    · rw [if_pos hgap]
      constructor
      · intro hx
        exact ⟨⟨m, Nat.lt_succ_self m⟩, hgap.1, hgap.2, hx⟩
      · rintro ⟨i, hlo, hhi, hxi⟩
        by_cases him : i.val = m
        · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
          rw [← this]; exact hxi
        · have hle : i.val + 1 ≤ m := by omega
          have hmono := α.mono ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
            ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ hle
          omega
    · rw [if_neg hgap]
      rw [cobarLookup_eq_true m n]
      constructor
      · rintro ⟨i, hlo, hhi, hxi⟩
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hlo, hhi, hxi⟩
      · rintro ⟨i, hlo, hhi, hxi⟩
        by_cases him : i.val = m
        · exfalso
          apply hgap
          have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 2)) =
              ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ := Fin.ext him
          have h2 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 2)) =
              ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext (by simp; omega)
          rw [h1] at hlo
          rw [h2] at hhi
          exact ⟨hlo, hhi⟩
        · exact ⟨⟨i.val, by omega⟩, hlo, hhi, hxi⟩

private theorem cobarLookup_id (n : Nat) (x : Fin n → Bool) :
    cobarLookup n n (DeltaHom.id n) x = x := by
  funext t
  cases h : cobarLookup n n (DeltaHom.id n) x t
  · cases hx : x t
    · rfl
    · exfalso
      have ht : cobarLookup n n (DeltaHom.id n) x t = true :=
        (cobarLookup_eq_true n n (DeltaHom.id n) x t).mpr
          ⟨t, Nat.le_refl t.val, Nat.lt_succ_self t.val, hx⟩
      rw [h] at ht
      cases ht
  · rcases (cobarLookup_eq_true n n (DeltaHom.id n) x t).mp h with ⟨i, hlo, hhi, hxi⟩
    dsimp [DeltaHom.id] at hlo hhi
    have hit : i = t := Fin.ext (by omega)
    rw [← hit, hxi]

private theorem exists_gap {m n : Nat} (γ : DeltaHom m n) (t : Fin n) :
    ∀ (d : Nat) (a : Nat) (hb : a + d < m + 1),
      (γ.fn ⟨a, by omega⟩).val ≤ t.val →
      t.val < (γ.fn ⟨a + d, hb⟩).val →
      ∃ u : Fin m, a ≤ u.val ∧ u.val < a + d ∧
        (γ.fn ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩).val ≤ t.val ∧
        t.val < (γ.fn ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩).val
  | 0, a, hb, hlo, hhi => by
    have hEq : (⟨a + 0, hb⟩ : Fin (m + 1)) = ⟨a, by omega⟩ := Fin.ext (Nat.add_zero a)
    rw [hEq] at hhi
    omega
  | d + 1, a, hb, hlo, hhi => by
    by_cases hmid : t.val < (γ.fn ⟨a + d, by omega⟩).val
    · rcases exists_gap γ t d a (by omega) hlo hmid with ⟨u, h1, h2, h3, h4⟩
      exact ⟨u, h1, by omega, h3, h4⟩
    · refine ⟨⟨a + d, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega, hhi⟩

private theorem cobarLookup_comp {l m n : Nat} (γ : DeltaHom m n) (α : DeltaHom l m)
    (x : Fin l → Bool) :
    cobarLookup l n (DeltaHom.comp γ α) x = cobarLookup m n γ (cobarLookup l m α x) := by
  funext t
  apply Bool.eq_iff_iff.mpr
  rw [cobarLookup_eq_true, cobarLookup_eq_true]
  constructor
  · rintro ⟨i, hlo, hhi, hxi⟩
    dsimp only [DeltaHom.comp] at hlo hhi
    have hab : (α.fn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≤
               (α.fn ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val :=
      α.mono _ _ (by simp)
    let a := (α.fn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val
    let b := (α.fn ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val
    have hba : a + (b - a) = b := Nat.add_sub_of_le hab
    have hb_lt : a + (b - a) < m + 1 := by
      rw [hba]; exact (α.fn ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).isLt
    have hhi' : t.val < (γ.fn ⟨a + (b - a), hb_lt⟩).val := by
      have heq : (⟨a + (b - a), hb_lt⟩ : Fin (m + 1)) = α.fn ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ :=
        Fin.ext hba
      rw [heq]; exact hhi
    rcases exists_gap γ t (b - a) a hb_lt hlo hhi' with ⟨u, hau, hub, hulo, huhi⟩
    refine ⟨u, hulo, huhi, ?_⟩
    rw [cobarLookup_eq_true]
    exact ⟨i, hau, by omega, hxi⟩
  · rintro ⟨u, hulo, huhi, hu⟩
    rw [cobarLookup_eq_true] at hu
    rcases hu with ⟨i, hia, hib, hxi⟩
    refine ⟨i, ?_, ?_, hxi⟩
    · dsimp only [DeltaHom.comp]
      have h1 := γ.mono (α.fn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ hia
      omega
    · dsimp only [DeltaHom.comp]
      have h2 := γ.mono ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩ (α.fn ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) hib
      omega

private def cobarBoolSet : CosimplicialSet where
  obj := fun n => Fin n → Bool
  map := fun α x => cobarLookup _ _ α x
  map_id := cobarLookup_id
  map_comp := fun γ α x => cobarLookup_comp γ α x

private def eqBoolVec : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => true
  | _ + 1, u, v =>
    (u ⟨0, Nat.zero_lt_succ _⟩ == v ⟨0, Nat.zero_lt_succ _⟩) &&
    eqBoolVec (fun i => u i.succ) (fun i => v i.succ)

private theorem eqBoolVec_iff :
    ∀ {n : Nat} (u v : Fin n → Bool), eqBoolVec u v = true ↔ u = v
  | 0, u, v => by
    simp only [eqBoolVec, true_iff]
    funext i; exact nomatch i
  | _ + 1, u, v => by
    simp only [eqBoolVec, Bool.and_eq_true, beq_iff_eq]
    rw [eqBoolVec_iff]
    constructor
    · rintro ⟨h0, htail⟩
      funext i
      refine Fin.cases h0 (fun j => congrFun htail j) i
    · intro h
      subst h
      exact ⟨rfl, rfl⟩

private def natSmul (G : AbGroup) : Nat → G.Carrier → G.Carrier
  | 0, _ => G.zero
  | n + 1, x => G.add (natSmul G n x) x

private def intSmul (G : AbGroup) (z : Int) (x : G.Carrier) : G.Carrier :=
  match z with
  | Int.ofNat n => natSmul G n x
  | Int.negSucc n => G.neg (natSmul G (n + 1) x)

private theorem natSmul_add_left (G : AbGroup) (a b : Nat) (x : G.Carrier) :
    natSmul G (a + b) x = G.add (natSmul G a x) (natSmul G b x) := by
  induction b with
  | zero => exact (ab_add_zero G _).symm
  | succ b ih =>
    change G.add (natSmul G (a + b) x) x = G.add (natSmul G a x) (G.add (natSmul G b x) x)
    rw [ih, G.add_assoc]

private theorem natSmul_map {G H : AbGroup} (φ : G.Carrier → H.Carrier)
    (hzero : φ G.zero = H.zero) (hadd : ∀ x y, φ (G.add x y) = H.add (φ x) (φ y))
    (n : Nat) (x : G.Carrier) : φ (natSmul G n x) = natSmul H n (φ x) := by
  induction n with
  | zero => exact hzero
  | succ k ih =>
    simp only [natSmul]
    rw [hadd, ih]

private theorem intSmul_one (G : AbGroup) (x : G.Carrier) : intSmul G 1 x = x := by
  change G.add G.zero x = x
  exact G.zero_add x

private theorem intSmul_map {G H : AbGroup} (φ : G.Carrier → H.Carrier)
    (hzero : φ G.zero = H.zero) (hadd : ∀ x y, φ (G.add x y) = H.add (φ x) (φ y))
    (z : Int) (x : G.Carrier) : φ (intSmul G z x) = intSmul H z (φ x) := by
  cases z with
  | ofNat n => exact natSmul_map φ hzero hadd n x
  | negSucc n =>
    simp only [intSmul]
    rw [ab_map_neg φ hzero hadd, natSmul_map φ hzero hadd]

private theorem intSmul_add_left (G : AbGroup) (a b : Int) (x : G.Carrier) :
    intSmul G (a + b) x = G.add (intSmul G a x) (intSmul G b x) := by
  have hsub : ∀ (m n : Nat),
      intSmul G (Int.ofNat m + Int.negSucc n) x =
      G.add (natSmul G m x) (G.neg (natSmul G (n + 1) x)) := by
    intro m n
    by_cases h : n + 1 ≤ m
    · have hEq : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
        change (m : Int) + (-(n + 1 : Int)) = ((m - (n + 1) : Nat) : Int)
        omega
      rw [hEq]
      simp only [intSmul]
      apply ab_add_left_cancel G (a := natSmul G (n + 1) x)
      rw [← natSmul_add_left, Nat.add_sub_of_le h]
      rw [G.add_comm (natSmul G m x), ← G.add_assoc, ab_add_neg, G.zero_add]
    · have hEq : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
        change (m : Int) + (-(n + 1 : Int)) = -((n - m : Nat) + 1 : Int)
        omega
      rw [hEq]
      simp only [intSmul]
      apply ab_add_left_cancel G (a := natSmul G (n + 1) x)
      rw [G.add_comm (natSmul G m x), ← G.add_assoc, ab_add_neg, G.zero_add]
      have hsplit : n + 1 = m + (n - m + 1) := by omega
      rw [hsplit, natSmul_add_left, G.add_assoc, ab_add_neg, ab_add_zero]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact natSmul_add_left G m n x
    | negSucc n =>
      exact hsub m n
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, G.add_comm]
      exact hsub n m
    | negSucc n =>
      have hEq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        change (-(m + 1 : Int)) + (-(n + 1 : Int)) = -((m + n + 1 : Nat) + 1 : Int)
        omega
      rw [hEq]
      simp only [intSmul]
      have hnat : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hnat, natSmul_add_left, ab_neg_add]

private def sumBoolAb (G : AbGroup) : (m : Nat) → ((Fin m → Bool) → G.Carrier) → G.Carrier
  | 0, f => f (fun i => nomatch i)
  | m + 1, f =>
    G.add (sumBoolAb G m (fun v => f (Fin.cases false v)))
          (sumBoolAb G m (fun v => f (Fin.cases true v)))

private theorem sumBoolAb_zero (G : AbGroup) :
    ∀ (m : Nat), sumBoolAb G m (fun _ => G.zero) = G.zero
  | 0 => rfl
  | m + 1 => by
    simp only [sumBoolAb]
    rw [sumBoolAb_zero G m, G.zero_add]

private theorem sumBoolAb_congr (G : AbGroup) :
    ∀ {m : Nat} {f g : (Fin m → Bool) → G.Carrier},
      (∀ x, f x = g x) → sumBoolAb G m f = sumBoolAb G m g
  | 0, _, _, h => h _
  | m + 1, _, _, h => by
    simp only [sumBoolAb]
    rw [sumBoolAb_congr G (fun v => h _), sumBoolAb_congr G (fun v => h _)]

private theorem sumBoolAb_add (G : AbGroup) :
    ∀ (m : Nat) (f g : (Fin m → Bool) → G.Carrier),
      sumBoolAb G m (fun x => G.add (f x) (g x)) = G.add (sumBoolAb G m f) (sumBoolAb G m g)
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [sumBoolAb]
    rw [sumBoolAb_add G m, sumBoolAb_add G m]
    exact ab_add_four G _ _ _ _

private theorem sumBoolAb_map {G H : AbGroup} (φ : G.Carrier → H.Carrier)
    (hadd : ∀ x y, φ (G.add x y) = H.add (φ x) (φ y)) :
    ∀ (m : Nat) (f : (Fin m → Bool) → G.Carrier),
      φ (sumBoolAb G m f) = sumBoolAb H m (fun x => φ (f x))
  | 0, _ => rfl
  | m + 1, f => by
    simp only [sumBoolAb]
    rw [hadd, sumBoolAb_map φ hadd m, sumBoolAb_map φ hadd m]

private theorem sumBoolAb_single (G : AbGroup) :
    ∀ {m : Nat} (s : Fin m → Bool) (f : (Fin m → Bool) → G.Carrier),
      (∀ x, x ≠ s → f x = G.zero) → sumBoolAb G m f = f s
  | 0, s, f, _ => by
    simp only [sumBoolAb]
    congr 1
    funext i; exact nomatch i
  | m + 1, s, f, h => by
    simp only [sumBoolAb]
    cases hs0 : s ⟨0, Nat.zero_lt_succ m⟩
    · have htrue : sumBoolAb G m (fun v => f (Fin.cases true v)) = G.zero := by
        rw [sumBoolAb_congr G (g := fun _ => G.zero), sumBoolAb_zero]
        intro v
        apply h
        intro heq
        have := congrFun heq ⟨0, Nat.zero_lt_succ m⟩
        rw [hs0] at this
        cases this
      rw [htrue, ab_add_zero]
      rw [sumBoolAb_single G (fun i => s i.succ)]
      · congr 1
        funext i
        refine Fin.cases ?_ (fun _ => rfl) i
        exact hs0.symm
      · intro v hv
        apply h
        intro heq
        apply hv
        funext i
        exact congrFun heq i.succ
    · have hfalse : sumBoolAb G m (fun v => f (Fin.cases false v)) = G.zero := by
        rw [sumBoolAb_congr G (g := fun _ => G.zero), sumBoolAb_zero]
        intro v
        apply h
        intro heq
        have := congrFun heq ⟨0, Nat.zero_lt_succ m⟩
        rw [hs0] at this
        cases this
      rw [hfalse, G.zero_add]
      rw [sumBoolAb_single G (fun i => s i.succ)]
      · congr 1
        funext i
        refine Fin.cases ?_ (fun _ => rfl) i
        exact hs0.symm
      · intro v hv
        apply h
        intro heq
        apply hv
        funext i
        exact congrFun heq i.succ

private theorem sumBoolAb_swap (G : AbGroup) :
    ∀ (m n : Nat) (f : (Fin m → Bool) → (Fin n → Bool) → G.Carrier),
      sumBoolAb G m (fun x => sumBoolAb G n (fun y => f x y)) =
      sumBoolAb G n (fun y => sumBoolAb G m (fun x => f x y))
  | 0, _, _ => rfl
  | m + 1, n, f => by
    simp only [sumBoolAb]
    rw [sumBoolAb_swap G m n, sumBoolAb_swap G m n, ← sumBoolAb_add G n]

private abbrev intAb : AbGroup where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg

private abbrev freeBoolAb (n : Nat) : AbGroup where
  Carrier := (Fin n → Bool) → Int
  zero := fun _ => 0
  add := fun f g x => f x + g x
  neg := fun f x => -f x
  add_assoc := fun a b c => funext fun x => Int.add_assoc (a x) (b x) (c x)
  add_comm := fun a b => funext fun x => Int.add_comm (a x) (b x)
  zero_add := fun a => funext fun x => Int.zero_add (a x)
  neg_add_cancel := fun a => funext fun x => Int.add_left_neg (a x)

private def basisBoolVec (n : Nat) (s : Fin n → Bool) : (freeBoolAb n).Carrier :=
  fun x => if eqBoolVec x s = true then 1 else 0

private def pushBoolVec {m n : Nat} (φ : (Fin m → Bool) → (Fin n → Bool))
    (c : (Fin m → Bool) → Int) (y : Fin n → Bool) : Int :=
  sumBoolAb intAb m (fun x => if eqBoolVec (φ x) y = true then c x else (0 : Int))

private theorem pushBoolVec_zero {m n : Nat} (φ : (Fin m → Bool) → (Fin n → Bool)) :
    pushBoolVec φ (freeBoolAb m).zero = (freeBoolAb n).zero := by
  funext y
  unfold pushBoolVec
  change sumBoolAb intAb m (fun x => if eqBoolVec (φ x) y = true then (0 : Int) else (0 : Int)) = intAb.zero
  rw [sumBoolAb_congr intAb (g := fun _ => intAb.zero), sumBoolAb_zero]
  intro x
  by_cases h : eqBoolVec (φ x) y = true
  · rw [if_pos h]
  · rw [if_neg h]

private theorem pushBoolVec_add {m n : Nat} (φ : (Fin m → Bool) → (Fin n → Bool))
    (c1 c2 : (Fin m → Bool) → Int) :
    pushBoolVec φ ((freeBoolAb m).add c1 c2) =
    (freeBoolAb n).add (pushBoolVec φ c1) (pushBoolVec φ c2) := by
  funext y
  unfold pushBoolVec
  change sumBoolAb intAb m (fun x => if eqBoolVec (φ x) y = true then c1 x + c2 x else (0 : Int)) =
         intAb.add (sumBoolAb intAb m (fun x => if eqBoolVec (φ x) y = true then c1 x else (0 : Int)))
                   (sumBoolAb intAb m (fun x => if eqBoolVec (φ x) y = true then c2 x else (0 : Int)))
  rw [← sumBoolAb_add intAb m]
  apply sumBoolAb_congr intAb
  intro x
  by_cases h : eqBoolVec (φ x) y = true
  · rw [if_pos h, if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h, if_neg h]; rfl

private theorem pushBoolVec_id (n : Nat) (c : (Fin n → Bool) → Int) :
    pushBoolVec (fun x => x) c = c := by
  funext y
  unfold pushBoolVec
  rw [sumBoolAb_single intAb y]
  · rw [if_pos ((eqBoolVec_iff y y).mpr rfl)]
  · intro x hx
    rw [if_neg (fun h => hx ((eqBoolVec_iff x y).mp h))]

private theorem pushBoolVec_comp {l m n : Nat}
    (ψ : (Fin m → Bool) → (Fin n → Bool)) (φ : (Fin l → Bool) → (Fin m → Bool))
    (c : (Fin l → Bool) → Int) :
    pushBoolVec (fun x => ψ (φ x)) c = pushBoolVec ψ (pushBoolVec φ c) := by
  funext z
  unfold pushBoolVec
  have h1 :
      sumBoolAb intAb m (fun y => if eqBoolVec (ψ y) z = true then
        sumBoolAb intAb l (fun x => if eqBoolVec (φ x) y = true then c x else (0 : Int)) else (0 : Int)) =
      sumBoolAb intAb m (fun y => sumBoolAb intAb l (fun x =>
        if eqBoolVec (ψ y) z = true then (if eqBoolVec (φ x) y = true then c x else (0 : Int)) else (0 : Int))) := by
    apply sumBoolAb_congr intAb
    intro y
    by_cases h : eqBoolVec (ψ y) z = true
    · rw [if_pos h]
      apply sumBoolAb_congr intAb
      intro x
      rw [if_pos h]
    · rw [if_neg h]
      symm
      rw [sumBoolAb_congr intAb (g := fun _ => intAb.zero), sumBoolAb_zero]
      · intro x; rw [if_neg h]
  rw [h1, sumBoolAb_swap intAb m l]
  apply sumBoolAb_congr intAb
  intro x
  rw [sumBoolAb_single intAb (φ x)]
  · rw [if_pos ((eqBoolVec_iff (φ x) (φ x)).mpr rfl)]
  · intro y hy
    have hneq : eqBoolVec (φ x) y ≠ true := fun h => hy ((eqBoolVec_iff (φ x) y).mp h).symm
    by_cases h : eqBoolVec (ψ y) z = true
    · rw [if_pos h, if_neg hneq]
    · rw [if_neg h]

private theorem pushBoolVec_basis {m n : Nat} (φ : (Fin m → Bool) → (Fin n → Bool))
    (s : Fin m → Bool) :
    pushBoolVec φ (basisBoolVec m s) = basisBoolVec n (φ s) := by
  funext y
  unfold pushBoolVec basisBoolVec
  rw [sumBoolAb_single intAb s]
  · rw [if_pos ((eqBoolVec_iff s s).mpr rfl)]
    by_cases h : eqBoolVec (φ s) y = true
    · rw [if_pos h, if_pos ((eqBoolVec_iff y (φ s)).mpr ((eqBoolVec_iff (φ s) y).mp h).symm)]
    · rw [if_neg h, if_neg (fun h' => h ((eqBoolVec_iff (φ s) y).mpr ((eqBoolVec_iff y (φ s)).mp h').symm))]
  · intro x hx
    have hneq : eqBoolVec x s ≠ true := fun h => hx ((eqBoolVec_iff x s).mp h)
    by_cases h : eqBoolVec (φ x) y = true
    · rw [if_pos h, if_neg hneq]
    · rw [if_neg h]

private def freeCobarBool : CosimplicialAb where
  obj := freeBoolAb
  map := fun α => pushBoolVec (cobarLookup _ _ α)
  map_zero := fun α => pushBoolVec_zero _
  map_add := fun α => pushBoolVec_add _
  map_id := fun n c => by
    have hid : cobarLookup n n (DeltaHom.id n) = fun x => x := funext (cobarLookup_id n)
    show pushBoolVec (cobarLookup n n (DeltaHom.id n)) c = c
    have hstep : pushBoolVec (cobarLookup n n (DeltaHom.id n)) c = pushBoolVec (fun x => x) c := by rw [hid]
    rw [hstep]
    exact pushBoolVec_id n c
  map_comp := fun γ α c => by
    have hcomp : cobarLookup _ _ (DeltaHom.comp γ α) = fun x => cobarLookup _ _ γ (cobarLookup _ _ α x) :=
      funext (cobarLookup_comp γ α)
    show pushBoolVec (cobarLookup _ _ (DeltaHom.comp γ α)) c =
         pushBoolVec (cobarLookup _ _ γ) (pushBoolVec (cobarLookup _ _ α) c)
    have hstep : pushBoolVec (cobarLookup _ _ (DeltaHom.comp γ α)) c =
        pushBoolVec (fun x => cobarLookup _ _ γ (cobarLookup _ _ α x)) c := by rw [hcomp]
    rw [hstep]
    exact pushBoolVec_comp (cobarLookup _ _ γ) (cobarLookup _ _ α) c

private theorem intSmul_freeBoolAb_apply (n : Nat) (z : Int) (c : (freeBoolAb n).Carrier)
    (y : Fin n → Bool) :
    intSmul (freeBoolAb n) z c y = z * c y := by
  have hnat : ∀ (k : Nat), natSmul (freeBoolAb n) k c y = (Int.ofNat k) * c y := by
    intro k
    induction k with
    | zero =>
      change (0 : Int) = (0 : Int) * c y
      exact (Int.zero_mul (c y)).symm
    | succ k ih =>
      change natSmul (freeBoolAb n) k c y + c y = Int.ofNat (k + 1) * c y
      rw [ih]
      have h1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
      rw [h1, Int.add_mul, Int.one_mul]
  cases z with
  | ofNat k => exact hnat k
  | negSucc k =>
    change -(natSmul (freeBoolAb n) (k + 1) c y) = Int.negSucc k * c y
    rw [hnat (k + 1)]
    have h1 : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [h1, Int.neg_mul]

private theorem freeBoolAb_decomp (n : Nat) (c : (Fin n → Bool) → Int) :
    c = sumBoolAb (freeBoolAb n) n (fun x => intSmul (freeBoolAb n) (c x) (basisBoolVec n x)) := by
  funext y
  have heval : ∀ (m : Nat) (f : (Fin m → Bool) → (freeBoolAb n).Carrier),
      sumBoolAb (freeBoolAb n) m f y = sumBoolAb intAb m (fun x => f x y) :=
    sumBoolAb_map (G := freeBoolAb n) (H := intAb) (fun g => g y) (fun _ _ => rfl)
  rw [heval]
  symm
  have hmul :
      sumBoolAb intAb n (fun x => intSmul (freeBoolAb n) (c x) (basisBoolVec n x) y) =
      sumBoolAb intAb n (fun x => c x * basisBoolVec n x y) :=
    sumBoolAb_congr intAb (fun x => intSmul_freeBoolAb_apply n (c x) (basisBoolVec n x) y)
  rw [hmul, sumBoolAb_single intAb y]
  · rw [basisBoolVec, if_pos ((eqBoolVec_iff y y).mpr rfl), Int.mul_one]
  · intro x hx
    rw [basisBoolVec, if_neg (fun h => hx ((eqBoolVec_iff y x).mp h).symm), Int.mul_zero]

private theorem isFreeAbOn_freeBoolAb (n : Nat) :
    IsFreeAbOn (Fin n → Bool) (freeBoolAb n) (basisBoolVec n) := by
  intro H f
  let φ : (freeBoolAb n).Carrier → H.Carrier :=
    fun c => sumBoolAb H n (fun x => intSmul H (c x) (f x))
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro c1 c2
    dsimp only [φ]
    rw [← sumBoolAb_add H n]
    apply sumBoolAb_congr H
    intro x
    exact intSmul_add_left H (c1 x) (c2 x) (f x)
  · intro s
    dsimp only [φ]
    rw [sumBoolAb_single H s]
    · rw [basisBoolVec, if_pos ((eqBoolVec_iff s s).mpr rfl), intSmul_one]
    · intro x hx
      rw [basisBoolVec, if_neg (fun h => hx ((eqBoolVec_iff x s).mp h))]
      rfl
  · intro ψ hψadd hψbasis c
    have hψzero : ψ (freeBoolAb n).zero = H.zero := by
      apply ab_add_left_cancel H (a := ψ (freeBoolAb n).zero)
      rw [← hψadd, (freeBoolAb n).zero_add, ab_add_zero]
    calc
      ψ c = ψ (sumBoolAb (freeBoolAb n) n (fun x => intSmul (freeBoolAb n) (c x) (basisBoolVec n x))) :=
        congrArg ψ (freeBoolAb_decomp n c)
      _ = sumBoolAb H n (fun x => ψ (intSmul (freeBoolAb n) (c x) (basisBoolVec n x))) :=
        sumBoolAb_map ψ hψadd n _
      _ = φ c := by
        dsimp only [φ]
        apply sumBoolAb_congr H
        intro x
        rw [intSmul_map ψ hψzero hψadd, hψbasis x]

private theorem proof_Q3 :
    (∀ (X : CosimplicialSet) (A : CosimplicialAb)
      (ι : ∀ n, X.obj n → (A.obj n).Carrier),
      (∀ m n (α : DeltaHom m n) x, ι n (X.map α x) = A.map α (ι m x)) →
      ∀ t : TotSet X, cochainDiff A 0 (ι 0 (t.val 0)) = (A.obj 1).zero) ∧
    (∃ (X : CosimplicialSet) (ZX : CosimplicialAb)
      (ι : ∀ n, X.obj n → (ZX.obj n).Carrier),
      (∀ m n (α : DeltaHom m n) x, ι n (X.map α x) = ZX.map α (ι m x)) ∧
      (∀ n, IsFreeAbOn (X.obj n) (ZX.obj n) (ι n)) ∧
      (∃ t0 : TotSet X, ∀ t : TotSet X, t = t0) ∧
      (∃ c : NormCochain ZX 1, c.val ≠ (ZX.obj 1).zero)) := by
  constructor
  · intro X A ι hι t
    unfold cochainDiff altSum
    simp only [finSum, altSign]
    rw [if_pos trivial, if_neg (by decide)]
    rw [← hι 0 1 (coface 0 ⟨0, Nat.zero_lt_succ 1⟩) (t.val 0),
        ← hι 0 1 (coface 0 ⟨1, Nat.lt_succ_self 1⟩) (t.val 0),
        t.natural, t.natural, (A.obj 1).zero_add, ab_add_neg]
  · refine ⟨cobarBoolSet, freeCobarBool, basisBoolVec, ?_, isFreeAbOn_freeBoolAb, ?_, ?_⟩
    · intro m n α x
      exact (pushBoolVec_basis (cobarLookup m n α) x).symm
    · let t0 : TotSet cobarBoolSet := {
        val := fun _ _ => false
        natural := fun {m n} α => by
          funext t
          cases h : cobarLookup m n α (fun _ => false) t
          · exact h
          · exfalso
            rcases (cobarLookup_eq_true m n α (fun _ => false) t).mp h with ⟨_, _, _, hfalse⟩
            cases hfalse
      }
      refine ⟨t0, fun t => ?_⟩
      cases t with
      | mk val nat =>
        congr 1
        funext n
        let α0 : DeltaHom 0 n := ⟨fun _ => ⟨0, Nat.zero_lt_succ n⟩, fun _ _ _ => Nat.le_refl 0⟩
        have h := nat α0
        rw [← h]
        rfl
    · let e1 : (freeCobarBool.obj 1).Carrier :=
        fun f => if f ⟨0, Nat.zero_lt_succ 0⟩ then 1 else -1
      have he1_norm : IsNormalisedCochain freeCobarBool 1 e1 := by
        intro j
        have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
        rw [hj]
        funext y
        dsimp only [freeCobarBool, pushBoolVec, freeBoolAb, sumBoolAb, intAb, e1]
        have hy : y = (fun i => nomatch i) := funext (fun i => nomatch i)
        rw [hy]
        decide
      have he1_ne : e1 ≠ (freeCobarBool.obj 1).zero := by
        intro heq
        have h := congrFun heq (fun _ => true)
        dsimp only [e1, freeCobarBool, freeBoolAb] at h
        omega
      exact ⟨⟨e1, he1_norm⟩, he1_ne⟩

end OMA.S_mo_142539_Proof

theorem OMA.solution : type_of% @OMA.S_mo_142539.main := by
  exact ⟨OMA.S_mo_142539_Proof.proof_Q1,
         OMA.S_mo_142539_Proof.proof_Q2,
         OMA.S_mo_142539_Proof.proof_Q3⟩
