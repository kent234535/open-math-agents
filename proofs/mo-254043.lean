import OMAStatements.S_mo_254043

open OMA.S_mo_254043

namespace OMA.P_mo_254043

private lemma ab_add_zero (G : AbGroup) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private lemma ab_neg_add (G : AbGroup) (a : G.Carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

private lemma ab_neg_unique (G : AbGroup) {u v : G.Carrier} (h : G.add u v = G.zero) :
    u = G.neg v := by
  calc u = G.add G.zero u := (G.zero_add u).symm
    _ = G.add (G.add v (G.neg v)) u := by rw [G.add_neg]
    _ = G.add (G.neg v) (G.add u v) := by
        rw [G.add_comm v (G.neg v), G.add_assoc, G.add_comm v u]
    _ = G.add (G.neg v) G.zero := by rw [h]
    _ = G.neg v := ab_add_zero G (G.neg v)

private lemma ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero :=
  (ab_neg_unique G (G.zero_add G.zero)).symm

private lemma ab_neg_neg (G : AbGroup) (a : G.Carrier) : G.neg (G.neg a) = a :=
  (ab_neg_unique G (G.add_neg a)).symm

private lemma ab_neg_add_distrib (G : AbGroup) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  symm
  apply ab_neg_unique G
  rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
    G.add_assoc a (G.neg b) b, ab_neg_add, ab_add_zero, ab_neg_add]

private lemma ab_sub_add_cancel (G : AbGroup) (a b c : G.Carrier) :
    G.add (G.add a (G.neg b)) (G.add b (G.neg c)) = G.add a (G.neg c) := by
  rw [G.add_assoc, ← G.add_assoc (G.neg b) b (G.neg c), ab_neg_add, G.zero_add]

private lemma quot_exact {α : Type} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsym : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop := Quot.lift (fun x => r a x) (fun _ _ hxy =>
    propext ⟨fun hax => htrans hax hxy, fun hay => htrans hay (hsym hxy)⟩)
  have ha : P (Quot.mk r a) := hrefl a
  rw [h] at ha
  exact ha

private lemma coset_exact (G : AbGroup) (H : Subgroup G) {a b : G.Carrier}
    (h : Quot.mk (cosetRel G H) a = Quot.mk (cosetRel G H) b) :
    H.mem (G.add a (G.neg b)) := by
  apply quot_exact (r := cosetRel G H)
  · intro x
    unfold cosetRel
    rw [G.add_neg]
    exact H.zero_mem
  · intro x y hxy
    unfold cosetRel at hxy ⊢
    have hneg := H.neg_mem hxy
    rw [ab_neg_add_distrib, ab_neg_neg, G.add_comm] at hneg
    exact hneg
  · intro x y z hxy hyz
    unfold cosetRel at hxy hyz ⊢
    have hsum := H.add_mem hxy hyz
    rw [ab_sub_add_cancel] at hsum
    exact hsum
  · exact h

private lemma divQuot_exact (S : AdelicSystem) (D D' : Subgroup S.A)
    {a b : { z : S.A.Carrier // D'.mem z }}
    (h : (Quot.mk (fun x y : { z : S.A.Carrier // D'.mem z } =>
            D.mem (S.A.add x.val (S.A.neg y.val))) a : DivQuot S D D') =
          Quot.mk _ b) :
    D.mem (S.A.add a.val (S.A.neg b.val)) := by
  apply quot_exact (r := fun x y : { z : S.A.Carrier // D'.mem z } =>
    D.mem (S.A.add x.val (S.A.neg y.val)))
  · intro x
    rw [S.A.add_neg]
    exact D.zero_mem
  · intro x y hxy
    have hneg := D.neg_mem hxy
    rw [ab_neg_add_distrib, ab_neg_neg, S.A.add_comm] at hneg
    exact hneg
  · intro x y z hxy hyz
    have hsum := D.add_mem hxy hyz
    rw [ab_sub_add_cancel] at hsum
    exact hsum
  · exact h

private lemma exact_sequence (S : AdelicSystem) (D D' : Subgroup S.A)
    (hsub : ∀ x, D.mem x → D'.mem x) :
    (∀ x y : H0 S D, mapH0 hsub x = mapH0 hsub y → x = y) ∧
    (∀ x : H0 S D', mapH0ToQuot D D' x = Quot.mk _ ⟨S.A.zero, D'.zero_mem⟩ ↔
      ∃ y : H0 S D, mapH0 hsub y = x) ∧
    (∀ q : DivQuot S D D', connectingMap D D' q = Quot.mk _ S.A.zero ↔
      ∃ x : H0 S D', mapH0ToQuot D D' x = q) ∧
    (∀ c : H1 S D, mapH1 hsub c = Quot.mk _ S.A.zero ↔
      ∃ q : DivQuot S D D', connectingMap D D' q = c) ∧
    (∀ c' : H1 S D', ∃ c : H1 S D, mapH1 hsub c = c') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact Subtype.ext (congrArg (fun z : H0 S D' => z.val) h)
  · intro x
    constructor
    · intro h
      have hd := divQuot_exact S D D' h
      rw [ab_neg_zero, ab_add_zero] at hd
      exact ⟨⟨x.val, x.property.1, hd⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      apply Quot.sound
      dsimp only [mapH0]
      rw [ab_neg_zero, ab_add_zero]
      exact y.property.2
  · refine Quot.ind (fun z => ?_)
    constructor
    · intro h
      have hkd := coset_exact S.A (sumSubgroup S.K D) h
      rw [ab_neg_zero, ab_add_zero] at hkd
      rcases hkd with ⟨k, d, hk, hd, hz⟩
      have hkD' : D'.mem k := by
        have h1 : D'.mem (S.A.add z.val (S.A.neg d)) := D'.add_mem z.property (D'.neg_mem (hsub d hd))
        rw [hz, S.A.add_assoc, S.A.add_neg, ab_add_zero] at h1
        exact h1
      refine ⟨⟨k, hk, hkD'⟩, Quot.sound ?_⟩
      dsimp only
      have hdiff : S.A.add k (S.A.neg z.val) = S.A.neg d := by
        rw [hz, ab_neg_add_distrib, ← S.A.add_assoc, S.A.add_neg, S.A.zero_add]
      rw [hdiff]
      exact D.neg_mem hd
    · rintro ⟨x, hx⟩
      have hd := divQuot_exact S D D' hx
      change Quot.mk (cosetRel S.A (sumSubgroup S.K D)) z.val = Quot.mk _ S.A.zero
      apply Quot.sound
      unfold cosetRel
      rw [ab_neg_zero, ab_add_zero]
      refine ⟨x.val, S.A.neg (S.A.add x.val (S.A.neg z.val)), x.property.1, D.neg_mem hd, ?_⟩
      rw [ab_neg_add_distrib, ab_neg_neg, ← S.A.add_assoc, S.A.add_neg, S.A.zero_add]
  · refine Quot.ind (fun z => ?_)
    constructor
    · intro h
      have hkd' := coset_exact S.A (sumSubgroup S.K D') h
      rw [ab_neg_zero, ab_add_zero] at hkd'
      rcases hkd' with ⟨k, d', hk, hd', hz⟩
      refine ⟨Quot.mk _ ⟨d', hd'⟩, Quot.sound ?_⟩
      unfold cosetRel
      refine ⟨S.A.neg k, S.A.zero, S.K.neg_mem hk, D.zero_mem, ?_⟩
      rw [hz, ab_neg_add_distrib, S.A.add_comm (S.A.neg k) (S.A.neg d'),
        ← S.A.add_assoc, S.A.add_neg, S.A.zero_add, ab_add_zero]
    · rintro ⟨q, hq⟩
      revert hq
      revert q
      refine Quot.ind (fun z' hq' => ?_)
      have hkd := coset_exact S.A (sumSubgroup S.K D) hq'
      rcases hkd with ⟨k, d, hk, hd, heq⟩
      change Quot.mk (cosetRel S.A (sumSubgroup S.K D')) z = Quot.mk _ S.A.zero
      apply Quot.sound
      unfold cosetRel
      rw [ab_neg_zero, ab_add_zero]
      refine ⟨S.A.neg k, S.A.add z'.val (S.A.neg d), S.K.neg_mem hk,
        D'.add_mem z'.property (D'.neg_mem (hsub d hd)), ?_⟩
      have hstep : z = S.A.add z'.val (S.A.neg (S.A.add z'.val (S.A.neg z))) := by
        rw [ab_neg_add_distrib, ab_neg_neg, ← S.A.add_assoc, S.A.add_neg, S.A.zero_add]
      rw [hstep, heq, ab_neg_add_distrib, ← S.A.add_assoc,
        S.A.add_comm z'.val (S.A.neg k), S.A.add_assoc]
  · refine Quot.ind (fun z => ⟨Quot.mk _ z, rfl⟩)

-- AbGroup structures on H0, DivQuot, H1
private abbrev h0Group (S : AdelicSystem) (D : Subgroup S.A) : AbGroup where
  Carrier := H0 S D
  zero := ⟨S.A.zero, S.K.zero_mem, D.zero_mem⟩
  add x y := ⟨S.A.add x.val y.val, S.K.add_mem x.property.1 y.property.1,
    D.add_mem x.property.2 y.property.2⟩
  neg x := ⟨S.A.neg x.val, S.K.neg_mem x.property.1, D.neg_mem x.property.2⟩
  add_comm x y := Subtype.ext (S.A.add_comm x.val y.val)
  add_assoc x y z := Subtype.ext (S.A.add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (S.A.zero_add x.val)
  add_neg x := Subtype.ext (S.A.add_neg x.val)

private abbrev subQuotGroup (G : AbGroup) (H : Subgroup G) : AbGroup where
  Carrier := SubQuotient G H
  zero := Quot.mk _ G.zero
  add := Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk (cosetRel G H) (G.add a b))
      (fun b₁ b₂ h => Quot.sound (by
        unfold cosetRel at h ⊢
        have heq : G.add (G.add a b₁) (G.neg (G.add a b₂)) = G.add b₁ (G.neg b₂) := by
          rw [ab_neg_add_distrib, G.add_assoc, ← G.add_assoc b₁ (G.neg a) (G.neg b₂),
            G.add_comm b₁ (G.neg a), ← G.add_assoc a (G.add (G.neg a) b₁) (G.neg b₂),
            ← G.add_assoc a (G.neg a) b₁, G.add_neg, G.zero_add]
        rw [heq]; exact h)))
    (fun a₁ a₂ h => funext (Quot.ind (fun b => Quot.sound (by
      unfold cosetRel at h ⊢
      have heq : G.add (G.add a₁ b) (G.neg (G.add a₂ b)) = G.add a₁ (G.neg a₂) := by
        rw [ab_neg_add_distrib, G.add_assoc, ← G.add_assoc b (G.neg a₂) (G.neg b),
          G.add_comm b (G.neg a₂), G.add_assoc (G.neg a₂) b (G.neg b), G.add_neg,
          ab_add_zero]
      rw [heq]; exact h))))
  neg := Quot.lift (fun x => Quot.mk _ (G.neg x))
    (fun a b h => Quot.sound (by
      unfold cosetRel at h ⊢
      have hneg := H.neg_mem h
      rw [ab_neg_add_distrib] at hneg
      exact hneg))
  add_comm := Quot.ind (fun a => Quot.ind (fun b =>
    congrArg (Quot.mk _) (G.add_comm a b)))
  add_assoc := Quot.ind (fun a => Quot.ind (fun b => Quot.ind (fun c =>
    congrArg (Quot.mk _) (G.add_assoc a b c))))
  zero_add := Quot.ind (fun a => congrArg (Quot.mk _) (G.zero_add a))
  add_neg := Quot.ind (fun a => congrArg (Quot.mk _) (G.add_neg a))

private abbrev divQuotGroup (S : AdelicSystem) (D D' : Subgroup S.A) : AbGroup where
  Carrier := DivQuot S D D'
  zero := Quot.mk _ ⟨S.A.zero, D'.zero_mem⟩
  add := Quot.lift
    (fun a => Quot.lift
      (fun b => (Quot.mk (fun x y : { z : S.A.Carrier // D'.mem z } =>
          D.mem (S.A.add x.val (S.A.neg y.val)))
        ⟨S.A.add a.val b.val, D'.add_mem a.property b.property⟩ : DivQuot S D D'))
      (fun b₁ b₂ h => Quot.sound (by
        dsimp only
        have heq : S.A.add (S.A.add a.val b₁.val) (S.A.neg (S.A.add a.val b₂.val)) =
            S.A.add b₁.val (S.A.neg b₂.val) := by
          rw [ab_neg_add_distrib, S.A.add_assoc, ← S.A.add_assoc b₁.val (S.A.neg a.val) (S.A.neg b₂.val),
            S.A.add_comm b₁.val (S.A.neg a.val),
            ← S.A.add_assoc a.val (S.A.add (S.A.neg a.val) b₁.val) (S.A.neg b₂.val),
            ← S.A.add_assoc a.val (S.A.neg a.val) b₁.val, S.A.add_neg, S.A.zero_add]
        rw [heq]; exact h)))
    (fun a₁ a₂ h => funext (Quot.ind (fun b => Quot.sound (by
      dsimp only
      have heq : S.A.add (S.A.add a₁.val b.val) (S.A.neg (S.A.add a₂.val b.val)) =
          S.A.add a₁.val (S.A.neg a₂.val) := by
        rw [ab_neg_add_distrib, S.A.add_assoc, ← S.A.add_assoc b.val (S.A.neg a₂.val) (S.A.neg b.val),
          S.A.add_comm b.val (S.A.neg a₂.val), S.A.add_assoc (S.A.neg a₂.val) b.val (S.A.neg b.val),
          S.A.add_neg, ab_add_zero]
      rw [heq]; exact h))))
  neg := Quot.lift (fun x => Quot.mk _ ⟨S.A.neg x.val, D'.neg_mem x.property⟩)
    (fun a b h => Quot.sound (by
      dsimp only
      have hneg := D.neg_mem h
      rw [ab_neg_add_distrib] at hneg
      exact hneg))
  add_comm := Quot.ind (fun a => Quot.ind (fun b =>
    congrArg (Quot.mk _) (Subtype.ext (S.A.add_comm a.val b.val))))
  add_assoc := Quot.ind (fun a => Quot.ind (fun b => Quot.ind (fun c =>
    congrArg (Quot.mk _) (Subtype.ext (S.A.add_assoc a.val b.val c.val)))))
  zero_add := Quot.ind (fun a => congrArg (Quot.mk _) (Subtype.ext (S.A.zero_add a.val)))
  add_neg := Quot.ind (fun a => congrArg (Quot.mk _) (Subtype.ext (S.A.add_neg a.val)))

-- Constructive finite counting helpers (zero Classical.choice)
private def sumNat : ∀ n : Nat, (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, F => sumNat n (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + F ⟨n, Nat.lt_succ_self n⟩

private def existsFin : ∀ n : Nat, (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, P => existsFin n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) || P ⟨n, Nat.lt_succ_self n⟩

private lemma existsFin_eq_true :
    ∀ (n : Nat) (P : Fin n → Bool), existsFin n P = true ↔ ∃ i : Fin n, P i = true
  | 0, _ => ⟨fun h => Bool.noConfusion h, fun ⟨i, _⟩ => absurd i.isLt (Nat.not_lt_zero _)⟩
  | n + 1, P => by
    dsimp only [existsFin]
    rw [Bool.or_eq_true, existsFin_eq_true n]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
    · rintro ⟨i, hi⟩
      by_cases h : i.val = n
      · right
        have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h
        rw [← heq]; exact hi
      · left
        have hlt : i.val < n := by have := i.isLt; omega
        exact ⟨⟨i.val, hlt⟩, hi⟩

private lemma sumNat_congr :
    ∀ (n : Nat) (F G : Fin n → Nat), (∀ i, F i = G i) → sumNat n F = sumNat n G
  | 0, _, _, _ => rfl
  | n + 1, F, G, h => by
    dsimp only [sumNat]
    rw [sumNat_congr n _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private lemma sumNat_zero : ∀ n : Nat, sumNat n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by dsimp only [sumNat]; rw [sumNat_zero n]

private lemma sumNat_ones : ∀ n : Nat, sumNat n (fun _ => 1) = n
  | 0 => rfl
  | n + 1 => by dsimp only [sumNat]; rw [sumNat_ones n]

private lemma sumNat_add :
    ∀ (n : Nat) (F G : Fin n → Nat),
      sumNat n (fun i => F i + G i) = sumNat n F + sumNat n G
  | 0, _, _ => rfl
  | n + 1, F, G => by dsimp only [sumNat]; rw [sumNat_add n]; omega

private lemma sumNat_mul_left (c : Nat) :
    ∀ (n : Nat) (F : Fin n → Nat),
      sumNat n (fun i => c * F i) = c * sumNat n F
  | 0, _ => by dsimp only [sumNat]; omega
  | n + 1, F => by dsimp only [sumNat]; rw [sumNat_mul_left c n, Nat.mul_add]

private lemma sumNat_swap :
    ∀ (m n : Nat) (F : Fin m → Fin n → Nat),
      sumNat m (fun x => sumNat n (fun y => F x y)) =
        sumNat n (fun y => sumNat m (fun x => F x y))
  | 0, n, _ => by dsimp only [sumNat]; exact (sumNat_zero n).symm
  | m + 1, n, F => by dsimp only [sumNat]; rw [sumNat_swap m n, ← sumNat_add]

private lemma sumNat_indicator :
    ∀ (n : Nat) (a : Fin n) (F : Fin n → Nat),
      sumNat n (fun i => if i = a then F i else 0) = F a
  | 0, a, _ => absurd a.isLt (Nat.not_lt_zero _)
  | n + 1, a, F => by
    dsimp only [sumNat]
    by_cases ha : a.val = n
    · have ha_eq : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext ha
      have hzero : sumNat n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = a
          then F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) = 0 := by
        rw [sumNat_congr n _ (fun _ => 0)]
        · exact sumNat_zero n
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ a := by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; have hi := i.isLt; omega
          simp [hne]
      rw [hzero, Nat.zero_add, ha_eq]
      simp
    · have hlt : a.val < n := by have := a.isLt; omega
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      rw [if_neg hne, Nat.add_zero]
      have ih := sumNat_indicator n ⟨a.val, hlt⟩ (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have heq : sumNat n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = a
          then F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) =
          sumNat n (fun i => if i = (⟨a.val, hlt⟩ : Fin n)
          then F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) := by
        apply sumNat_congr
        intro i
        by_cases hv : i.val = a.val
        · have h2 : i = (⟨a.val, hlt⟩ : Fin n) := Fin.ext hv
          simp [h2]
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ a :=
            fun h => hv (congrArg Fin.val h)
          have h2 : i ≠ (⟨a.val, hlt⟩ : Fin n) := fun h => hv (congrArg Fin.val h)
          simp [h1, h2]
      rw [heq, ih]

private lemma sumNat_bij {n : Nat} (π πinv : Fin n → Fin n)
    (h1 : ∀ i, πinv (π i) = i) (h2 : ∀ i, π (πinv i) = i) (F : Fin n → Nat) :
    sumNat n (fun i => F (π i)) = sumNat n F := by
  calc
    sumNat n (fun i => F (π i))
        = sumNat n (fun i => sumNat n (fun j => if j = π i then F j else 0)) := by
          apply sumNat_congr; intro i; exact (sumNat_indicator n (π i) F).symm
    _ = sumNat n (fun j => sumNat n (fun i => if j = π i then F j else 0)) :=
        sumNat_swap n n _
    _ = sumNat n (fun j => sumNat n (fun i => if i = πinv j then F j else 0)) := by
        apply sumNat_congr; intro j; apply sumNat_congr; intro i
        by_cases hij : j = π i
        · have hinv : i = πinv j := by rw [hij, h1]
          rw [if_pos hij, if_pos hinv]
        · have hinv : i ≠ πinv j := by
            intro h; apply hij; rw [h, h2]
          rw [if_neg hij, if_neg hinv]
    _ = sumNat n F := by
        apply sumNat_congr; intro j; exact sumNat_indicator n (πinv j) (fun _ => F j)

private def kerCount (G₁ G₂ : AbGroup) (φ : G₁.Carrier → G₂.Carrier)
    (n₁ : Nat) (of₁ : Fin n₁ → G₁.Carrier) (n₂ : Nat) (to₂ : G₂.Carrier → Fin n₂) : Nat :=
  sumNat n₁ (fun i => if to₂ (φ (of₁ i)) = to₂ G₂.zero then 1 else 0)

private def imCount (G₁ G₂ : AbGroup) (φ : G₁.Carrier → G₂.Carrier)
    (n₁ : Nat) (of₁ : Fin n₁ → G₁.Carrier) (n₂ : Nat) (to₂ : G₂.Carrier → Fin n₂) : Nat :=
  sumNat n₂ (fun j => if existsFin n₁ (fun i => decide (to₂ (φ (of₁ i)) = j)) = true then 1 else 0)

private lemma hom_card_mul (G₁ G₂ : AbGroup) (φ : G₁.Carrier → G₂.Carrier)
    (hadd : ∀ a b, φ (G₁.add a b) = G₂.add (φ a) (φ b))
    {n₁ n₂ : Nat}
    (to₁ : G₁.Carrier → Fin n₁) (of₁ : Fin n₁ → G₁.Carrier)
    (hl₁ : ∀ a, of₁ (to₁ a) = a) (hr₁ : ∀ i, to₁ (of₁ i) = i)
    (to₂ : G₂.Carrier → Fin n₂) (of₂ : Fin n₂ → G₂.Carrier)
    (hl₂ : ∀ a, of₂ (to₂ a) = a) :
    n₁ = kerCount G₁ G₂ φ n₁ of₁ n₂ to₂ * imCount G₁ G₂ φ n₁ of₁ n₂ to₂ := by
  have hfib : ∀ j : Fin n₂,
      sumNat n₁ (fun i => if to₂ (φ (of₁ i)) = j then 1 else 0) =
        kerCount G₁ G₂ φ n₁ of₁ n₂ to₂ *
          (if existsFin n₁ (fun i => decide (to₂ (φ (of₁ i)) = j)) = true then 1 else 0) := by
    intro j
    cases hex : existsFin n₁ (fun i => decide (to₂ (φ (of₁ i)) = j))
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
      rw [sumNat_congr n₁ _ (fun _ => 0)]
      · exact sumNat_zero n₁
      · intro i
        have hne : to₂ (φ (of₁ i)) ≠ j := by
          intro heq
          have htr : existsFin n₁ (fun k => decide (to₂ (φ (of₁ k)) = j)) = true :=
            (existsFin_eq_true n₁ _).mpr ⟨i, by simp [heq]⟩
          rw [hex] at htr
          exact Bool.noConfusion htr
        simp [hne]
    · simp only [↓reduceIte, Nat.mul_one]
      rcases (existsFin_eq_true n₁ _).mp hex with ⟨i₀, hi₀⟩
      have hi₀_eq : to₂ (φ (of₁ i₀)) = j := of_decide_eq_true hi₀
      let π : Fin n₁ → Fin n₁ := fun i => to₁ (G₁.add (of₁ i₀) (of₁ i))
      let πinv : Fin n₁ → Fin n₁ := fun i => to₁ (G₁.add (of₁ i) (G₁.neg (of₁ i₀)))
      have hπ1 : ∀ i, πinv (π i) = i := by
        intro i; dsimp only [π, πinv]
        rw [hl₁, G₁.add_comm (of₁ i₀) (of₁ i), G₁.add_assoc, G₁.add_neg, ab_add_zero, hr₁]
      have hπ2 : ∀ i, π (πinv i) = i := by
        intro i; dsimp only [π, πinv]
        rw [hl₁, G₁.add_comm (of₁ i) (G₁.neg (of₁ i₀)), ← G₁.add_assoc, G₁.add_neg,
          G₁.zero_add, hr₁]
      rw [← sumNat_bij π πinv hπ1 hπ2]
      unfold kerCount
      apply sumNat_congr
      intro i
      dsimp only [π]
      rw [hl₁, hadd]
      have hiff : to₂ (G₂.add (φ (of₁ i₀)) (φ (of₁ i))) = j ↔ to₂ (φ (of₁ i)) = to₂ G₂.zero := by
        constructor
        · intro heq
          have heq' : G₂.add (φ (of₁ i₀)) (φ (of₁ i)) = φ (of₁ i₀) := by
            have := congrArg of₂ heq
            rw [hl₂, ← hi₀_eq, hl₂] at this
            exact this
          have h0 : φ (of₁ i) = G₂.zero := by
            calc φ (of₁ i) = G₂.add G₂.zero (φ (of₁ i)) := (G₂.zero_add _).symm
              _ = G₂.add (G₂.add (G₂.neg (φ (of₁ i₀))) (φ (of₁ i₀))) (φ (of₁ i)) := by
                  rw [ab_neg_add]
              _ = G₂.add (G₂.neg (φ (of₁ i₀))) (G₂.add (φ (of₁ i₀)) (φ (of₁ i))) :=
                  G₂.add_assoc _ _ _
              _ = G₂.add (G₂.neg (φ (of₁ i₀))) (φ (of₁ i₀)) := by rw [heq']
              _ = G₂.zero := ab_neg_add _ _
          rw [h0]
        · intro heq
          have h0 : φ (of₁ i) = G₂.zero := by
            have := congrArg of₂ heq
            rw [hl₂, hl₂] at this
            exact this
          rw [h0, ab_add_zero, hi₀_eq]
      by_cases hc : to₂ (φ (of₁ i)) = to₂ G₂.zero
      · rw [if_pos (hiff.mpr hc), if_pos hc]
      · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  have h1 : n₁ = sumNat n₁ (fun i => sumNat n₂ (fun j => if j = to₂ (φ (of₁ i)) then 1 else 0)) := by
    calc n₁ = sumNat n₁ (fun _ => 1) := (sumNat_ones n₁).symm
      _ = sumNat n₁ (fun i => sumNat n₂ (fun j => if j = to₂ (φ (of₁ i)) then 1 else 0)) := by
          apply sumNat_congr
          intro i
          exact (sumNat_indicator n₂ (to₂ (φ (of₁ i))) (fun _ => 1)).symm
  calc n₁
      = sumNat n₁ (fun i => sumNat n₂ (fun j => if j = to₂ (φ (of₁ i)) then 1 else 0)) := h1
    _ = sumNat n₂ (fun j => sumNat n₁ (fun i => if j = to₂ (φ (of₁ i)) then 1 else 0)) :=
        sumNat_swap n₁ n₂ _
    _ = sumNat n₂ (fun j => kerCount G₁ G₂ φ n₁ of₁ n₂ to₂ *
          (if existsFin n₁ (fun i => decide (to₂ (φ (of₁ i)) = j)) = true then 1 else 0)) := by
        apply sumNat_congr
        intro j
        have hsym : sumNat n₁ (fun i => if j = to₂ (φ (of₁ i)) then 1 else 0) =
            sumNat n₁ (fun i => if to₂ (φ (of₁ i)) = j then 1 else 0) := by
          apply sumNat_congr; intro i
          by_cases h : to₂ (φ (of₁ i)) = j
          · simp [h]
          · have h' : j ≠ to₂ (φ (of₁ i)) := fun heq => h heq.symm
            simp [h, h']
        rw [hsym, hfib j]
    _ = kerCount G₁ G₂ φ n₁ of₁ n₂ to₂ * imCount G₁ G₂ φ n₁ of₁ n₂ to₂ := by
        unfold imCount
        exact sumNat_mul_left _ n₂ _

private lemma inj_kerCount_eq_one (G₁ G₂ : AbGroup) (φ : G₁.Carrier → G₂.Carrier)
    (hzero : φ G₁.zero = G₂.zero) (hinj : ∀ x y, φ x = φ y → x = y)
    {n₁ n₂ : Nat}
    (to₁ : G₁.Carrier → Fin n₁) (of₁ : Fin n₁ → G₁.Carrier)
    (hl₁ : ∀ a, of₁ (to₁ a) = a) (hr₁ : ∀ i, to₁ (of₁ i) = i)
    (to₂ : G₂.Carrier → Fin n₂) (of₂ : Fin n₂ → G₂.Carrier) (hl₂ : ∀ a, of₂ (to₂ a) = a) :
    kerCount G₁ G₂ φ n₁ of₁ n₂ to₂ = 1 := by
  unfold kerCount
  have heq : sumNat n₁ (fun i => if to₂ (φ (of₁ i)) = to₂ G₂.zero then 1 else 0) =
      sumNat n₁ (fun i => if i = to₁ G₁.zero then 1 else 0) := by
    apply sumNat_congr; intro i
    have hiff : to₂ (φ (of₁ i)) = to₂ G₂.zero ↔ i = to₁ G₁.zero := by
      constructor
      · intro h
        have h1 : φ (of₁ i) = G₂.zero := by
          have := congrArg of₂ h; rw [hl₂, hl₂] at this; exact this
        rw [← hzero] at h1
        have h2 := hinj _ _ h1
        have h3 := congrArg to₁ h2
        rw [hr₁] at h3
        exact h3
      · intro h; rw [h, hl₁, hzero]
    by_cases hc : i = to₁ G₁.zero
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  rw [heq]
  exact sumNat_indicator n₁ (to₁ G₁.zero) (fun _ => 1)

private lemma surj_imCount_eq_card (G₁ G₂ : AbGroup) (φ : G₁.Carrier → G₂.Carrier)
    (hsurj : ∀ y, ∃ x, φ x = y)
    {n₁ n₂ : Nat}
    (to₁ : G₁.Carrier → Fin n₁) (of₁ : Fin n₁ → G₁.Carrier) (hl₁ : ∀ a, of₁ (to₁ a) = a)
    (to₂ : G₂.Carrier → Fin n₂) (of₂ : Fin n₂ → G₂.Carrier) (hr₂ : ∀ j, to₂ (of₂ j) = j) :
    imCount G₁ G₂ φ n₁ of₁ n₂ to₂ = n₂ := by
  unfold imCount
  calc sumNat n₂ (fun j => if existsFin n₁ (fun i => decide (to₂ (φ (of₁ i)) = j)) = true then 1 else 0)
      = sumNat n₂ (fun _ => 1) := by
        apply sumNat_congr; intro j
        rcases hsurj (of₂ j) with ⟨x, hx⟩
        have htr : existsFin n₁ (fun i => decide (to₂ (φ (of₁ i)) = j)) = true :=
          (existsFin_eq_true n₁ _).mpr ⟨to₁ x, by rw [hl₁, hx, hr₂]; simp⟩
        simp [htr]
    _ = n₂ := sumNat_ones n₂

private lemma exact_imCount_eq_kerCount (G₁ G₂ G₃ : AbGroup)
    (φ : G₁.Carrier → G₂.Carrier) (ψ : G₂.Carrier → G₃.Carrier)
    (hexact : ∀ y, ψ y = G₃.zero ↔ ∃ x, φ x = y)
    {n₁ n₂ n₃ : Nat}
    (to₁ : G₁.Carrier → Fin n₁) (of₁ : Fin n₁ → G₁.Carrier) (hl₁ : ∀ a, of₁ (to₁ a) = a)
    (to₂ : G₂.Carrier → Fin n₂) (of₂ : Fin n₂ → G₂.Carrier)
    (hl₂ : ∀ a, of₂ (to₂ a) = a) (hr₂ : ∀ j, to₂ (of₂ j) = j)
    (to₃ : G₃.Carrier → Fin n₃) (of₃ : Fin n₃ → G₃.Carrier) (hl₃ : ∀ a, of₃ (to₃ a) = a) :
    imCount G₁ G₂ φ n₁ of₁ n₂ to₂ = kerCount G₂ G₃ ψ n₂ of₂ n₃ to₃ := by
  unfold imCount kerCount
  apply sumNat_congr; intro j
  have hiff : existsFin n₁ (fun i => decide (to₂ (φ (of₁ i)) = j)) = true ↔
      to₃ (ψ (of₂ j)) = to₃ G₃.zero := by
    rw [existsFin_eq_true]
    constructor
    · rintro ⟨i, hi⟩
      have h1 : to₂ (φ (of₁ i)) = j := of_decide_eq_true hi
      have h2 : φ (of₁ i) = of₂ j := by
        have := congrArg of₂ h1; rw [hl₂] at this; exact this
      have h3 : ψ (of₂ j) = G₃.zero := (hexact (of₂ j)).mpr ⟨of₁ i, h2⟩
      rw [h3]
    · intro h
      have h1 : ψ (of₂ j) = G₃.zero := by
        have := congrArg of₃ h; rw [hl₃, hl₃] at this; exact this
      rcases (hexact (of₂ j)).mp h1 with ⟨x, hx⟩
      refine ⟨to₁ x, ?_⟩
      rw [hl₁, hx, hr₂]
      simp
  by_cases hc : to₃ (ψ (of₂ j)) = to₃ G₃.zero
  · rw [if_pos (hiff.mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]

private lemma riemann_roch_card (S : AdelicSystem) (D D' : Subgroup S.A)
    (hsub : ∀ x, D.mem x → D'.mem x) (h0 h0' deg h1 h1' : Nat)
    (c0 : HasCard (H0 S D) h0) (c0' : HasCard (H0 S D') h0')
    (cdeg : HasCard (DivQuot S D D') deg)
    (c1 : HasCard (H1 S D) h1) (c1' : HasCard (H1 S D') h1') :
    h0' * h1 = h0 * deg * h1' := by
  rcases exact_sequence S D D' hsub with ⟨hinj, hex1, hex2, hex3, hsurj⟩
  rcases c0 with ⟨to0, of0, hl0, hr0⟩
  rcases c0' with ⟨to0', of0', hl0', hr0'⟩
  rcases cdeg with ⟨toQ, ofQ, hlQ, hrQ⟩
  rcases c1 with ⟨to1, of1, hl1, hr1⟩
  rcases c1' with ⟨to1', of1', hl1', hr1'⟩
  let G0 := h0Group S D
  let G0' := h0Group S D'
  let GQ := divQuotGroup S D D'
  let G1 := subQuotGroup S.A (sumSubgroup S.K D)
  let G1' := subQuotGroup S.A (sumSubgroup S.K D')
  have hm0 : h0 = kerCount G0 G0' (mapH0 hsub) h0 of0 h0' to0' *
      imCount G0 G0' (mapH0 hsub) h0 of0 h0' to0' :=
    hom_card_mul G0 G0' (mapH0 hsub) (fun _ _ => rfl) to0 of0 hl0 hr0 to0' of0' hl0'
  have hk0 : kerCount G0 G0' (mapH0 hsub) h0 of0 h0' to0' = 1 :=
    inj_kerCount_eq_one G0 G0' (mapH0 hsub) rfl hinj to0 of0 hl0 hr0 to0' of0' hl0'
  have him0 : h0 = imCount G0 G0' (mapH0 hsub) h0 of0 h0' to0' := by
    rw [hk0, Nat.one_mul] at hm0; exact hm0
  have hm0' : h0' = kerCount G0' GQ (@mapH0ToQuot S D D') h0' of0' deg toQ *
      imCount G0' GQ (@mapH0ToQuot S D D') h0' of0' deg toQ :=
    hom_card_mul G0' GQ (@mapH0ToQuot S D D') (fun _ _ => rfl) to0' of0' hl0' hr0' toQ ofQ hlQ
  have hlink1 : imCount G0 G0' (mapH0 hsub) h0 of0 h0' to0' =
      kerCount G0' GQ (@mapH0ToQuot S D D') h0' of0' deg toQ :=
    exact_imCount_eq_kerCount G0 G0' GQ (mapH0 hsub) (@mapH0ToQuot S D D') hex1
      to0 of0 hl0 to0' of0' hl0' hr0' toQ ofQ hlQ
  have hmQ : deg = kerCount GQ G1 (@connectingMap S D D') deg ofQ h1 to1 *
      imCount GQ G1 (@connectingMap S D D') deg ofQ h1 to1 :=
    hom_card_mul GQ G1 (@connectingMap S D D')
      (Quot.ind (fun _ => Quot.ind (fun _ => rfl)))
      toQ ofQ hlQ hrQ to1 of1 hl1
  have hlink2 : imCount G0' GQ (@mapH0ToQuot S D D') h0' of0' deg toQ =
      kerCount GQ G1 (@connectingMap S D D') deg ofQ h1 to1 :=
    exact_imCount_eq_kerCount G0' GQ G1 (@mapH0ToQuot S D D') (@connectingMap S D D') hex2
      to0' of0' hl0' toQ ofQ hlQ hrQ to1 of1 hl1
  have hm1 : h1 = kerCount G1 G1' (mapH1 hsub) h1 of1 h1' to1' *
      imCount G1 G1' (mapH1 hsub) h1 of1 h1' to1' :=
    hom_card_mul G1 G1' (mapH1 hsub)
      (Quot.ind (fun _ => Quot.ind (fun _ => rfl)))
      to1 of1 hl1 hr1 to1' of1' hl1'
  have hlink3 : imCount GQ G1 (@connectingMap S D D') deg ofQ h1 to1 =
      kerCount G1 G1' (mapH1 hsub) h1 of1 h1' to1' :=
    exact_imCount_eq_kerCount GQ G1 G1' (@connectingMap S D D') (mapH1 hsub) hex3
      toQ ofQ hlQ to1 of1 hl1 hr1 to1' of1' hl1'
  have hsurj1 : imCount G1 G1' (mapH1 hsub) h1 of1 h1' to1' = h1' :=
    surj_imCount_eq_card G1 G1' (mapH1 hsub) hsurj to1 of1 hl1 to1' of1' hr1'
  let a := imCount G0' GQ (@mapH0ToQuot S D D') h0' of0' deg toQ
  let b := imCount GQ G1 (@connectingMap S D D') deg ofQ h1 to1
  have h0'_eq : h0' = h0 * a := by
    calc h0' = kerCount G0' GQ (@mapH0ToQuot S D D') h0' of0' deg toQ * a := hm0'
      _ = imCount G0 G0' (mapH0 hsub) h0 of0 h0' to0' * a := by rw [← hlink1]
      _ = h0 * a := by rw [← him0]
  have deg_eq : deg = a * b := by
    calc deg = kerCount GQ G1 (@connectingMap S D D') deg ofQ h1 to1 * b := hmQ
      _ = a * b := by rw [← hlink2]
  have h1_eq : h1 = b * h1' := by
    calc h1 = kerCount G1 G1' (mapH1 hsub) h1 of1 h1' to1' *
          imCount G1 G1' (mapH1 hsub) h1 of1 h1' to1' := hm1
      _ = b * h1' := by rw [← hlink3, hsurj1]
  calc h0' * h1 = (h0 * a) * (b * h1') := by rw [h0'_eq, h1_eq]
    _ = h0 * (a * b) * h1' := by rw [Nat.mul_assoc, ← Nat.mul_assoc a b h1', ← Nat.mul_assoc]
    _ = h0 * deg * h1' := by rw [← deg_eq]

-- Nontrivial H¹ witness over A = Bool × Bool
private def bool2Group : AbGroup where
  Carrier := Bool × Bool
  zero := (false, false)
  add a b := (xor a.1 b.1, xor a.2 b.2)
  neg a := a
  add_comm := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  add_assoc := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  zero_add := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  add_neg := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

private def diagK : Subgroup bool2Group where
  mem p := p.1 = p.2
  zero_mem := rfl
  add_mem := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h1 h2; dsimp only at h1 h2 ⊢; rw [h1, h2]; rfl
  neg_mem := fun h => h

private def trivD : Subgroup bool2Group where
  mem p := p = (false, false)
  zero_mem := rfl
  add_mem := by rintro a b rfl rfl; rfl
  neg_mem := fun h => h

private def fstD' : Subgroup bool2Group where
  mem p := p.2 = false
  zero_mem := rfl
  add_mem := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h1 h2; dsimp only at h1 h2 ⊢; rw [h1, h2]; rfl
  neg_mem := fun h => h

private lemma nontrivial_h1_witness :
    ∃ (S : AdelicSystem) (D D' : Subgroup S.A),
      (∀ x, D.mem x → D'.mem x) ∧
      HasCard (H1 S D) 2 ∧
      HasCard (H1 S D') 1 := by
  refine ⟨⟨bool2Group, diagK⟩, trivD, fstD', ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ h; cases h; rfl
  · let toFin : H1 ⟨bool2Group, diagK⟩ trivD → Fin 2 :=
      Quot.lift (fun p => if xor p.1 p.2 then ⟨1, by omega⟩ else ⟨0, by omega⟩) (by
        rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨⟨k1, k2⟩, ⟨d1, d2⟩, hk, hd, heq⟩
        dsimp only [diagK, trivD, bool2Group] at hk hd heq
        cases hd
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases k1 <;> cases k2 <;> simp_all)
    let ofFin : Fin 2 → H1 ⟨bool2Group, diagK⟩ trivD := fun i =>
      if i.val = 0 then Quot.mk _ (false, false) else Quot.mk _ (true, false)
    refine ⟨toFin, ofFin, ?_, ?_⟩
    · refine Quot.ind (fun p => ?_)
      rcases p with ⟨a, b⟩
      cases a <;> cases b
      · rfl
      · apply Quot.sound
        exact ⟨(true, true), (false, false), rfl, rfl, rfl⟩
      · rfl
      · apply Quot.sound
        exact ⟨(true, true), (false, false), rfl, rfl, rfl⟩
    · intro i
      rcases i with ⟨v, hv⟩
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl <;> rfl
  · refine ⟨fun _ => ⟨0, by omega⟩, fun _ => Quot.mk _ (false, false), ?_, ?_⟩
    · refine Quot.ind (fun p => ?_)
      rcases p with ⟨a, b⟩
      apply Quot.sound
      exact ⟨(b, b), (xor a b, false), rfl, rfl, by cases a <;> cases b <;> rfl⟩
    · intro i
      rcases i with ⟨v, hv⟩
      have : v = 0 := by omega
      subst this; rfl

end OMA.P_mo_254043

theorem OMA.solution : type_of% @OMA.S_mo_254043.main :=
  ⟨OMA.P_mo_254043.exact_sequence,
   OMA.P_mo_254043.riemann_roch_card,
   OMA.P_mo_254043.nontrivial_h1_witness⟩
