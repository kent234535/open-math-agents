import OMAStatements.S_mo_320766

/-!
# Complete First-Principles Proof of mo-320766

Constructive (zero `Classical.choice`) proof of `OMA.S_mo_320766.main`:
1. Artin's linear independence of monoid characters and `k`-algebra homomorphisms.
2. Construction of the base-change `K`-algebra `A ⊗_k K`, classification of
   `K`-algebra homomorphisms `K^n → K`, bijection `Π(A) ≃ Fin A.deg`,
   bijectivity / `G`-equivariance / naturality of `Φ_A`, and Tannakian
   reconstruction `η_A : A ≃ Map_G(Π(A), K)` via a characteristic-free trace
   retraction.
3. Galois / Tannakian descent `Ψ_X : Map_G(X, K) ⊗_k K ≃ Map(X, K)` and
   `G`-equivariant bijection `X ≃ Π(Map_G(X, K))` for every finite `G`-set `X`.
4. Concrete non-degenerate instantiation on `𝔽_9 / 𝔽_3` (`G = ℤ/2ℤ`).
-/

namespace OMA.P_mo_320766

open OMA.S_mo_320766

/-! ## Section 1: Field, Finite Group, `KAlg`, and `fieldFinSum` Lemmas -/

private theorem field_add_zero (K : FieldStruct) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem field_add_right_neg (K : FieldStruct) (a : K.Carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem field_add_cancel_left (K : FieldStruct) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private theorem field_sub_eq_zero (K : FieldStruct) {a b : K.Carrier}
    (h : K.add a (K.neg b) = K.zero) : a = b := by
  have h1 := congrArg (fun x => K.add x b) h
  rw [K.add_assoc, K.add_left_neg, field_add_zero, K.zero_add] at h1
  exact h1

private theorem field_neg_zero (K : FieldStruct) : K.neg K.zero = K.zero := by
  have h := K.add_left_neg K.zero
  rw [field_add_zero] at h
  exact h

private theorem field_neg_add (K : FieldStruct) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  apply field_add_cancel_left K (a := K.add a b)
  rw [field_add_right_neg, K.add_assoc, ← K.add_assoc b (K.neg a) (K.neg b),
      K.add_comm b (K.neg a), K.add_assoc (K.neg a) b (K.neg b),
      field_add_right_neg, field_add_zero, field_add_right_neg]

private theorem field_mul_one (K : FieldStruct) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem field_right_distrib (K : FieldStruct) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem field_mul_zero (K : FieldStruct) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, field_add_zero]
  exact field_add_cancel_left K h

private theorem field_zero_mul (K : FieldStruct) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm]; exact field_mul_zero K a

private theorem field_mul_neg (K : FieldStruct) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply field_add_cancel_left K (a := K.mul a b)
  rw [← K.left_distrib, field_add_right_neg, field_mul_zero, field_add_right_neg]

private theorem field_mul_eq_zero (K : FieldStruct) {a b : K.Carrier}
    (h : K.mul a b = K.zero) : a = K.zero ∨ b = K.zero := by
  let _ := K.decEq
  by_cases ha : a = K.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (K.mul (K.inv a)) h
    rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv_cancel a ha, K.one_mul, field_mul_zero] at h1
    exact h1

private theorem field_add_add_add (K : FieldStruct) (a b c d : K.Carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]

private theorem fieldFinSum_zero (K : FieldStruct) (n : Nat) :
    fieldFinSum K (fun _ : Fin n => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K.add (fieldFinSum K (fun _ : Fin n => K.zero)) K.zero = K.zero
    rw [ih, K.zero_add]

private theorem fieldFinSum_congr (K : FieldStruct) {n : Nat} {f g : Fin n → K.Carrier}
    (h : ∀ i, f i = g i) : fieldFinSum K f = fieldFinSum K g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K.add (fieldFinSum K _) (f ⟨n, Nat.lt_succ_self n⟩) =
           K.add (fieldFinSum K _) (g ⟨n, Nat.lt_succ_self n⟩)
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h]

private theorem fieldFinSum_add (K : FieldStruct) {n : Nat} (f g : Fin n → K.Carrier) :
    fieldFinSum K (fun i => K.add (f i) (g i)) = K.add (fieldFinSum K f) (fieldFinSum K g) := by
  induction n with
  | zero => exact (K.zero_add K.zero).symm
  | succ n ih =>
    change K.add (fieldFinSum K (fun i : Fin n => K.add (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                                                       (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                 (K.add (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩)) =
           K.add (K.add (fieldFinSum K _) (f ⟨n, Nat.lt_succ_self n⟩))
                 (K.add (fieldFinSum K _) (g ⟨n, Nat.lt_succ_self n⟩))
    rw [ih, field_add_add_add]

private theorem fieldFinSum_mul_left (K : FieldStruct) {n : Nat} (c : K.Carrier) (f : Fin n → K.Carrier) :
    fieldFinSum K (fun i => K.mul c (f i)) = K.mul c (fieldFinSum K f) := by
  induction n with
  | zero => exact (field_mul_zero K c).symm
  | succ n ih =>
    change K.add (fieldFinSum K (fun i : Fin n => K.mul c (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                 (K.mul c (f ⟨n, Nat.lt_succ_self n⟩)) =
           K.mul c (K.add (fieldFinSum K _) (f ⟨n, Nat.lt_succ_self n⟩))
    rw [ih, K.left_distrib]

private theorem fieldFinSum_mul_right (K : FieldStruct) {n : Nat} (f : Fin n → K.Carrier) (c : K.Carrier) :
    fieldFinSum K (fun i => K.mul (f i) c) = K.mul (fieldFinSum K f) c := by
  have h1 : fieldFinSum K (fun i => K.mul (f i) c) = fieldFinSum K (fun i => K.mul c (f i)) :=
    fieldFinSum_congr K fun i => K.mul_comm (f i) c
  rw [h1, fieldFinSum_mul_left, K.mul_comm]

private theorem fieldFinSum_ite_eq (K : FieldStruct) {n : Nat} (i0 : Fin n) (v : K.Carrier) :
    fieldFinSum K (fun i : Fin n => if i = i0 then v else K.zero) = v := by
  induction n with
  | zero => exact i0.elim0
  | succ n ih =>
    change K.add (fieldFinSum K (fun i : Fin n =>
                    if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = i0 then v else K.zero))
                 (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i0 then v else K.zero) = v
    by_cases h : i0.val = n
    · have hi0 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i0 := Fin.ext h.symm
      rw [if_pos hi0]
      have hz : fieldFinSum K (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = i0 then v else K.zero) = K.zero := by
        rw [fieldFinSum_congr K (g := fun _ => K.zero) (fun i => by
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ i0 := by
            intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          rw [if_neg hne]), fieldFinSum_zero]
      rw [hz, K.zero_add]
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i0 := by
        intro heq; exact h (congrArg Fin.val heq).symm
      rw [if_neg hne, field_add_zero]
      have hlt : i0.val < n := by have := i0.isLt; omega
      have hcongr : fieldFinSum K (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = i0 then v else K.zero) =
          fieldFinSum K (fun i : Fin n => if i = ⟨i0.val, hlt⟩ then v else K.zero) := by
        apply fieldFinSum_congr; intro i
        by_cases he : i = ⟨i0.val, hlt⟩
        · have he' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = i0 :=
            Fin.ext (by have := congrArg Fin.val he; exact this)
          rw [if_pos he', if_pos he]
        · have he' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ i0 := by
            intro hc; exact he (Fin.ext (congrArg (@Fin.val (n + 1)) hc))
          rw [if_neg he', if_neg he]
      rw [hcongr, ih ⟨i0.val, hlt⟩]

private def finSkip {n : Nat} (i0 : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.val < i0.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

private theorem finSkip_ne {n : Nat} (i0 : Fin (n + 1)) (j : Fin n) : finSkip i0 j ≠ i0 := by
  unfold finSkip
  split
  · next h => intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  · next h => intro heq; have := congrArg Fin.val heq; dsimp only at this; omega

private theorem finSkip_inj {n : Nat} (i0 : Fin (n + 1)) {j1 j2 : Fin n}
    (h : finSkip i0 j1 = finSkip i0 j2) : j1 = j2 := by
  unfold finSkip at h
  split at h <;> split at h
  · exact Fin.ext (congrArg (@Fin.val (n + 1)) h)
  · have := congrArg Fin.val h; dsimp only at this; omega
  · have := congrArg Fin.val h; dsimp only at this; omega
  · have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)

private def finUnskip {n : Nat} (i0 : Fin (n + 1)) (x : Fin (n + 1)) (hx : x ≠ i0) : Fin n :=
  if h : x.val < i0.val then ⟨x.val, by have := i0.isLt; omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ i0.val := fun heq => hx (Fin.ext heq)
    have := x.isLt; omega⟩

private theorem finSkip_unskip {n : Nat} (i0 x : Fin (n + 1)) (hx : x ≠ i0) :
    finSkip i0 (finUnskip i0 x hx) = x := by
  unfold finSkip finUnskip
  by_cases h : x.val < i0.val
  · simp [h]
  · have hne : x.val ≠ i0.val := fun heq => hx (Fin.ext heq)
    have hnot : ¬ (x.val - 1 < i0.val) := by omega
    simp [h, hnot]
    exact Fin.ext (by dsimp only; omega)

private theorem fieldFinSum_remove (K : FieldStruct) :
    ∀ {n : Nat} (i0 : Fin (n + 1)) (f : Fin (n + 1) → K.Carrier),
      fieldFinSum K f = K.add (f i0) (fieldFinSum K (fun j : Fin n => f (finSkip i0 j)))
  | 0, i0, f => by
    have hi0 : i0 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := i0.isLt; omega)
    subst hi0
    change K.add K.zero (f ⟨0, Nat.zero_lt_one⟩) = K.add (f ⟨0, Nat.zero_lt_one⟩) K.zero
    rw [K.add_comm]
  | n + 1, i0, f => by
    by_cases hlast : i0.val = n + 1
    · have hi0 : i0 = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hlast
      subst hi0
      change K.add (fieldFinSum K (fun j : Fin (n + 1) => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
                   (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
             K.add (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
                   (fieldFinSum K (fun j : Fin (n + 1) => f (finSkip ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ j)))
      rw [K.add_comm]
      apply congrArg (K.add _)
      apply fieldFinSum_congr; intro j
      apply congrArg f
      unfold finSkip
      rw [if_pos j.isLt]
    · have hlt : i0.val < n + 1 := by have := i0.isLt; omega
      let i0' : Fin (n + 1) := ⟨i0.val, hlt⟩
      change K.add (fieldFinSum K (fun j : Fin (n + 1) => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
                   (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) = _
      rw [fieldFinSum_remove K i0' (fun j : Fin (n + 1) => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]
      have hi0eq : (⟨i0'.val, Nat.lt_succ_of_lt i0'.isLt⟩ : Fin (n + 2)) = i0 := Fin.ext rfl
      rw [hi0eq, K.add_assoc]
      apply congrArg (K.add (f i0))
      change K.add (fieldFinSum K _) (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
             K.add (fieldFinSum K (fun j : Fin n => f (finSkip i0 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)))
                   (f (finSkip i0 ⟨n, Nat.lt_succ_self n⟩))
      have htail : finSkip i0 ⟨n, Nat.lt_succ_self n⟩ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        unfold finSkip
        have hnot : ¬ (n < i0.val) := by omega
        rw [if_neg hnot]
      rw [htail]
      apply congrArg (fun x => K.add x (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩))
      apply fieldFinSum_congr; intro j
      apply congrArg f
      unfold finSkip
      by_cases hj : j.val < i0.val
      · simp [i0', hj]
      · simp [i0', hj]

private theorem fieldFinSum_reindex (K : FieldStruct) :
    ∀ {n : Nat} (e : Fin n → Fin n) (eInv : Fin n → Fin n)
      (_ : ∀ i, eInv (e i) = i) (_ : ∀ i, e (eInv i) = i) (f : Fin n → K.Carrier),
      fieldFinSum K (fun i => f (e i)) = fieldFinSum K f
  | 0, _, _, _, _, _ => rfl
  | n + 1, e, eInv, hlr, hrl, f => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let i0 : Fin (n + 1) := e last
    have he_inj : ∀ a b, e a = e b → a = b := fun a b h => by
      have := congrArg eInv h; rw [hlr, hlr] at this; exact this
    rw [fieldFinSum_remove K i0 f]
    change K.add (fieldFinSum K (fun j : Fin n => f (e ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))) (f i0) = _
    rw [K.add_comm]
    apply congrArg (K.add (f i0))
    let e' : Fin n → Fin n := fun j =>
      finUnskip i0 (e ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (fun heq => by
        have := he_inj _ _ heq
        have := congrArg Fin.val this; dsimp only [last] at this; omega)
    let eInv' : Fin n → Fin n := fun j =>
      let y := eInv (finSkip i0 j)
      ⟨y.val, by
        have hne : y ≠ last := fun heq => by
          have := congrArg e heq
          rw [hrl] at this
          exact finSkip_ne i0 j this
        have hnv : y.val ≠ n := fun hv => hne (Fin.ext hv)
        have := y.isLt; omega⟩
    have hlr' : ∀ j, eInv' (e' j) = j := fun j => by
      apply Fin.ext
      dsimp only [eInv', e']
      rw [finSkip_unskip, hlr]
    have hrl' : ∀ j, e' (eInv' j) = j := fun j => by
      apply finSkip_inj i0
      dsimp only [e', eInv']
      rw [finSkip_unskip]
      have hcast : (⟨(eInv (finSkip i0 j)).val, Nat.lt_succ_of_lt (by
        have hne : eInv (finSkip i0 j) ≠ last := fun heq => by
          have := congrArg e heq; rw [hrl] at this; exact finSkip_ne i0 j this
        have hnv : (eInv (finSkip i0 j)).val ≠ n := fun hv => hne (Fin.ext hv)
        have := (eInv (finSkip i0 j)).isLt; omega)⟩ : Fin (n + 1)) = eInv (finSkip i0 j) := Fin.ext rfl
      rw [hcast, hrl]
    have hcongr : fieldFinSum K (fun j : Fin n => f (e ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
        fieldFinSum K (fun j : Fin n => f (finSkip i0 (e' j))) := by
      apply fieldFinSum_congr; intro j
      dsimp only [e']; rw [finSkip_unskip]
    rw [hcongr]
    exact fieldFinSum_reindex K e' eInv' hlr' hrl' (fun j => f (finSkip i0 j))

private theorem finGroup_mul_right_inv (G : FinGroup) (a : Fin G.order) :
    G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) (G.mul a (G.inv a))) =
            G.mul (G.inv (G.inv a)) (G.inv a) := by
    rw [← G.mul_assoc (G.inv a) a (G.inv a), G.mul_left_inv, G.one_mul]
  rw [← G.mul_assoc (G.inv (G.inv a)) (G.inv a), G.mul_left_inv, G.one_mul] at h1
  exact h1

private theorem finGroup_inv_mul (G : FinGroup) (a b : Fin G.order) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.mul_left_inv, G.one_mul, G.mul_left_inv]
  have h2 := congrArg (fun x => G.mul x (G.inv (G.mul a b))) h1
  rw [G.mul_assoc, finGroup_mul_right_inv, G.mul_one, G.one_mul] at h2
  exact h2.symm

private theorem kalg_add_zero {k : FieldStruct} (A : KAlg k) (a : A.Carrier) :
    A.add a A.zero = a := by rw [A.add_comm, A.zero_add]

private theorem kalg_add_cancel_left {k : FieldStruct} (A : KAlg k) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem kalg_right_distrib {k : FieldStruct} (A : KAlg k) (a b c : A.Carrier) :
    A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm c a, A.mul_comm c b]

private theorem kalg_mul_zero {k : FieldStruct} (A : KAlg k) (a : A.Carrier) :
    A.mul a A.zero = A.zero := by
  have h : A.add (A.mul a A.zero) (A.mul a A.zero) = A.add (A.mul a A.zero) A.zero := by
    rw [← A.left_distrib, A.zero_add, kalg_add_zero]
  exact kalg_add_cancel_left A h

private theorem kalg_zero_smul {k : FieldStruct} (A : KAlg k) (a : A.Carrier) :
    A.smul k.zero a = A.zero := by
  have h : A.add (A.smul k.zero a) (A.smul k.zero a) = A.add (A.smul k.zero a) A.zero := by
    rw [← A.add_smul, k.zero_add, kalg_add_zero]
  exact kalg_add_cancel_left A h

private theorem kalg_smul_zero {k : FieldStruct} (A : KAlg k) (r : k.Carrier) :
    A.smul r A.zero = A.zero := by
  have h : A.add (A.smul r A.zero) (A.smul r A.zero) = A.add (A.smul r A.zero) A.zero := by
    rw [← A.smul_add, A.zero_add, kalg_add_zero]
  exact kalg_add_cancel_left A h

private theorem kalgHom_ext {k : FieldStruct} {A B : KAlg k} {f g : KAlgHom A B}
    (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g; congr; exact funext h

private theorem galois_act_finSum {k : FieldStruct} (E : GaloisExt k) (σ : Fin E.G.order)
    {n : Nat} (f : Fin n → E.K.Carrier) :
    E.act σ (fieldFinSum E.K f) = fieldFinSum E.K (fun i => E.act σ (f i)) := by
  induction n with
  | zero => exact E.act_zero σ
  | succ n ih =>
    change E.act σ (E.K.add (fieldFinSum E.K _) (f ⟨n, Nat.lt_succ_self n⟩)) =
           E.K.add (fieldFinSum E.K _) (E.act σ (f ⟨n, Nat.lt_succ_self n⟩))
    rw [E.act_add, ih]

/-! ## Section 2: Part 1 — Artin's Linear Independence of Characters and Algebra Homomorphisms -/

private theorem part1a_artin_monoid_chars (M : MonoidStruct) (K : FieldStruct) :
    ∀ (r : Nat) (χ : Fin r → MonoidChar M K),
      (∀ i j : Fin r, i ≠ j → ∃ m : M.Carrier, (χ i).toFun m ≠ (χ j).toFun m) →
      ∀ c : Fin r → K.Carrier,
        (∀ m : M.Carrier, fieldFinSum K (fun i => K.mul (c i) ((χ i).toFun m)) = K.zero) →
        ∀ i : Fin r, c i = K.zero
  | 0, _, _, _, _ => fun i => i.elim0
  | n + 1, χ, hdist, c, hsum => by
    let _ := K.decEq
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let lift : Fin n → Fin (n + 1) := fun j => ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have hdist' : ∀ i j : Fin n, i ≠ j → ∃ m, (χ (lift i)).toFun m ≠ (χ (lift j)).toFun m :=
      fun i j hij => hdist (lift i) (lift j) (fun heq => hij (Fin.ext (congrArg (@Fin.val (n + 1)) heq)))
    have hclast : c last = K.zero := by
      by_cases h0 : c last = K.zero
      · exact h0
      · have hpref : ∀ j : Fin n, c (lift j) = K.zero := by
          intro j
          have hne : lift j ≠ last := fun heq => by
            have := congrArg Fin.val heq; dsimp only [lift, last] at this; omega
          rcases hdist (lift j) last hne with ⟨m0, hm0⟩
          have helim : ∀ m : M.Carrier,
              fieldFinSum K (fun i : Fin n =>
                K.mul (K.mul (c (lift i)) (K.add ((χ (lift i)).toFun m0) (K.neg ((χ last).toFun m0))))
                      ((χ (lift i)).toFun m)) = K.zero := by
            intro m
            have h1 := hsum (M.mul m0 m)
            have h2 := congrArg (K.mul (K.neg ((χ last).toFun m0))) (hsum m)
            rw [field_mul_zero] at h2
            have hcomb : K.add (fieldFinSum K (fun i : Fin (n + 1) => K.mul (c i) ((χ i).toFun (M.mul m0 m))))
                               (K.mul (K.neg ((χ last).toFun m0))
                                      (fieldFinSum K (fun i : Fin (n + 1) => K.mul (c i) ((χ i).toFun m)))) = K.zero := by
              rw [h1, h2, K.zero_add]
            rw [← fieldFinSum_mul_left, ← fieldFinSum_add] at hcomb
            have hterm : ∀ i : Fin (n + 1),
                K.add (K.mul (c i) ((χ i).toFun (M.mul m0 m)))
                      (K.mul (K.neg ((χ last).toFun m0)) (K.mul (c i) ((χ i).toFun m))) =
                K.mul (K.mul (c i) (K.add ((χ i).toFun m0) (K.neg ((χ last).toFun m0)))) ((χ i).toFun m) := by
              intro i
              rw [(χ i).map_mul, K.left_distrib (c i), field_right_distrib,
                  K.mul_assoc (c i) ((χ i).toFun m0),
                  K.mul_comm (c i) (K.neg ((χ last).toFun m0)),
                  K.mul_assoc (K.neg ((χ last).toFun m0)) (c i)]
            rw [fieldFinSum_congr K hterm] at hcomb
            change K.add (fieldFinSum K _)
                         (K.mul (K.mul (c last) (K.add ((χ last).toFun m0) (K.neg ((χ last).toFun m0))))
                                ((χ last).toFun m)) = K.zero at hcomb
            rw [field_add_right_neg, field_mul_zero, field_zero_mul, field_add_zero] at hcomb
            exact hcomb
          have hcoeff := part1a_artin_monoid_chars M K n (fun i => χ (lift i)) hdist'
            (fun i => K.mul (c (lift i)) (K.add ((χ (lift i)).toFun m0) (K.neg ((χ last).toFun m0))))
            helim j
          rcases field_mul_eq_zero K hcoeff with hcj | hdiff
          · exact hcj
          · exfalso; exact hm0 (field_sub_eq_zero K hdiff)
        have h1 := hsum M.one
        change K.add (fieldFinSum K (fun j : Fin n => K.mul (c (lift j)) ((χ (lift j)).toFun M.one)))
                     (K.mul (c last) ((χ last).toFun M.one)) = K.zero at h1
        rw [fieldFinSum_congr K (g := fun _ => K.zero) (fun j => by rw [hpref j, field_zero_mul]),
            fieldFinSum_zero, K.zero_add, (χ last).map_one, field_mul_one] at h1
        exact False.elim (h0 h1)
    intro i
    by_cases hi : i.val = n
    · have : i = last := Fin.ext hi
      rw [this]; exact hclast
    · have hlt : i.val < n := by have := i.isLt; omega
      have hsum' : ∀ m : M.Carrier,
          fieldFinSum K (fun j : Fin n => K.mul (c (lift j)) ((χ (lift j)).toFun m)) = K.zero := by
        intro m
        have hm := hsum m
        change K.add (fieldFinSum K _) (K.mul (c last) ((χ last).toFun m)) = K.zero at hm
        rw [hclast, field_zero_mul, field_add_zero] at hm
        exact hm
      exact part1a_artin_monoid_chars M K n (fun j => χ (lift j)) hdist'
        (fun j => c (lift j)) hsum' ⟨i.val, hlt⟩

private theorem part1b_artin_kalg_homs (k : FieldStruct) (E : FieldExt k) (A : KAlg k) :
    ∀ (r : Nat) (ι : Fin r → KAlgHom A E.toKAlg),
      (∀ i j : Fin r, i ≠ j → ∃ a : A.Carrier, (ι i).toFun a ≠ (ι j).toFun a) →
      ∀ c : Fin r → E.K.Carrier,
        (∀ a : A.Carrier, fieldFinSum E.K (fun i => E.K.mul (c i) ((ι i).toFun a)) = E.K.zero) →
        ∀ i : Fin r, c i = E.K.zero
  | 0, _, _, _, _ => fun i => i.elim0
  | n + 1, ι, hdist, c, hsum => by
    let _ := E.K.decEq
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let lift : Fin n → Fin (n + 1) := fun j => ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have hdist' : ∀ i j : Fin n, i ≠ j → ∃ a, (ι (lift i)).toFun a ≠ (ι (lift j)).toFun a :=
      fun i j hij => hdist (lift i) (lift j) (fun heq => hij (Fin.ext (congrArg (@Fin.val (n + 1)) heq)))
    have hclast : c last = E.K.zero := by
      by_cases h0 : c last = E.K.zero
      · exact h0
      · have hpref : ∀ j : Fin n, c (lift j) = E.K.zero := by
          intro j
          have hne : lift j ≠ last := fun heq => by
            have := congrArg Fin.val heq; dsimp only [lift, last] at this; omega
          rcases hdist (lift j) last hne with ⟨a0, ha0⟩
          have helim : ∀ a : A.Carrier,
              fieldFinSum E.K (fun i : Fin n =>
                E.K.mul (E.K.mul (c (lift i)) (E.K.add ((ι (lift i)).toFun a0) (E.K.neg ((ι last).toFun a0))))
                        ((ι (lift i)).toFun a)) = E.K.zero := by
            intro a
            have h1 := hsum (A.mul a0 a)
            have h2 := congrArg (E.K.mul (E.K.neg ((ι last).toFun a0))) (hsum a)
            rw [field_mul_zero] at h2
            have hcomb : E.K.add (fieldFinSum E.K (fun i : Fin (n + 1) => E.K.mul (c i) ((ι i).toFun (A.mul a0 a))))
                                 (E.K.mul (E.K.neg ((ι last).toFun a0))
                                          (fieldFinSum E.K (fun i : Fin (n + 1) => E.K.mul (c i) ((ι i).toFun a)))) = E.K.zero := by
              rw [h1, h2, E.K.zero_add]
            rw [← fieldFinSum_mul_left, ← fieldFinSum_add] at hcomb
            have hterm : ∀ i : Fin (n + 1),
                E.K.add (E.K.mul (c i) ((ι i).toFun (A.mul a0 a)))
                        (E.K.mul (E.K.neg ((ι last).toFun a0)) (E.K.mul (c i) ((ι i).toFun a))) =
                E.K.mul (E.K.mul (c i) (E.K.add ((ι i).toFun a0) (E.K.neg ((ι last).toFun a0)))) ((ι i).toFun a) := by
              intro i
              rw [(ι i).map_mul, E.K.left_distrib (c i), field_right_distrib,
                  E.K.mul_assoc (c i) ((ι i).toFun a0),
                  E.K.mul_comm (c i) (E.K.neg ((ι last).toFun a0)),
                  E.K.mul_assoc (E.K.neg ((ι last).toFun a0)) (c i)]
            rw [fieldFinSum_congr E.K hterm] at hcomb
            change E.K.add (fieldFinSum E.K _)
                           (E.K.mul (E.K.mul (c last) (E.K.add ((ι last).toFun a0) (E.K.neg ((ι last).toFun a0))))
                                    ((ι last).toFun a)) = E.K.zero at hcomb
            rw [field_add_right_neg, field_mul_zero, field_zero_mul, field_add_zero] at hcomb
            exact hcomb
          have hcoeff := part1b_artin_kalg_homs k E A n (fun i => ι (lift i)) hdist'
            (fun i => E.K.mul (c (lift i)) (E.K.add ((ι (lift i)).toFun a0) (E.K.neg ((ι last).toFun a0))))
            helim j
          rcases field_mul_eq_zero E.K hcoeff with hcj | hdiff
          · exact hcj
          · exfalso; exact ha0 (field_sub_eq_zero E.K hdiff)
        have h1 := hsum A.one
        change E.K.add (fieldFinSum E.K (fun j : Fin n => E.K.mul (c (lift j)) ((ι (lift j)).toFun A.one)))
                       (E.K.mul (c last) ((ι last).toFun A.one)) = E.K.zero at h1
        rw [fieldFinSum_congr E.K (g := fun _ => E.K.zero) (fun j => by rw [hpref j, field_zero_mul]),
            fieldFinSum_zero, E.K.zero_add, (ι last).map_one, field_mul_one] at h1
        exact False.elim (h0 h1)
    intro i
    by_cases hi : i.val = n
    · have : i = last := Fin.ext hi
      rw [this]; exact hclast
    · have hlt : i.val < n := by have := i.isLt; omega
      have hsum' : ∀ a : A.Carrier,
          fieldFinSum E.K (fun j : Fin n => E.K.mul (c (lift j)) ((ι (lift j)).toFun a)) = E.K.zero := by
        intro a
        have ha := hsum a
        change E.K.add (fieldFinSum E.K _) (E.K.mul (c last) ((ι last).toFun a)) = E.K.zero at ha
        rw [hclast, field_zero_mul, field_add_zero] at ha
        exact ha
      exact part1b_artin_kalg_homs k E A n (fun j => ι (lift j)) hdist'
        (fun j => c (lift j)) hsum' ⟨i.val, hlt⟩

/-! ## Section 3: Base Change `A ⊗_k K` Algebra Structure and Basic Properties -/

private theorem rawTensorSmul_append {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (c : E.K.Carrier) (l1 l2 : List (A.Carrier × E.K.Carrier)) :
    rawTensorSmul A E c (l1 ++ l2) = rawTensorSmul A E c l1 ++ rawTensorSmul A E c l2 :=
  List.map_append

private theorem rawTensorNeg_append {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (l1 l2 : List (A.Carrier × E.K.Carrier)) :
    rawTensorNeg A E (l1 ++ l2) = rawTensorNeg A E l1 ++ rawTensorNeg A E l2 :=
  List.map_append

private theorem tensorRel_smul_congr {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (c : E.K.Carrier) {l1 l2 : List (A.Carrier × E.K.Carrier)}
    (h : TensorRel A E l1 l2) :
    TensorRel A E (rawTensorSmul A E c l1) (rawTensorSmul A E c l2) := by
  induction h with
  | refl l => exact TensorRel.refl _
  | symm _ ih => exact TensorRel.symm ih
  | trans _ _ ih1 ih2 => exact TensorRel.trans ih1 ih2
  | append_congr _ _ ih1 ih2 =>
    rw [rawTensorSmul_append, rawTensorSmul_append]
    exact TensorRel.append_congr ih1 ih2
  | append_comm u v =>
    rw [rawTensorSmul_append, rawTensorSmul_append]
    exact TensorRel.append_comm _ _
  | add_left a1 a2 d => exact TensorRel.add_left a1 a2 (E.K.mul c d)
  | add_right a d1 d2 =>
    change TensorRel A E [(a, E.K.mul c (E.K.add d1 d2))] [(a, E.K.mul c d1), (a, E.K.mul c d2)]
    rw [E.K.left_distrib]
    exact TensorRel.add_right a (E.K.mul c d1) (E.K.mul c d2)
  | zero_left d => exact TensorRel.zero_left (E.K.mul c d)
  | zero_right a =>
    change TensorRel A E [(a, E.K.mul c E.K.zero)] []
    rw [field_mul_zero]
    exact TensorRel.zero_right a
  | smul_mid r a d =>
    change TensorRel A E [(A.smul r a, E.K.mul c d)] [(a, E.K.mul c (E.K.mul (E.embed r) d))]
    rw [← E.K.mul_assoc, E.K.mul_comm c (E.embed r), E.K.mul_assoc]
    exact TensorRel.smul_mid r a (E.K.mul c d)

private theorem tensorRel_neg_congr {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    {l1 l2 : List (A.Carrier × E.K.Carrier)} (h : TensorRel A E l1 l2) :
    TensorRel A E (rawTensorNeg A E l1) (rawTensorNeg A E l2) := by
  induction h with
  | refl l => exact TensorRel.refl _
  | symm _ ih => exact TensorRel.symm ih
  | trans _ _ ih1 ih2 => exact TensorRel.trans ih1 ih2
  | append_congr _ _ ih1 ih2 =>
    rw [rawTensorNeg_append, rawTensorNeg_append]
    exact TensorRel.append_congr ih1 ih2
  | append_comm u v =>
    rw [rawTensorNeg_append, rawTensorNeg_append]
    exact TensorRel.append_comm _ _
  | add_left a1 a2 d => exact TensorRel.add_left a1 a2 (E.K.neg d)
  | add_right a d1 d2 =>
    change TensorRel A E [(a, E.K.neg (E.K.add d1 d2))] [(a, E.K.neg d1), (a, E.K.neg d2)]
    rw [field_neg_add]
    exact TensorRel.add_right a (E.K.neg d1) (E.K.neg d2)
  | zero_left d => exact TensorRel.zero_left (E.K.neg d)
  | zero_right a =>
    change TensorRel A E [(a, E.K.neg E.K.zero)] []
    rw [field_neg_zero]
    exact TensorRel.zero_right a
  | smul_mid r a d =>
    change TensorRel A E [(A.smul r a, E.K.neg d)] [(a, E.K.neg (E.K.mul (E.embed r) d))]
    rw [← field_mul_neg]
    exact TensorRel.smul_mid r a (E.K.neg d)

private theorem rawTensorMul_append_left {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (u v l : List (A.Carrier × E.K.Carrier)) :
    rawTensorMul A E (u ++ v) l = rawTensorMul A E u l ++ rawTensorMul A E v l := by
  induction u with
  | nil => rfl
  | cons p rest ih =>
    change l.map (fun q => (A.mul p.1 q.1, E.K.mul p.2 q.2)) ++ rawTensorMul A E (rest ++ v) l =
           (l.map (fun q => (A.mul p.1 q.1, E.K.mul p.2 q.2)) ++ rawTensorMul A E rest l) ++ rawTensorMul A E v l
    rw [ih, List.append_assoc]

private theorem tensorRel_mul_single_right {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (a : A.Carrier) (c : E.K.Carrier) {l1 l2 : List (A.Carrier × E.K.Carrier)}
    (h : TensorRel A E l1 l2) :
    TensorRel A E (l1.map (fun q => (A.mul a q.1, E.K.mul c q.2)))
                  (l2.map (fun q => (A.mul a q.1, E.K.mul c q.2))) := by
  induction h with
  | refl _ => exact TensorRel.refl _
  | symm _ ih => exact TensorRel.symm ih
  | trans _ _ ih1 ih2 => exact TensorRel.trans ih1 ih2
  | append_congr _ _ ih1 ih2 =>
    rw [List.map_append, List.map_append]
    exact TensorRel.append_congr ih1 ih2
  | append_comm u v =>
    rw [List.map_append, List.map_append]
    exact TensorRel.append_comm _ _
  | add_left a1 a2 d =>
    change TensorRel A E [(A.mul a (A.add a1 a2), E.K.mul c d)]
                         [(A.mul a a1, E.K.mul c d), (A.mul a a2, E.K.mul c d)]
    rw [A.left_distrib]
    exact TensorRel.add_left _ _ _
  | add_right b d1 d2 =>
    change TensorRel A E [(A.mul a b, E.K.mul c (E.K.add d1 d2))]
                         [(A.mul a b, E.K.mul c d1), (A.mul a b, E.K.mul c d2)]
    rw [E.K.left_distrib]
    exact TensorRel.add_right _ _ _
  | zero_left d =>
    change TensorRel A E [(A.mul a A.zero, E.K.mul c d)] []
    rw [kalg_mul_zero]
    exact TensorRel.zero_left _
  | zero_right b =>
    change TensorRel A E [(A.mul a b, E.K.mul c E.K.zero)] []
    rw [field_mul_zero]
    exact TensorRel.zero_right _
  | smul_mid r b d =>
    change TensorRel A E [(A.mul a (A.smul r b), E.K.mul c d)]
                         [(A.mul a b, E.K.mul c (E.K.mul (E.embed r) d))]
    rw [A.mul_comm a (A.smul r b), A.smul_mul_left, A.mul_comm b a,
        ← E.K.mul_assoc, E.K.mul_comm c (E.embed r), E.K.mul_assoc]
    exact TensorRel.smul_mid r (A.mul a b) (E.K.mul c d)

private theorem tensorRel_mul_right_congr {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (u : List (A.Carrier × E.K.Carrier)) {l1 l2 : List (A.Carrier × E.K.Carrier)}
    (h : TensorRel A E l1 l2) :
    TensorRel A E (rawTensorMul A E u l1) (rawTensorMul A E u l2) := by
  induction u with
  | nil => exact TensorRel.refl []
  | cons p rest ih =>
    exact TensorRel.append_congr (tensorRel_mul_single_right A E p.1 p.2 h) ih

private theorem tensorRel_swap_mid {k : FieldStruct} {A : KAlg k} {E : FieldExt k}
    (x y z w : List (A.Carrier × E.K.Carrier)) :
    TensorRel A E (x ++ y ++ (z ++ w)) (x ++ z ++ (y ++ w)) := by
  rw [List.append_assoc, ← List.append_assoc y z w]
  have hc := TensorRel.append_congr (TensorRel.refl x)
    (TensorRel.append_congr (TensorRel.append_comm y z) (TensorRel.refl w))
  rw [List.append_assoc z y w, ← List.append_assoc x z (y ++ w)] at hc
  exact hc

private theorem tensorRel_mul_add_left {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (a1 a2 : A.Carrier) (c : E.K.Carrier) (l : List (A.Carrier × E.K.Carrier)) :
    TensorRel A E (l.map (fun q => (A.mul (A.add a1 a2) q.1, E.K.mul c q.2)))
                  (l.map (fun q => (A.mul a1 q.1, E.K.mul c q.2)) ++
                   l.map (fun q => (A.mul a2 q.1, E.K.mul c q.2))) := by
  induction l with
  | nil => exact TensorRel.refl []
  | cons q rest ih =>
    have h1 : TensorRel A E [(A.mul (A.add a1 a2) q.1, E.K.mul c q.2)]
                            [(A.mul a1 q.1, E.K.mul c q.2), (A.mul a2 q.1, E.K.mul c q.2)] := by
      rw [kalg_right_distrib]; exact TensorRel.add_left _ _ _
    have h2 := TensorRel.append_congr h1 ih
    exact TensorRel.trans h2 (tensorRel_swap_mid [(A.mul a1 q.1, E.K.mul c q.2)] [(A.mul a2 q.1, E.K.mul c q.2)] _ _)

private theorem tensorRel_mul_add_right {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (a : A.Carrier) (c1 c2 : E.K.Carrier) (l : List (A.Carrier × E.K.Carrier)) :
    TensorRel A E (l.map (fun q => (A.mul a q.1, E.K.mul (E.K.add c1 c2) q.2)))
                  (l.map (fun q => (A.mul a q.1, E.K.mul c1 q.2)) ++
                   l.map (fun q => (A.mul a q.1, E.K.mul c2 q.2))) := by
  induction l with
  | nil => exact TensorRel.refl []
  | cons q rest ih =>
    have h1 : TensorRel A E [(A.mul a q.1, E.K.mul (E.K.add c1 c2) q.2)]
                            [(A.mul a q.1, E.K.mul c1 q.2), (A.mul a q.1, E.K.mul c2 q.2)] := by
      rw [field_right_distrib]; exact TensorRel.add_right _ _ _
    have h2 := TensorRel.append_congr h1 ih
    exact TensorRel.trans h2 (tensorRel_swap_mid [(A.mul a q.1, E.K.mul c1 q.2)] [(A.mul a q.1, E.K.mul c2 q.2)] _ _)

private theorem tensorRel_mul_zero_left {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (c : E.K.Carrier) (l : List (A.Carrier × E.K.Carrier)) :
    TensorRel A E (l.map (fun q => (A.mul A.zero q.1, E.K.mul c q.2))) [] := by
  induction l with
  | nil => exact TensorRel.refl []
  | cons q rest ih =>
    have h1 : TensorRel A E [(A.mul A.zero q.1, E.K.mul c q.2)] [] := by
      rw [A.mul_comm, kalg_mul_zero]; exact TensorRel.zero_left _
    exact TensorRel.append_congr h1 ih

private theorem tensorRel_mul_zero_right {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (a : A.Carrier) (l : List (A.Carrier × E.K.Carrier)) :
    TensorRel A E (l.map (fun q => (A.mul a q.1, E.K.mul E.K.zero q.2))) [] := by
  induction l with
  | nil => exact TensorRel.refl []
  | cons q rest ih =>
    have h1 : TensorRel A E [(A.mul a q.1, E.K.mul E.K.zero q.2)] [] := by
      rw [field_zero_mul]; exact TensorRel.zero_right _
    exact TensorRel.append_congr h1 ih

private theorem tensorRel_mul_smul_mid {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (r : k.Carrier) (a : A.Carrier) (c : E.K.Carrier) (l : List (A.Carrier × E.K.Carrier)) :
    TensorRel A E (l.map (fun q => (A.mul (A.smul r a) q.1, E.K.mul c q.2)))
                  (l.map (fun q => (A.mul a q.1, E.K.mul (E.K.mul (E.embed r) c) q.2))) := by
  induction l with
  | nil => exact TensorRel.refl []
  | cons q rest ih =>
    have h1 : TensorRel A E [(A.mul (A.smul r a) q.1, E.K.mul c q.2)]
                            [(A.mul a q.1, E.K.mul (E.K.mul (E.embed r) c) q.2)] := by
      rw [A.smul_mul_left, E.K.mul_assoc]
      exact TensorRel.smul_mid r (A.mul a q.1) (E.K.mul c q.2)
    exact TensorRel.append_congr h1 ih

private theorem tensorRel_mul_left_congr {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    {l1 l2 : List (A.Carrier × E.K.Carrier)} (h : TensorRel A E l1 l2)
    (v : List (A.Carrier × E.K.Carrier)) :
    TensorRel A E (rawTensorMul A E l1 v) (rawTensorMul A E l2 v) := by
  induction h with
  | refl _ => exact TensorRel.refl _
  | symm _ ih => exact TensorRel.symm ih
  | trans _ _ ih1 ih2 => exact TensorRel.trans ih1 ih2
  | append_congr _ _ ih1 ih2 =>
    rw [rawTensorMul_append_left, rawTensorMul_append_left]
    exact TensorRel.append_congr ih1 ih2
  | append_comm u w =>
    rw [rawTensorMul_append_left, rawTensorMul_append_left]
    exact TensorRel.append_comm _ _
  | add_left a1 a2 c =>
    change TensorRel A E (v.map _ ++ []) (v.map _ ++ (v.map _ ++ []))
    rw [List.append_nil, List.append_nil]
    exact tensorRel_mul_add_left A E a1 a2 c v
  | add_right a c1 c2 =>
    change TensorRel A E (v.map _ ++ []) (v.map _ ++ (v.map _ ++ []))
    rw [List.append_nil, List.append_nil]
    exact tensorRel_mul_add_right A E a c1 c2 v
  | zero_left c =>
    change TensorRel A E (v.map _ ++ []) []
    rw [List.append_nil]
    exact tensorRel_mul_zero_left A E c v
  | zero_right a =>
    change TensorRel A E (v.map _ ++ []) []
    rw [List.append_nil]
    exact tensorRel_mul_zero_right A E a v
  | smul_mid r a c =>
    change TensorRel A E (v.map _ ++ []) (v.map _ ++ [])
    rw [List.append_nil, List.append_nil]
    exact tensorRel_mul_smul_mid A E r a c v

private theorem rawTensorMul_nil_right {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (l : List (A.Carrier × E.K.Carrier)) : rawTensorMul A E l [] = [] := by
  induction l with
  | nil => rfl
  | cons p rest ih => exact ih

private theorem tensorRel_mul_comm {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (u v : List (A.Carrier × E.K.Carrier)) :
    TensorRel A E (rawTensorMul A E u v) (rawTensorMul A E v u) := by
  induction u with
  | nil => rw [rawTensorMul_nil_right]; exact TensorRel.refl []
  | cons p rest ih =>
    have hcons : ∀ w, TensorRel A E
        (rawTensorMul A E w (p :: rest))
        (w.map (fun q => (A.mul q.1 p.1, E.K.mul q.2 p.2)) ++ rawTensorMul A E w rest) := by
      intro w
      induction w with
      | nil => exact TensorRel.refl []
      | cons q w' ihw =>
        change TensorRel A E
          ([(A.mul q.1 p.1, E.K.mul q.2 p.2)] ++ rest.map (fun r => (A.mul q.1 r.1, E.K.mul q.2 r.2)) ++
           rawTensorMul A E w' (p :: rest))
          ([(A.mul q.1 p.1, E.K.mul q.2 p.2)] ++ w'.map (fun r => (A.mul r.1 p.1, E.K.mul r.2 p.2)) ++
           (rest.map (fun r => (A.mul q.1 r.1, E.K.mul q.2 r.2)) ++ rawTensorMul A E w' rest))
        have h1 := TensorRel.append_congr
          (TensorRel.refl ([(A.mul q.1 p.1, E.K.mul q.2 p.2)] ++ rest.map (fun r => (A.mul q.1 r.1, E.K.mul q.2 r.2)))) ihw
        exact TensorRel.trans h1 (tensorRel_swap_mid [(A.mul q.1 p.1, E.K.mul q.2 p.2)] _ _ _)
    have hmap : v.map (fun q => (A.mul p.1 q.1, E.K.mul p.2 q.2)) =
                v.map (fun q => (A.mul q.1 p.1, E.K.mul q.2 p.2)) := by
      clear ih hcons
      induction v with
      | nil => rfl
      | cons q v' ihv =>
        change (A.mul p.1 q.1, E.K.mul p.2 q.2) :: _ = (A.mul q.1 p.1, E.K.mul q.2 p.2) :: _
        rw [A.mul_comm p.1 q.1, E.K.mul_comm p.2 q.2, ihv]
    change TensorRel A E (v.map (fun q => (A.mul p.1 q.1, E.K.mul p.2 q.2)) ++ rawTensorMul A E rest v) _
    rw [hmap]
    exact TensorRel.trans (TensorRel.append_congr (TensorRel.refl _) ih) (TensorRel.symm (hcons v))

private theorem tensorRel_mul_append_right {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (u v w : List (A.Carrier × E.K.Carrier)) :
    TensorRel A E (rawTensorMul A E u (v ++ w)) (rawTensorMul A E u v ++ rawTensorMul A E u w) := by
  exact TensorRel.trans (tensorRel_mul_comm A E u (v ++ w))
    (by rw [rawTensorMul_append_left]
        exact TensorRel.append_congr (tensorRel_mul_comm A E v u) (tensorRel_mul_comm A E w u))

private theorem rawTensorMul_assoc {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (u v w : List (A.Carrier × E.K.Carrier)) :
    TensorRel A E (rawTensorMul A E (rawTensorMul A E u v) w)
                  (rawTensorMul A E u (rawTensorMul A E v w)) := by
  induction u with
  | nil => exact TensorRel.refl []
  | cons p rest ih =>
    change TensorRel A E (rawTensorMul A E (v.map (fun q => (A.mul p.1 q.1, E.K.mul p.2 q.2)) ++ rawTensorMul A E rest v) w)
                         ((rawTensorMul A E v w).map (fun q => (A.mul p.1 q.1, E.K.mul p.2 q.2)) ++ rawTensorMul A E rest (rawTensorMul A E v w))
    rw [rawTensorMul_append_left]
    apply TensorRel.append_congr _ ih
    clear ih
    induction v with
    | nil => exact TensorRel.refl []
    | cons q v' ihv =>
      change TensorRel A E
        (w.map (fun r => (A.mul (A.mul p.1 q.1) r.1, E.K.mul (E.K.mul p.2 q.2) r.2)) ++
         rawTensorMul A E (v'.map (fun q0 => (A.mul p.1 q0.1, E.K.mul p.2 q0.2))) w)
        ((w.map (fun r => (A.mul q.1 r.1, E.K.mul q.2 r.2)) ++ rawTensorMul A E v' w).map
           (fun s => (A.mul p.1 s.1, E.K.mul p.2 s.2)))
      rw [List.map_append]
      apply TensorRel.append_congr _ ihv
      have hm : w.map (fun r => (A.mul (A.mul p.1 q.1) r.1, E.K.mul (E.K.mul p.2 q.2) r.2)) =
                (w.map (fun r => (A.mul q.1 r.1, E.K.mul q.2 r.2))).map
                  (fun s => (A.mul p.1 s.1, E.K.mul p.2 s.2)) := by
        clear ihv
        induction w with
        | nil => rfl
        | cons r w' ihw =>
          change (A.mul (A.mul p.1 q.1) r.1, E.K.mul (E.K.mul p.2 q.2) r.2) :: _ =
                 (A.mul p.1 (A.mul q.1 r.1), E.K.mul p.2 (E.K.mul q.2 r.2)) :: _
          rw [A.mul_assoc, E.K.mul_assoc, ihw]
      rw [hm]; exact TensorRel.refl _

private abbrev mkBaseChangeAlg {k : FieldStruct} (A : KAlg k) (E : FieldExt k) :
    BaseChangeAlg A E where
  alg := {
    Carrier := BaseChangeCarrier A E
    zero := Quot.mk (TensorRel A E) []
    one := pureTensor A.one E.K.one
    add := Quot.lift
      (fun l1 => Quot.lift (fun l2 => Quot.mk (TensorRel A E) (l1 ++ l2))
        (fun _ _ h => Quot.sound (TensorRel.append_congr (TensorRel.refl l1) h)))
      (fun _ _ h => funext fun y => by
        induction y using Quot.ind with | _ l2 =>
        exact Quot.sound (TensorRel.append_congr h (TensorRel.refl l2)))
    neg := Quot.lift (fun l => Quot.mk (TensorRel A E) (rawTensorNeg A E l))
      (fun _ _ h => Quot.sound (tensorRel_neg_congr A E h))
    mul := Quot.lift
      (fun l1 => Quot.lift (fun l2 => Quot.mk (TensorRel A E) (rawTensorMul A E l1 l2))
        (fun _ _ h => Quot.sound (tensorRel_mul_right_congr A E l1 h)))
      (fun _ _ h => funext fun y => by
        induction y using Quot.ind with | _ l2 =>
        exact Quot.sound (tensorRel_mul_left_congr A E h l2))
    smul := fun c => Quot.lift (fun l => Quot.mk (TensorRel A E) (rawTensorSmul A E c l))
      (fun _ _ h => Quot.sound (tensorRel_smul_congr A E c h))
    add_assoc := fun x y z => by
      induction x using Quot.ind with | _ u =>
      induction y using Quot.ind with | _ v =>
      induction z using Quot.ind with | _ w =>
      exact congrArg (Quot.mk _) (List.append_assoc u v w)
    add_comm := fun x y => by
      induction x using Quot.ind with | _ u =>
      induction y using Quot.ind with | _ v =>
      exact Quot.sound (TensorRel.append_comm u v)
    zero_add := fun x => by
      induction x using Quot.ind with | _ u => rfl
    add_left_neg := fun x => by
      induction x using Quot.ind with | _ u =>
      apply Quot.sound
      induction u with
      | nil => exact TensorRel.refl []
      | cons p rest ih =>
        have h1 : TensorRel A E ([(p.1, E.K.neg p.2)] ++ [(p.1, p.2)]) [] :=
          TensorRel.trans (TensorRel.symm (TensorRel.add_right p.1 (E.K.neg p.2) p.2))
            (by rw [E.K.add_left_neg]; exact TensorRel.zero_right p.1)
        have hstep : TensorRel A E
            ([(p.1, E.K.neg p.2)] ++ rawTensorNeg A E rest ++ ([(p.1, p.2)] ++ rest))
            ([(p.1, E.K.neg p.2)] ++ [(p.1, p.2)] ++ (rawTensorNeg A E rest ++ rest)) :=
          tensorRel_swap_mid [(p.1, E.K.neg p.2)] (rawTensorNeg A E rest) [(p.1, p.2)] rest
        exact TensorRel.trans hstep (TensorRel.append_congr h1 ih)
    mul_assoc := fun x y z => by
      induction x using Quot.ind with | _ u =>
      induction y using Quot.ind with | _ v =>
      induction z using Quot.ind with | _ w =>
      exact Quot.sound (rawTensorMul_assoc A E u v w)
    mul_comm := fun x y => by
      induction x using Quot.ind with | _ u =>
      induction y using Quot.ind with | _ v =>
      exact Quot.sound (tensorRel_mul_comm A E u v)
    one_mul := fun x => by
      induction x using Quot.ind with | _ u =>
      change Quot.mk (TensorRel A E) (u.map (fun p => (A.mul A.one p.1, E.K.mul E.K.one p.2)) ++ []) = Quot.mk _ u
      rw [List.append_nil]
      have hm : u.map (fun p => (A.mul A.one p.1, E.K.mul E.K.one p.2)) = u := by
        induction u with
        | nil => rfl
        | cons p rest ih =>
          change (A.mul A.one p.1, E.K.mul E.K.one p.2) :: _ = p :: rest
          rw [A.one_mul, E.K.one_mul, ih]
      rw [hm]
    left_distrib := fun x y z => by
      induction x using Quot.ind with | _ u =>
      induction y using Quot.ind with | _ v =>
      induction z using Quot.ind with | _ w =>
      exact Quot.sound (tensorRel_mul_append_right A E u v w)
    smul_one := fun x => by
      induction x using Quot.ind with | _ u =>
      have hm : rawTensorSmul A E E.K.one u = u := by
        induction u with
        | nil => rfl
        | cons p rest ih =>
          change (p.1, E.K.mul E.K.one p.2) :: rawTensorSmul A E E.K.one rest = p :: rest
          rw [E.K.one_mul, ih]
      exact congrArg (Quot.mk _) hm
    smul_mul_assoc := fun r s x => by
      induction x using Quot.ind with | _ u =>
      have hm : rawTensorSmul A E (E.K.mul r s) u = rawTensorSmul A E r (rawTensorSmul A E s u) := by
        induction u with
        | nil => rfl
        | cons p rest ih =>
          change (p.1, E.K.mul (E.K.mul r s) p.2) :: rawTensorSmul A E (E.K.mul r s) rest =
                 (p.1, E.K.mul r (E.K.mul s p.2)) :: rawTensorSmul A E r (rawTensorSmul A E s rest)
          rw [E.K.mul_assoc, ih]
      exact congrArg (Quot.mk _) hm
    smul_add := fun r x y => by
      induction x using Quot.ind with | _ u =>
      induction y using Quot.ind with | _ v =>
      exact congrArg (Quot.mk _) (rawTensorSmul_append A E r u v)
    add_smul := fun r s x => by
      induction x using Quot.ind with | _ u =>
      apply Quot.sound
      induction u with
      | nil => exact TensorRel.refl []
      | cons p rest ih =>
        have h1 : TensorRel A E [(p.1, E.K.mul (E.K.add r s) p.2)]
                                [(p.1, E.K.mul r p.2), (p.1, E.K.mul s p.2)] := by
          rw [field_right_distrib]; exact TensorRel.add_right _ _ _
        have h2 := TensorRel.append_congr h1 ih
        exact TensorRel.trans h2 (tensorRel_swap_mid [(p.1, E.K.mul r p.2)] [(p.1, E.K.mul s p.2)] _ _)
    smul_mul_left := fun r x y => by
      induction x using Quot.ind with | _ u =>
      induction y using Quot.ind with | _ v =>
      apply congrArg (Quot.mk _)
      induction u with
      | nil => rfl
      | cons p rest ih =>
        change v.map (fun q => (A.mul p.1 q.1, E.K.mul (E.K.mul r p.2) q.2)) ++
                 rawTensorMul A E (rawTensorSmul A E r rest) v =
               rawTensorSmul A E r (v.map (fun q => (A.mul p.1 q.1, E.K.mul p.2 q.2)) ++
                 rawTensorMul A E rest v)
        rw [rawTensorSmul_append, ih]
        apply congrArg (fun t => t ++ _)
        clear ih
        induction v with
        | nil => rfl
        | cons q v' ihv =>
          change (A.mul p.1 q.1, E.K.mul (E.K.mul r p.2) q.2) :: v'.map (fun q => (A.mul p.1 q.1, E.K.mul (E.K.mul r p.2) q.2)) =
                 (A.mul p.1 q.1, E.K.mul r (E.K.mul p.2 q.2)) :: rawTensorSmul A E r (v'.map (fun q => (A.mul p.1 q.1, E.K.mul p.2 q.2)))
          rw [E.K.mul_assoc, ihv]
  }
  carrier_eq := rfl
  zero_eq := rfl
  one_eq := rfl
  add_eq _ _ := rfl
  neg_eq _ := rfl
  mul_eq _ _ := rfl
  smul_eq _ _ := rfl

private theorem evalAtTensor_add {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (ι : KAlgHom A E.toKAlg) (l1 l2 : List (A.Carrier × E.K.Carrier)) :
    evalAtTensor A E ι (Quot.mk (TensorRel A E) (l1 ++ l2)) =
    E.K.add (evalAtTensor A E ι (Quot.mk (TensorRel A E) l1))
            (evalAtTensor A E ι (Quot.mk (TensorRel A E) l2)) := by
  induction l1 with
  | nil => exact (E.K.zero_add _).symm
  | cons p rest ih =>
    change E.K.add (E.K.mul p.2 (ι.toFun p.1)) (evalAtTensor A E ι (Quot.mk _ (rest ++ l2))) =
           E.K.add (E.K.add (E.K.mul p.2 (ι.toFun p.1)) (evalAtTensor A E ι (Quot.mk _ rest)))
                   (evalAtTensor A E ι (Quot.mk _ l2))
    rw [ih, E.K.add_assoc]

private theorem evalAtTensor_smul {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (ι : KAlgHom A E.toKAlg) (c : E.K.Carrier) (l : List (A.Carrier × E.K.Carrier)) :
    evalAtTensor A E ι (Quot.mk (TensorRel A E) (rawTensorSmul A E c l)) =
    E.K.mul c (evalAtTensor A E ι (Quot.mk (TensorRel A E) l)) := by
  induction l with
  | nil => exact (field_mul_zero E.K c).symm
  | cons p rest ih =>
    change E.K.add (E.K.mul (E.K.mul c p.2) (ι.toFun p.1)) (evalAtTensor A E ι (Quot.mk _ (rawTensorSmul A E c rest))) =
           E.K.mul c (E.K.add (E.K.mul p.2 (ι.toFun p.1)) (evalAtTensor A E ι (Quot.mk _ rest)))
    rw [ih, E.K.left_distrib, E.K.mul_assoc]

private theorem evalAtTensor_mul {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (ι : KAlgHom A E.toKAlg) (l1 l2 : List (A.Carrier × E.K.Carrier)) :
    evalAtTensor A E ι (Quot.mk (TensorRel A E) (rawTensorMul A E l1 l2)) =
    E.K.mul (evalAtTensor A E ι (Quot.mk (TensorRel A E) l1))
            (evalAtTensor A E ι (Quot.mk (TensorRel A E) l2)) := by
  induction l1 with
  | nil => exact (field_zero_mul E.K _).symm
  | cons p rest ih =>
    change evalAtTensor A E ι (Quot.mk _ (l2.map (fun q => (A.mul p.1 q.1, E.K.mul p.2 q.2)) ++ rawTensorMul A E rest l2)) =
           E.K.mul (E.K.add (E.K.mul p.2 (ι.toFun p.1)) (evalAtTensor A E ι (Quot.mk _ rest)))
                   (evalAtTensor A E ι (Quot.mk _ l2))
    rw [evalAtTensor_add, ih, field_right_distrib]
    apply congrArg (fun t => E.K.add t _)
    clear ih
    induction l2 with
    | nil => exact (field_mul_zero E.K _).symm
    | cons q r2 ih2 =>
      change E.K.add (E.K.mul (E.K.mul p.2 q.2) (ι.toFun (A.mul p.1 q.1)))
                     (evalAtTensor A E ι (Quot.mk (TensorRel A E) (r2.map (fun q => (A.mul p.1 q.1, E.K.mul p.2 q.2))))) =
             E.K.mul (E.K.mul p.2 (ι.toFun p.1))
                     (E.K.add (E.K.mul q.2 (ι.toFun q.1)) (evalAtTensor A E ι (Quot.mk (TensorRel A E) r2)))
      rw [ih2, E.K.left_distrib, ι.map_mul]
      apply congrArg (fun t => E.K.add t _)
      rw [E.K.mul_assoc p.2 q.2, ← E.K.mul_assoc q.2 (ι.toFun p.1) (ι.toFun q.1),
          E.K.mul_comm q.2 (ι.toFun p.1), E.K.mul_assoc (ι.toFun p.1) q.2 (ι.toFun q.1),
          ← E.K.mul_assoc p.2 (ι.toFun p.1)]

private theorem evalAtTensor_pure {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (ι : KAlgHom A E.toKAlg) (a : A.Carrier) (c : E.K.Carrier) :
    evalAtTensor A E ι (pureTensor a c) = E.K.mul c (ι.toFun a) :=
  field_add_zero E.K (E.K.mul c (ι.toFun a))

private def bcOfCarrier {k : FieldStruct} {A : KAlg k} {E : FieldExt k}
    (bc : BaseChangeAlg A E) (z : BaseChangeCarrier A E) : bc.alg.Carrier :=
  bc.carrier_eq ▸ z

private def carrierOfBc {k : FieldStruct} {A : KAlg k} {E : FieldExt k}
    (bc : BaseChangeAlg A E) (x : bc.alg.Carrier) : BaseChangeCarrier A E :=
  bc.carrier_eq.symm ▸ x

private theorem eq_rec_symm_eq_rec {α β : Type} (h : α = β) (x : β) :
    h.symm ▸ (h ▸ x) = x := by subst h; rfl

private theorem eq_rec_eq_rec_symm {α β : Type} (h : α = β) (x : α) :
    h ▸ (h.symm ▸ x) = x := by subst h; rfl

private theorem carrierOfBc_bcOfCarrier {k : FieldStruct} {A : KAlg k} {E : FieldExt k}
    (bc : BaseChangeAlg A E) (z : BaseChangeCarrier A E) :
    carrierOfBc bc (bcOfCarrier bc z) = z :=
  eq_rec_symm_eq_rec bc.carrier_eq z

private theorem bcOfCarrier_carrierOfBc {k : FieldStruct} {A : KAlg k} {E : FieldExt k}
    (bc : BaseChangeAlg A E) (x : bc.alg.Carrier) :
    bcOfCarrier bc (carrierOfBc bc x) = x :=
  eq_rec_eq_rec_symm bc.carrier_eq x

private def evalAtBcHom {k : FieldStruct} {A : KAlg k} {E : FieldExt k}
    (bc : BaseChangeAlg A E) (ι : KAlgHom A E.toKAlg) :
    KAlgHom bc.alg (ProdKAlg E.K 1) where
  toFun x _ := evalAtTensor A E ι (carrierOfBc bc x)
  map_zero := funext fun _ => by
    rw [bc.zero_eq]
    have h := carrierOfBc_bcOfCarrier bc (Quot.mk (TensorRel A E) [])
    exact (congrArg (evalAtTensor A E ι) h)
  map_one := funext fun _ => by
    rw [bc.one_eq]
    have h := carrierOfBc_bcOfCarrier bc (pureTensor A.one E.K.one)
    dsimp only [bcOfCarrier] at h
    rw [h, evalAtTensor_pure, ι.map_one, E.K.one_mul]; rfl
  map_add x y := funext fun _ => by
    rw [← bcOfCarrier_carrierOfBc bc x, ← bcOfCarrier_carrierOfBc bc y]
    generalize carrierOfBc bc x = zx
    generalize carrierOfBc bc y = zy
    induction zx using Quot.ind with | _ lx =>
    induction zy using Quot.ind with | _ ly =>
    change evalAtTensor A E ι (carrierOfBc bc (bc.alg.add (bc.carrier_eq ▸ Quot.mk _ lx) (bc.carrier_eq ▸ Quot.mk _ ly))) =
           E.K.add (evalAtTensor A E ι (carrierOfBc bc (bcOfCarrier bc (Quot.mk _ lx : BaseChangeCarrier A E))))
                   (evalAtTensor A E ι (carrierOfBc bc (bcOfCarrier bc (Quot.mk _ ly : BaseChangeCarrier A E))))
    rw [bc.add_eq]
    have h1 := carrierOfBc_bcOfCarrier bc (Quot.mk (TensorRel A E) (lx ++ ly))
    have h2 := carrierOfBc_bcOfCarrier bc (Quot.mk (TensorRel A E) lx)
    have h3 := carrierOfBc_bcOfCarrier bc (Quot.mk (TensorRel A E) ly)
    dsimp only [bcOfCarrier] at h1
    rw [h1, h2, h3]
    exact evalAtTensor_add A E ι lx ly
  map_mul x y := funext fun _ => by
    rw [← bcOfCarrier_carrierOfBc bc x, ← bcOfCarrier_carrierOfBc bc y]
    generalize carrierOfBc bc x = zx
    generalize carrierOfBc bc y = zy
    induction zx using Quot.ind with | _ lx =>
    induction zy using Quot.ind with | _ ly =>
    change evalAtTensor A E ι (carrierOfBc bc (bc.alg.mul (bc.carrier_eq ▸ Quot.mk _ lx) (bc.carrier_eq ▸ Quot.mk _ ly))) =
           E.K.mul (evalAtTensor A E ι (carrierOfBc bc (bcOfCarrier bc (Quot.mk _ lx : BaseChangeCarrier A E))))
                   (evalAtTensor A E ι (carrierOfBc bc (bcOfCarrier bc (Quot.mk _ ly : BaseChangeCarrier A E))))
    rw [bc.mul_eq]
    have h1 := carrierOfBc_bcOfCarrier bc (Quot.mk (TensorRel A E) (rawTensorMul A E lx ly))
    have h2 := carrierOfBc_bcOfCarrier bc (Quot.mk (TensorRel A E) lx)
    have h3 := carrierOfBc_bcOfCarrier bc (Quot.mk (TensorRel A E) ly)
    dsimp only [bcOfCarrier] at h1
    rw [h1, h2, h3]
    exact evalAtTensor_mul A E ι lx ly
  map_smul c x := funext fun _ => by
    rw [← bcOfCarrier_carrierOfBc bc x]
    generalize carrierOfBc bc x = zx
    induction zx using Quot.ind with | _ lx =>
    change evalAtTensor A E ι (carrierOfBc bc (bc.alg.smul c (bc.carrier_eq ▸ Quot.mk _ lx))) =
           E.K.mul c (evalAtTensor A E ι (carrierOfBc bc (bcOfCarrier bc (Quot.mk _ lx : BaseChangeCarrier A E))))
    rw [bc.smul_eq]
    have h1 := carrierOfBc_bcOfCarrier bc (Quot.mk (TensorRel A E) (rawTensorSmul A E c lx))
    have h2 := carrierOfBc_bcOfCarrier bc (Quot.mk (TensorRel A E) lx)
    dsimp only [bcOfCarrier] at h1
    rw [h1, h2]
    exact evalAtTensor_smul A E ι c lx

/-! ## Section 4: Classification of `K`-Algebra Homomorphisms `K^n → K` -/

private def stdBasisVec (K : FieldStruct) (n : Nat) (j : Fin n) : (ProdKAlg K n).Carrier :=
  fun i => if i = j then K.one else K.zero

private theorem prodKAlg_sum_basis (K : FieldStruct) {n : Nat}
    (φ : KAlgHom (ProdKAlg K n) (ProdKAlg K 1)) (v : Fin n → K.Carrier) :
    φ.toFun v ⟨0, Nat.zero_lt_one⟩ =
    fieldFinSum K (fun j : Fin n => K.mul (v j) (φ.toFun (stdBasisVec K n j) ⟨0, Nat.zero_lt_one⟩)) := by
  have hpref : ∀ (m : Nat) (hm : m ≤ n),
      φ.toFun (fun i : Fin n => if i.val < m then v i else K.zero) ⟨0, Nat.zero_lt_one⟩ =
      fieldFinSum K (fun j : Fin m =>
        K.mul (v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)
              (φ.toFun (stdBasisVec K n ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) ⟨0, Nat.zero_lt_one⟩)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hz : (fun i : Fin n => if i.val < 0 then v i else K.zero) = (ProdKAlg K n).zero :=
        funext fun _ => rfl
      rw [hz, φ.map_zero]; rfl
    | succ m ih =>
      intro hm
      let jm : Fin n := ⟨m, hm⟩
      let u : (ProdKAlg K n).Carrier := fun i : Fin n => if i.val < m then v i else K.zero
      have hsp : (fun i : Fin n => if i.val < m + 1 then v i else K.zero) =
          (ProdKAlg K n).add u ((ProdKAlg K n).smul (v jm) (stdBasisVec K n jm)) := by
        funext i
        change (if i.val < m + 1 then v i else K.zero) =
               K.add (if i.val < m then v i else K.zero)
                     (K.mul (v jm) (if i = jm then K.one else K.zero))
        by_cases h1 : i.val < m
        · have h2 : i.val < m + 1 := Nat.lt_succ_of_lt h1
          have h3 : i ≠ jm := fun heq => by have := congrArg Fin.val heq; dsimp only [jm] at this; omega
          rw [if_pos h2, if_pos h1, if_neg h3, field_mul_zero, field_add_zero]
        · by_cases h2 : i.val = m
          · have h3 : i.val < m + 1 := by omega
            have h4 : i = jm := Fin.ext h2
            rw [if_pos h3, if_neg h1, if_pos h4, field_mul_one, K.zero_add, h4]
          · have h3 : ¬ (i.val < m + 1) := by omega
            have h4 : i ≠ jm := fun heq => h2 (congrArg Fin.val heq)
            rw [if_neg h3, if_neg h1, if_neg h4, field_mul_zero, K.zero_add]
      rw [hsp, φ.map_add, φ.map_smul]
      change K.add (φ.toFun _ ⟨0, Nat.zero_lt_one⟩)
                   (K.mul (v jm) (φ.toFun (stdBasisVec K n jm) ⟨0, Nat.zero_lt_one⟩)) =
             K.add (fieldFinSum K _)
                   (K.mul (v jm) (φ.toFun (stdBasisVec K n jm) ⟨0, Nat.zero_lt_one⟩))
      rw [ih (Nat.le_of_succ_le hm)]
  have hfull : (fun i : Fin n => if i.val < n then v i else K.zero) = v :=
    funext fun i => if_pos i.isLt
  have h := hpref n (Nat.le_refl n)
  rw [hfull] at h
  exact h


private def findNonZeroFin (K : FieldStruct) :
    {n : Nat} → (g : Fin n → K.Carrier) → (fieldFinSum K g ≠ K.zero) → Fin n
  | 0, _, hne => False.elim (hne rfl)
  | m + 1, g, hne =>
    let _ := K.decEq
    if hlast : g ⟨m, Nat.lt_succ_self m⟩ = K.zero then
      let j := findNonZeroFin K (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (by
        intro hz; apply hne
        change K.add (fieldFinSum K _) (g ⟨m, Nat.lt_succ_self m⟩) = K.zero
        rw [hz, hlast, K.zero_add])
      ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    else
      ⟨m, Nat.lt_succ_self m⟩

private theorem findNonZeroFin_spec (K : FieldStruct) :
    ∀ {n : Nat} (g : Fin n → K.Carrier) (hne : fieldFinSum K g ≠ K.zero),
      g (findNonZeroFin K g hne) ≠ K.zero
  | 0, _, hne => False.elim (hne rfl)
  | m + 1, g, hne => by
    let _ := K.decEq
    unfold findNonZeroFin
    split
    · dsimp only; exact findNonZeroFin_spec K (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) _
    · next hlast => exact hlast

private theorem prodKAlg_sum_basis_one (K : FieldStruct) {n : Nat}
    (φ : KAlgHom (ProdKAlg K n) (ProdKAlg K 1)) :
    fieldFinSum K (fun j : Fin n => φ.toFun (stdBasisVec K n j) ⟨0, Nat.zero_lt_one⟩) = K.one := by
  have h := prodKAlg_sum_basis K φ (ProdKAlg K n).one
  rw [φ.map_one] at h
  have hcongr : fieldFinSum K (fun j : Fin n =>
      K.mul ((ProdKAlg K n).one j) (φ.toFun (stdBasisVec K n j) ⟨0, Nat.zero_lt_one⟩)) =
      fieldFinSum K (fun j : Fin n => φ.toFun (stdBasisVec K n j) ⟨0, Nat.zero_lt_one⟩) :=
    fieldFinSum_congr K fun j => K.one_mul _
  rw [hcongr] at h
  exact h.symm

private def prodKAlg_projIndex (K : FieldStruct) {n : Nat}
    (φ : KAlgHom (ProdKAlg K n) (ProdKAlg K 1)) : Fin n :=
  findNonZeroFin K
    (fun j : Fin n => φ.toFun (stdBasisVec K n j) ⟨0, Nat.zero_lt_one⟩)
    (by rw [prodKAlg_sum_basis_one]; exact K.zero_ne_one.symm)

private theorem prodKAlg_hom_eq_proj (K : FieldStruct) {n : Nat}
    (φ : KAlgHom (ProdKAlg K n) (ProdKAlg K 1)) :
    (∀ v : Fin n → K.Carrier, φ.toFun v ⟨0, Nat.zero_lt_one⟩ = v (prodKAlg_projIndex K φ)) ∧
    ∀ j' : Fin n, (∀ v : Fin n → K.Carrier, φ.toFun v ⟨0, Nat.zero_lt_one⟩ = v j') →
      j' = prodKAlg_projIndex K φ := by
  let _ := K.decEq
  let j0 := prodKAlg_projIndex K φ
  have hidem : ∀ j : Fin n,
      φ.toFun (stdBasisVec K n j) ⟨0, Nat.zero_lt_one⟩ = K.zero ∨
      φ.toFun (stdBasisVec K n j) ⟨0, Nat.zero_lt_one⟩ = K.one := by
    intro j
    have hmul : (ProdKAlg K n).mul (stdBasisVec K n j) (stdBasisVec K n j) = stdBasisVec K n j := by
      funext i; change K.mul (if i = j then K.one else K.zero) (if i = j then K.one else K.zero) = _
      by_cases hij : i = j
      · unfold stdBasisVec; rw [if_pos hij, K.one_mul]
      · unfold stdBasisVec; rw [if_neg hij, field_mul_zero]
    have h1 := congrArg (fun f => f ⟨0, Nat.zero_lt_one⟩) (φ.map_mul (stdBasisVec K n j) (stdBasisVec K n j))
    rw [hmul] at h1
    let a := φ.toFun (stdBasisVec K n j) ⟨0, Nat.zero_lt_one⟩
    have h2 : K.mul a (K.add a (K.neg K.one)) = K.zero := by
      rw [K.left_distrib, field_mul_neg, field_mul_one]
      change a = K.mul a a at h1
      rw [← h1, field_add_right_neg]
    rcases field_mul_eq_zero K h2 with ha | ha1
    · exact Or.inl ha
    · exact Or.inr (field_sub_eq_zero K ha1)
  have hj0ne : φ.toFun (stdBasisVec K n j0) ⟨0, Nat.zero_lt_one⟩ ≠ K.zero :=
    findNonZeroFin_spec K (fun j : Fin n => φ.toFun (stdBasisVec K n j) ⟨0, Nat.zero_lt_one⟩) _
  have hj0 : φ.toFun (stdBasisVec K n j0) ⟨0, Nat.zero_lt_one⟩ = K.one := by
    rcases hidem j0 with h0 | h1
    · exact False.elim (hj0ne h0)
    · exact h1
  have hother : ∀ j : Fin n, j ≠ j0 → φ.toFun (stdBasisVec K n j) ⟨0, Nat.zero_lt_one⟩ = K.zero := by
    intro j hne
    have hmul : (ProdKAlg K n).mul (stdBasisVec K n j) (stdBasisVec K n j0) = (ProdKAlg K n).zero := by
      funext i; change K.mul (if i = j then K.one else K.zero) (if i = j0 then K.one else K.zero) = K.zero
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_neg hne, field_mul_zero]
      · rw [if_neg hij, field_zero_mul]
    have h1 := congrArg (fun f => f ⟨0, Nat.zero_lt_one⟩) (φ.map_mul (stdBasisVec K n j) (stdBasisVec K n j0))
    rw [hmul, φ.map_zero] at h1
    change K.zero = K.mul (φ.toFun (stdBasisVec K n j) ⟨0, Nat.zero_lt_one⟩)
                          (φ.toFun (stdBasisVec K n j0) ⟨0, Nat.zero_lt_one⟩) at h1
    rw [hj0, field_mul_one] at h1
    exact h1.symm
  refine ⟨fun v => ?_, fun j' hj' => ?_⟩
  · rw [prodKAlg_sum_basis K φ v]
    have hc : fieldFinSum K (fun j : Fin n => K.mul (v j) (φ.toFun (stdBasisVec K n j) ⟨0, Nat.zero_lt_one⟩)) =
        fieldFinSum K (fun j : Fin n => if j = j0 then v j0 else K.zero) := by
      apply fieldFinSum_congr; intro j
      by_cases h : j = j0
      · subst h; rw [if_pos rfl, hj0, field_mul_one]
      · rw [if_neg h, hother j h, field_mul_zero]
    rw [hc, fieldFinSum_ite_eq]
  · by_cases h : j' = j0
    · exact h
    · exfalso
      have h1 := hj' (stdBasisVec K n j0)
      rw [hj0] at h1
      change K.one = if j' = j0 then K.one else K.zero at h1
      rw [if_neg h] at h1
      exact K.zero_ne_one h1.symm

/-! ## Section 5: Trace Decomposition and Constructive Trace Retraction -/

private theorem fieldExt_embed_neg {k : FieldStruct} (E : FieldExt k) (r : k.Carrier) :
    E.embed (k.neg r) = E.K.neg (E.embed r) := by
  apply field_add_cancel_left E.K (a := E.embed r)
  rw [← E.embed_add, field_add_right_neg, E.embed_zero, field_add_right_neg]

private theorem fieldExt_embed_inj {k : FieldStruct} (E : FieldExt k) {r1 r2 : k.Carrier}
    (h : E.embed r1 = E.embed r2) : r1 = r2 := by
  let _ := k.decEq
  by_cases heq : r1 = r2
  · exact heq
  · exfalso
    have hdiff_ne : k.add r1 (k.neg r2) ≠ k.zero := fun hz => heq (field_sub_eq_zero k hz)
    have hdiff_embed : E.embed (k.add r1 (k.neg r2)) = E.K.zero := by
      rw [E.embed_add, fieldExt_embed_neg, h, field_add_right_neg]
    have h1 : E.embed k.one = E.K.zero := by
      rw [← k.mul_inv_cancel (k.add r1 (k.neg r2)) hdiff_ne, E.embed_mul, hdiff_embed, field_zero_mul]
    rw [E.embed_one] at h1
    exact E.K.zero_ne_one h1.symm

private theorem finGroup_inv_one (G : FinGroup) : G.inv G.one = G.one := by
  have h := G.mul_left_inv G.one
  rw [G.mul_one] at h
  exact h

private theorem galois_delta_list {k : FieldStruct} (E : GaloisExt k) :
    ∃ l : List (E.K.Carrier × E.K.Carrier),
      ∀ σ : Fin E.G.order,
        rawEvalAt E.toKAlg E.toFieldExt (E.actHom σ) l =
        if σ = E.G.one then E.K.one else E.K.zero := by
  rcases E.galois_split (fun σ => if σ = E.G.one then E.K.one else E.K.zero) with ⟨z, hz⟩
  induction z using Quot.ind with | _ l =>
  exact ⟨l, hz⟩

private def galoisTrace {k : FieldStruct} (E : GaloisExt k) (x : E.K.Carrier) : E.K.Carrier :=
  fieldFinSum E.K (fun σ : Fin E.G.order => E.act σ x)

private theorem galoisTrace_zero {k : FieldStruct} (E : GaloisExt k) :
    galoisTrace E E.K.zero = E.K.zero := by
  unfold galoisTrace
  rw [fieldFinSum_congr E.K (g := fun _ => E.K.zero) (fun σ => E.act_zero σ), fieldFinSum_zero]

private theorem galoisTrace_add {k : FieldStruct} (E : GaloisExt k) (x y : E.K.Carrier) :
    galoisTrace E (E.K.add x y) = E.K.add (galoisTrace E x) (galoisTrace E y) := by
  unfold galoisTrace
  rw [← fieldFinSum_add]
  exact fieldFinSum_congr E.K (fun σ => E.act_add σ x y)

private theorem galoisTrace_mul_embed {k : FieldStruct} (E : GaloisExt k)
    (r : k.Carrier) (x : E.K.Carrier) :
    galoisTrace E (E.K.mul (E.embed r) x) = E.K.mul (E.embed r) (galoisTrace E x) := by
  unfold galoisTrace
  rw [← fieldFinSum_mul_left]
  exact fieldFinSum_congr E.K (fun σ => by rw [E.act_mul_val, E.act_embed])

private theorem galoisTrace_inv {k : FieldStruct} (E : GaloisExt k)
    (τ : Fin E.G.order) (x : E.K.Carrier) :
    E.act τ (galoisTrace E x) = galoisTrace E x := by
  unfold galoisTrace
  rw [galois_act_finSum]
  have hc : fieldFinSum E.K (fun σ => E.act τ (E.act σ x)) =
      fieldFinSum E.K (fun σ => E.act (E.G.mul τ σ) x) :=
    fieldFinSum_congr E.K fun σ => (E.act_mul τ σ x).symm
  rw [hc]
  exact fieldFinSum_reindex E.K (fun σ => E.G.mul τ σ) (fun σ => E.G.mul (E.G.inv τ) σ)
    (fun σ => by rw [← E.G.mul_assoc, E.G.mul_left_inv, E.G.one_mul])
    (fun σ => by rw [← E.G.mul_assoc, finGroup_mul_right_inv, E.G.one_mul])
    (fun σ => E.act σ x)

private def traceListSum {k : FieldStruct} (E : GaloisExt k) (c : E.K.Carrier) :
    List (E.K.Carrier × E.K.Carrier) → E.K.Carrier
  | [] => E.K.zero
  | (a, b) :: rest => E.K.add (E.K.mul b (galoisTrace E (E.K.mul c a))) (traceListSum E c rest)

private theorem traceListSum_eq_finSum {k : FieldStruct} (E : GaloisExt k)
    (c : E.K.Carrier) (l : List (E.K.Carrier × E.K.Carrier)) :
    traceListSum E c l =
    fieldFinSum E.K (fun σ : Fin E.G.order =>
      E.K.mul (E.act σ c) (rawEvalAt E.toKAlg E.toFieldExt (E.actHom σ) l)) := by
  induction l with
  | nil =>
    change E.K.zero = fieldFinSum E.K (fun σ => E.K.mul (E.act σ c) E.K.zero)
    rw [fieldFinSum_congr E.K (g := fun _ => E.K.zero) (fun σ => field_mul_zero E.K _), fieldFinSum_zero]
  | cons p rest ih =>
    change E.K.add (E.K.mul p.2 (galoisTrace E (E.K.mul c p.1))) (traceListSum E c rest) =
           fieldFinSum E.K (fun σ => E.K.mul (E.act σ c)
             (E.K.add (E.K.mul p.2 (E.act σ p.1)) (rawEvalAt E.toKAlg E.toFieldExt (E.actHom σ) rest)))
    rw [ih]
    unfold galoisTrace
    rw [← fieldFinSum_mul_left, ← fieldFinSum_add]
    apply fieldFinSum_congr; intro σ
    rw [E.act_mul_val, E.K.left_distrib]
    apply congrArg (fun t => E.K.add t _)
    rw [← E.K.mul_assoc, E.K.mul_comm p.2 (E.act σ c), E.K.mul_assoc]

private theorem galois_trace_decomp {k : FieldStruct} (E : GaloisExt k)
    (l : List (E.K.Carrier × E.K.Carrier))
    (hl : ∀ σ : Fin E.G.order,
      rawEvalAt E.toKAlg E.toFieldExt (E.actHom σ) l =
      if σ = E.G.one then E.K.one else E.K.zero)
    (c : E.K.Carrier) :
    traceListSum E c l = c := by
  rw [traceListSum_eq_finSum]
  have hc : fieldFinSum E.K (fun σ => E.K.mul (E.act σ c) (rawEvalAt E.toKAlg E.toFieldExt (E.actHom σ) l)) =
      fieldFinSum E.K (fun σ => if σ = E.G.one then c else E.K.zero) := by
    apply fieldFinSum_congr; intro σ
    rw [hl σ]
    by_cases h : σ = E.G.one
    · subst h; rw [if_pos rfl, if_pos rfl, E.act_one, field_mul_one]
    · rw [if_neg h, if_neg h, field_mul_zero]
  rw [hc, fieldFinSum_ite_eq]

private theorem exists_nonzero_trace {k : FieldStruct} (E : GaloisExt k) :
    ∃ a0 : E.K.Carrier, galoisTrace E a0 ≠ E.K.zero := by
  rcases galois_delta_list E with ⟨l, hl⟩
  have h1 : traceListSum E E.K.one l = E.K.one := galois_trace_decomp E l hl E.K.one
  have hne : traceListSum E E.K.one l ≠ E.K.zero := by rw [h1]; exact E.K.zero_ne_one.symm
  clear hl h1
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons p rest ih =>
    let _ := E.K.decEq
    by_cases hp : galoisTrace E p.1 = E.K.zero
    · apply ih
      intro hrest
      apply hne
      change E.K.add (E.K.mul p.2 (galoisTrace E (E.K.mul E.K.one p.1))) (traceListSum E E.K.one rest) = E.K.zero
      rw [E.K.one_mul, hp, field_mul_zero, hrest, E.K.zero_add]
    · exact ⟨p.1, hp⟩

/-- Constructive retraction relation for `A ⊗_k K → A` induced by `c ↦ Tr(c · a0)`. -/
private def Retracts {k : FieldStruct} (E : GaloisExt k) (A : KAlg k)
    (a0 : E.K.Carrier) : List (A.Carrier × E.K.Carrier) → A.Carrier → Prop
  | [], res => res = A.zero
  | (a, c) :: rest, res =>
      ∃ (r : k.Carrier) (res' : A.Carrier),
        E.embed r = galoisTrace E (E.K.mul c a0) ∧
        Retracts E A a0 rest res' ∧
        res = A.add (A.smul r a) res'

private theorem retracts_exists {k : FieldStruct} (E : GaloisExt k) (A : KAlg k)
    (a0 : E.K.Carrier) (l : List (A.Carrier × E.K.Carrier)) :
    ∃ res : A.Carrier, Retracts E A a0 l res := by
  induction l with
  | nil => exact ⟨A.zero, rfl⟩
  | cons p rest ih =>
    rcases ih with ⟨res', hres'⟩
    rcases E.fixed_field (galoisTrace E (E.K.mul p.2 a0)) (fun σ => galoisTrace_inv E σ _) with ⟨r, hr⟩
    exact ⟨A.add (A.smul r p.1) res', r, res', hr, hres', rfl⟩

private theorem retracts_unique {k : FieldStruct} (E : GaloisExt k) (A : KAlg k)
    (a0 : E.K.Carrier) {l : List (A.Carrier × E.K.Carrier)} {res1 res2 : A.Carrier}
    (h1 : Retracts E A a0 l res1) (h2 : Retracts E A a0 l res2) : res1 = res2 := by
  induction l generalizing res1 res2 with
  | nil => rw [h1, h2]
  | cons p rest ih =>
    rcases h1 with ⟨r1, res1', hr1, hrest1, heq1⟩
    rcases h2 with ⟨r2, res2', hr2, hrest2, heq2⟩
    have hr : r1 = r2 := fieldExt_embed_inj E.toFieldExt (hr1.trans hr2.symm)
    have hrest : res1' = res2' := ih hrest1 hrest2
    rw [heq1, heq2, hr, hrest]

private theorem retracts_append {k : FieldStruct} (E : GaloisExt k) (A : KAlg k)
    (a0 : E.K.Carrier) {l1 l2 : List (A.Carrier × E.K.Carrier)} {res1 res2 : A.Carrier}
    (h1 : Retracts E A a0 l1 res1) (h2 : Retracts E A a0 l2 res2) :
    Retracts E A a0 (l1 ++ l2) (A.add res1 res2) := by
  induction l1 generalizing res1 with
  | nil => rw [h1, A.zero_add]; exact h2
  | cons p rest ih =>
    rcases h1 with ⟨r, res1', hr, hrest, heq⟩
    refine ⟨r, A.add res1' res2, hr, ih hrest, ?_⟩
    rw [heq, A.add_assoc]

private theorem retracts_tensorRel {k : FieldStruct} (E : GaloisExt k) (A : KAlg k)
    (a0 : E.K.Carrier) {l1 l2 : List (A.Carrier × E.K.Carrier)}
    (h : TensorRel A E.toFieldExt l1 l2) :
    ∀ res, Retracts E A a0 l1 res ↔ Retracts E A a0 l2 res := by
  have himp : ∀ {u v}, TensorRel A E.toFieldExt u v →
      ∀ r1 r2, Retracts E A a0 u r1 → Retracts E A a0 v r2 → r1 = r2 := by
    intro u v hrel
    induction hrel with
    | refl _ => intro r1 r2 h1 h2; exact retracts_unique E A a0 h1 h2
    | symm _ ih => intro r1 r2 h1 h2; exact (ih r2 r1 h2 h1).symm
    | trans _ _ ih1 ih2 =>
      intro r1 r3 h1 h3
      rcases retracts_exists E A a0 _ with ⟨r2, h2⟩
      exact (ih1 r1 r2 h1 h2).trans (ih2 r2 r3 h2 h3)
    | append_congr _ _ ih1 ih2 =>
      intro res1 res2 h1 h2
      rcases retracts_exists E A a0 _ with ⟨a1, ha1⟩
      rcases retracts_exists E A a0 _ with ⟨b1, hb1⟩
      rcases retracts_exists E A a0 _ with ⟨a2, ha2⟩
      rcases retracts_exists E A a0 _ with ⟨b2, hb2⟩
      have he1 : res1 = A.add a1 b1 := retracts_unique E A a0 h1 (retracts_append E A a0 ha1 hb1)
      have he2 : res2 = A.add a2 b2 := retracts_unique E A a0 h2 (retracts_append E A a0 ha2 hb2)
      rw [he1, he2, ih1 a1 a2 ha1 ha2, ih2 b1 b2 hb1 hb2]
    | append_comm u v =>
      intro res1 res2 h1 h2
      rcases retracts_exists E A a0 u with ⟨au, hau⟩
      rcases retracts_exists E A a0 v with ⟨av, hav⟩
      have he1 : res1 = A.add au av := retracts_unique E A a0 h1 (retracts_append E A a0 hau hav)
      have he2 : res2 = A.add av au := retracts_unique E A a0 h2 (retracts_append E A a0 hav hau)
      rw [he1, he2, A.add_comm]
    | add_left a1 a2 c =>
      intro res1 res2 h1 h2
      rcases h1 with ⟨r, _, hr, hnil, he1⟩
      rcases h2 with ⟨r1, res2', hr1, ⟨r2, _, hr2, hnil2, he2'⟩, he2⟩
      have hrr1 : r = r1 := fieldExt_embed_inj E.toFieldExt (hr.trans hr1.symm)
      have hrr2 : r = r2 := fieldExt_embed_inj E.toFieldExt (hr.trans hr2.symm)
      rw [he1, hnil, he2, he2', hnil2, kalg_add_zero, kalg_add_zero, ← hrr1, ← hrr2, A.smul_add]
    | add_right a c1 c2 =>
      intro res1 res2 h1 h2
      rcases h1 with ⟨r, _, hr, hnil, he1⟩
      rcases h2 with ⟨r1, res2', hr1, ⟨r2, _, hr2, hnil2, he2'⟩, he2⟩
      have hadd : r = k.add r1 r2 := by
        apply fieldExt_embed_inj E.toFieldExt
        rw [E.embed_add, hr, hr1, hr2, field_right_distrib, galoisTrace_add]
      rw [he1, hnil, he2, he2', hnil2, kalg_add_zero, kalg_add_zero, hadd, A.add_smul]
    | zero_left c =>
      intro res1 res2 h1 h2
      rcases h1 with ⟨r, _, _, hnil, he1⟩
      rw [he1, hnil, h2, kalg_smul_zero, A.zero_add]
    | zero_right a =>
      intro res1 res2 h1 h2
      rcases h1 with ⟨r, _, hr, hnil, he1⟩
      have hr0 : r = k.zero := by
        apply fieldExt_embed_inj E.toFieldExt
        rw [hr, E.embed_zero, field_zero_mul, galoisTrace_zero]
      rw [he1, hnil, h2, hr0, kalg_zero_smul, A.zero_add]
    | smul_mid s a c =>
      intro res1 res2 h1 h2
      rcases h1 with ⟨r1, _, hr1, hnil1, he1⟩
      rcases h2 with ⟨r2, _, hr2, hnil2, he2⟩
      have hmul : r2 = k.mul r1 s := by
        apply fieldExt_embed_inj E.toFieldExt
        rw [E.embed_mul, hr2, hr1, E.K.mul_assoc, galoisTrace_mul_embed, E.K.mul_comm]
      rw [he1, hnil1, he2, hnil2, kalg_add_zero, kalg_add_zero, hmul, A.smul_mul_assoc]
  intro res
  constructor
  · intro h1
    rcases retracts_exists E A a0 l2 with ⟨res2, h2⟩
    rw [himp h res res2 h1 h2]; exact h2
  · intro h2
    rcases retracts_exists E A a0 l1 with ⟨res1, h1⟩
    rw [← himp h res1 res h1 h2]; exact h1

private def retractQuot {k : FieldStruct} (E : GaloisExt k) (A : KAlg k)
    (a0 : E.K.Carrier) : BaseChangeCarrier A E.toFieldExt → A.Carrier → Prop :=
  Quot.lift (Retracts E A a0) (fun _ _ h => funext fun res => propext (retracts_tensorRel E A a0 h res))

private theorem retracts_eval {k : FieldStruct} (E : GaloisExt k) (A : KAlg k)
    (a0 : E.K.Carrier) (ι : KAlgHom A E.toKAlg)
    (l : List (A.Carrier × E.K.Carrier)) (res : A.Carrier)
    (hres : Retracts E A a0 l res) :
    ι.toFun res =
    fieldFinSum E.K (fun σ : Fin E.G.order =>
      E.K.mul (E.act σ a0)
        (E.act σ (rawEvalAt A E.toFieldExt (piAction E A (E.G.inv σ) ι) l))) := by
  induction l generalizing res with
  | nil =>
    rw [hres, ι.map_zero]
    symm
    change fieldFinSum E.K (fun σ => E.K.mul (E.act σ a0) (E.act σ E.K.zero)) = E.K.zero
    rw [fieldFinSum_congr E.K (g := fun _ => E.K.zero) (fun σ => by rw [E.act_zero, field_mul_zero]), fieldFinSum_zero]
  | cons p rest ih =>
    rcases hres with ⟨r, res', hr, hrest, heq⟩
    rw [heq, ι.map_add, ι.map_smul, ih res' hrest]
    change E.K.add (E.K.mul (E.embed r) (ι.toFun p.1)) (fieldFinSum E.K _) =
           fieldFinSum E.K (fun σ => E.K.mul (E.act σ a0)
             (E.act σ (E.K.add (E.K.mul p.2 (E.act (E.G.inv σ) (ι.toFun p.1)))
                               (rawEvalAt A E.toFieldExt (piAction E A (E.G.inv σ) ι) rest))))
    rw [hr]
    unfold galoisTrace
    rw [← fieldFinSum_mul_right, ← fieldFinSum_add]
    apply fieldFinSum_congr; intro σ
    rw [E.act_add, E.K.left_distrib]
    apply congrArg (fun t => E.K.add t _)
    rw [E.act_mul_val, E.act_mul_val, ← E.act_mul, finGroup_mul_right_inv, E.act_one,
        E.K.mul_comm (E.act σ p.2) (E.act σ a0), E.K.mul_assoc]

/-! ## Section 6: Part 2 — Tannakian Comparison `Φ_A`, Equivariance, Naturality, Reconstruction `η_A` -/

private def splitToHom {k : FieldStruct} {E : GaloisExt k} (A : SplitEtaleAlg E)
    (i : Fin A.deg) : KAlgHom A.alg E.toKAlg where
  toFun a := A.splitIso.hom.toFun (bcOfCarrier A.bc (pureTensor a E.K.one)) i
  map_zero := by
    have hz : pureTensor A.alg.zero E.K.one = Quot.mk (TensorRel A.alg E.toFieldExt) [] :=
      Quot.sound (TensorRel.zero_left E.K.one)
    rw [hz]
    have hbc : bcOfCarrier A.bc (Quot.mk (TensorRel A.alg E.toFieldExt) []) = A.bc.alg.zero :=
      A.bc.zero_eq.symm
    rw [hbc, A.splitIso.hom.map_zero]
    rfl
  map_one := by
    have hbc : bcOfCarrier A.bc (pureTensor A.alg.one E.K.one) = A.bc.alg.one :=
      A.bc.one_eq.symm
    rw [hbc, A.splitIso.hom.map_one]
    rfl
  map_add a b := by
    have ha : pureTensor (A.alg.add a b) E.K.one =
        Quot.mk (TensorRel A.alg E.toFieldExt) ([(a, E.K.one)] ++ [(b, E.K.one)]) :=
      Quot.sound (TensorRel.add_left a b E.K.one)
    rw [ha]
    have hbc : bcOfCarrier A.bc (Quot.mk (TensorRel A.alg E.toFieldExt) ([(a, E.K.one)] ++ [(b, E.K.one)])) =
        A.bc.alg.add (bcOfCarrier A.bc (pureTensor a E.K.one)) (bcOfCarrier A.bc (pureTensor b E.K.one)) :=
      (A.bc.add_eq [(a, E.K.one)] [(b, E.K.one)]).symm
    rw [hbc, A.splitIso.hom.map_add]
    rfl
  map_mul a b := by
    have hm : pureTensor (A.alg.mul a b) E.K.one =
        Quot.mk (TensorRel A.alg E.toFieldExt) (rawTensorMul A.alg E.toFieldExt [(a, E.K.one)] [(b, E.K.one)]) := by
      change Quot.mk _ [(A.alg.mul a b, E.K.one)] = Quot.mk _ [(A.alg.mul a b, E.K.mul E.K.one E.K.one)]
      rw [E.K.one_mul]
    rw [hm]
    have hbc : bcOfCarrier A.bc (Quot.mk (TensorRel A.alg E.toFieldExt)
          (rawTensorMul A.alg E.toFieldExt [(a, E.K.one)] [(b, E.K.one)])) =
        A.bc.alg.mul (bcOfCarrier A.bc (pureTensor a E.K.one)) (bcOfCarrier A.bc (pureTensor b E.K.one)) :=
      (A.bc.mul_eq [(a, E.K.one)] [(b, E.K.one)]).symm
    rw [hbc, A.splitIso.hom.map_mul]
    rfl
  map_smul r a := by
    have hs : pureTensor (A.alg.smul r a) E.K.one =
        Quot.mk (TensorRel A.alg E.toFieldExt) (rawTensorSmul A.alg E.toFieldExt (E.embed r) [(a, E.K.one)]) :=
      Quot.sound (TensorRel.smul_mid r a E.K.one)
    rw [hs]
    have hbc : bcOfCarrier A.bc (Quot.mk (TensorRel A.alg E.toFieldExt)
          (rawTensorSmul A.alg E.toFieldExt (E.embed r) [(a, E.K.one)])) =
        A.bc.alg.smul (E.embed r) (bcOfCarrier A.bc (pureTensor a E.K.one)) :=
      (A.bc.smul_eq (E.embed r) [(a, E.K.one)]).symm
    rw [hbc, A.splitIso.hom.map_smul]
    rfl

private theorem evalAtTensor_splitToHom {k : FieldStruct} {E : GaloisExt k} (A : SplitEtaleAlg E)
    (i : Fin A.deg) (z : BaseChangeCarrier A.alg E.toFieldExt) :
    evalAtTensor A.alg E.toFieldExt (splitToHom A i) z =
    A.splitIso.hom.toFun (bcOfCarrier A.bc z) i := by
  induction z using Quot.ind with | _ l =>
  induction l with
  | nil =>
    have hbc : bcOfCarrier A.bc (Quot.mk (TensorRel A.alg E.toFieldExt) []) = A.bc.alg.zero :=
      A.bc.zero_eq.symm
    rw [hbc, A.splitIso.hom.map_zero]
    rfl
  | cons p rest ih =>
    have hcons : Quot.mk (TensorRel A.alg E.toFieldExt) (p :: rest) =
        Quot.mk (TensorRel A.alg E.toFieldExt) ([p] ++ rest) := rfl
    rw [hcons, evalAtTensor_add]
    have hbc1 : bcOfCarrier A.bc (Quot.mk (TensorRel A.alg E.toFieldExt) ([p] ++ rest)) =
        A.bc.alg.add (bcOfCarrier A.bc (Quot.mk (TensorRel A.alg E.toFieldExt) [p]))
                     (bcOfCarrier A.bc (Quot.mk (TensorRel A.alg E.toFieldExt) rest)) :=
      (A.bc.add_eq [p] rest).symm
    rw [hbc1, A.splitIso.hom.map_add]
    change E.K.add (evalAtTensor A.alg E.toFieldExt (splitToHom A i) (pureTensor p.1 p.2)) _ =
           E.K.add (A.splitIso.hom.toFun (bcOfCarrier A.bc (Quot.mk _ [p])) i)
                   (A.splitIso.hom.toFun (bcOfCarrier A.bc (Quot.mk _ rest)) i)
    rw [ih, evalAtTensor_pure]
    apply congrArg (fun t => E.K.add t _)
    have hp : [p] = rawTensorSmul A.alg E.toFieldExt p.2 [(p.1, E.K.one)] := by
      change [(p.1, p.2)] = [(p.1, E.K.mul p.2 E.K.one)]
      rw [field_mul_one]
    rw [hp]
    have hbc2 : bcOfCarrier A.bc (Quot.mk (TensorRel A.alg E.toFieldExt)
          (rawTensorSmul A.alg E.toFieldExt p.2 [(p.1, E.K.one)])) =
        A.bc.alg.smul p.2 (bcOfCarrier A.bc (pureTensor p.1 E.K.one)) :=
      (A.bc.smul_eq p.2 [(p.1, E.K.one)]).symm
    rw [hbc2, A.splitIso.hom.map_smul]
    rfl

private def splitOfHom {k : FieldStruct} {E : GaloisExt k} (A : SplitEtaleAlg E)
    (ι : KAlgHom A.alg E.toKAlg) : Fin A.deg :=
  prodKAlg_projIndex E.K ((evalAtBcHom A.bc ι).comp A.splitIso.inv)

private theorem part2a_pi_bijection {k : FieldStruct} (E : GaloisExt k) (A : SplitEtaleAlg E) :
    (∀ i, splitOfHom A (splitToHom A i) = i) ∧
    (∀ ι, splitToHom A (splitOfHom A ι) = ι) := by
  constructor
  · intro i
    have huniq := (prodKAlg_hom_eq_proj E.K ((evalAtBcHom A.bc (splitToHom A i)).comp A.splitIso.inv)).2 i
    symm
    apply huniq
    intro v
    change evalAtTensor A.alg E.toFieldExt (splitToHom A i) (carrierOfBc A.bc (A.splitIso.inv.toFun v)) = v i
    rw [evalAtTensor_splitToHom, bcOfCarrier_carrierOfBc]
    exact congrFun (A.splitIso.hom_inv v) i
  · intro ι
    apply kalgHom_ext; intro a
    have hev := (prodKAlg_hom_eq_proj E.K ((evalAtBcHom A.bc ι).comp A.splitIso.inv)).1
      (A.splitIso.hom.toFun (bcOfCarrier A.bc (pureTensor a E.K.one)))
    change A.splitIso.hom.toFun (bcOfCarrier A.bc (pureTensor a E.K.one)) (splitOfHom A ι) = ι.toFun a
    dsimp only [splitOfHom]
    rw [← hev]
    change evalAtTensor A.alg E.toFieldExt ι
      (carrierOfBc A.bc (A.splitIso.inv.toFun (A.splitIso.hom.toFun (bcOfCarrier A.bc (pureTensor a E.K.one))))) = ι.toFun a
    rw [A.splitIso.inv_hom, carrierOfBc_bcOfCarrier, evalAtTensor_pure, E.K.one_mul]

private theorem part2b_eval_bijective {k : FieldStruct} (E : GaloisExt k) (A : SplitEtaleAlg E) :
    IsBijective (evalComparison E A.alg) := by
  have ⟨_, hrl⟩ := part2a_pi_bijection E A
  constructor
  · intro z1 z2 h
    have hfun : A.splitIso.hom.toFun (bcOfCarrier A.bc z1) = A.splitIso.hom.toFun (bcOfCarrier A.bc z2) := by
      funext i
      rw [← evalAtTensor_splitToHom A i z1, ← evalAtTensor_splitToHom A i z2]
      exact congrFun h (splitToHom A i)
    have hbc := congrArg A.splitIso.inv.toFun hfun
    rw [A.splitIso.inv_hom, A.splitIso.inv_hom] at hbc
    have hcar := congrArg (carrierOfBc A.bc) hbc
    rw [carrierOfBc_bcOfCarrier, carrierOfBc_bcOfCarrier] at hcar
    exact hcar
  · intro φ
    refine ⟨carrierOfBc A.bc (A.splitIso.inv.toFun (fun i => φ (splitToHom A i))), ?_⟩
    funext ι
    rw [← hrl ι]
    change evalAtTensor A.alg E.toFieldExt (splitToHom A (splitOfHom A ι))
      (carrierOfBc A.bc (A.splitIso.inv.toFun (fun i => φ (splitToHom A i)))) = φ (splitToHom A (splitOfHom A ι))
    rw [evalAtTensor_splitToHom, bcOfCarrier_carrierOfBc]
    exact congrFun (A.splitIso.hom_inv (fun i => φ (splitToHom A i))) (splitOfHom A ι)

private theorem part2b_eval_equivariant {k : FieldStruct} (E : GaloisExt k) (A : KAlg k)
    (σ : Fin E.G.order) (l : List (A.Carrier × E.K.Carrier)) :
    evalComparison E A (Quot.mk (TensorRel A E.toFieldExt) (rawTensorAct A E σ l)) =
    semilinAction E (KAlgHom A E.toKAlg) (piAction E A) σ
      (evalComparison E A (Quot.mk (TensorRel A E.toFieldExt) l)) := by
  funext ι
  induction l with
  | nil => exact (E.act_zero σ).symm
  | cons p rest ih =>
    change E.K.add (E.K.mul (E.act σ p.2) (ι.toFun p.1))
                   (evalComparison E A (Quot.mk _ (rawTensorAct A E σ rest)) ι) =
           E.act σ (E.K.add (E.K.mul p.2 (E.act (E.G.inv σ) (ι.toFun p.1)))
                            (evalComparison E A (Quot.mk _ rest) (piAction E A (E.G.inv σ) ι)))
    rw [ih, E.act_add, E.act_mul_val, ← E.act_mul, finGroup_mul_right_inv, E.act_one]
    rfl

private theorem part2c_eval_natural {k : FieldStruct} (E : GaloisExt k)
    (A B : KAlg k) (f : KAlgHom A B)
    (l : List (A.Carrier × E.K.Carrier)) (ι : KAlgHom B E.toKAlg) :
    evalComparison E B
      (Quot.mk (TensorRel B E.toFieldExt) (l.map (fun p => (f.toFun p.1, p.2)))) ι =
    evalComparison E A
      (Quot.mk (TensorRel A E.toFieldExt) l) (KAlgHom.comp ι f) := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    change E.K.add (E.K.mul p.2 (ι.toFun (f.toFun p.1)))
             (evalComparison E B (Quot.mk (TensorRel B E.toFieldExt) (rest.map (fun p => (f.toFun p.1, p.2)))) ι) =
           E.K.add (E.K.mul p.2 (ι.toFun (f.toFun p.1)))
             (evalComparison E A (Quot.mk (TensorRel A E.toFieldExt) rest) (KAlgHom.comp ι f))
    rw [ih]

private theorem part2d_recon_bijective {k : FieldStruct} (E : GaloisExt k) (A : SplitEtaleAlg E) :
    IsBijective (reconMap E A.alg).toFun := by
  rcases exists_nonzero_trace E with ⟨a0, ha0⟩
  rcases E.fixed_field (galoisTrace E a0) (fun σ => galoisTrace_inv E σ a0) with ⟨r0, hr0⟩
  have hr0ne : r0 ≠ k.zero := fun hz => ha0 (by rw [← hr0, hz, E.embed_zero])
  have ⟨hinjΦ, hsurjΦ⟩ := part2b_eval_bijective E A
  constructor
  · intro a1 a2 h
    have hev : evalComparison E A.alg (pureTensor a1 E.K.one) =
               evalComparison E A.alg (pureTensor a2 E.K.one) := by
      funext ι
      change E.K.add (E.K.mul E.K.one (ι.toFun a1)) E.K.zero =
             E.K.add (E.K.mul E.K.one (ι.toFun a2)) E.K.zero
      have hι := congrFun (congrArg Subtype.val h) ι
      exact congrArg (fun x => E.K.add (E.K.mul E.K.one x) E.K.zero) hι
    have hpt : pureTensor a1 E.K.one = pureTensor a2 E.K.one := hinjΦ _ _ hev
    have hret1 : retractQuot E A.alg a0 (pureTensor a1 E.K.one) (A.alg.smul r0 a1) :=
      ⟨r0, A.alg.zero, by rw [E.K.one_mul, hr0], rfl, (kalg_add_zero A.alg _).symm⟩
    have hret2 : retractQuot E A.alg a0 (pureTensor a2 E.K.one) (A.alg.smul r0 a2) :=
      ⟨r0, A.alg.zero, by rw [E.K.one_mul, hr0], rfl, (kalg_add_zero A.alg _).symm⟩
    rw [← hpt] at hret2
    have hsm : A.alg.smul r0 a1 = A.alg.smul r0 a2 := retracts_unique E A.alg a0 hret1 hret2
    have hinv := congrArg (A.alg.smul (k.inv r0)) hsm
    rw [← A.alg.smul_mul_assoc, ← A.alg.smul_mul_assoc, k.mul_comm (k.inv r0) r0,
        k.mul_inv_cancel r0 hr0ne, A.alg.smul_one, A.alg.smul_one] at hinv
    exact hinv
  · intro f
    rcases hsurjΦ f.val with ⟨z, hz⟩
    induction z using Quot.ind with | _ l =>
    rcases retracts_exists E A.alg a0 l with ⟨res, hres⟩
    refine ⟨A.alg.smul (k.inv r0) res, Subtype.ext (funext fun ι => ?_)⟩
    change ι.toFun (A.alg.smul (k.inv r0) res) = f.val ι
    rw [ι.map_smul, retracts_eval E A.alg a0 ι l res hres]
    have htr : fieldFinSum E.K (fun σ : Fin E.G.order =>
        E.K.mul (E.act σ a0) (E.act σ (rawEvalAt A.alg E.toFieldExt (piAction E A.alg (E.G.inv σ) ι) l))) =
        E.K.mul (E.embed r0) (f.val ι) := by
      have hc : fieldFinSum E.K (fun σ : Fin E.G.order =>
          E.K.mul (E.act σ a0) (E.act σ (rawEvalAt A.alg E.toFieldExt (piAction E A.alg (E.G.inv σ) ι) l))) =
          fieldFinSum E.K (fun σ : Fin E.G.order => E.K.mul (E.act σ a0) (f.val ι)) := by
        apply fieldFinSum_congr; intro σ
        have hσ : rawEvalAt A.alg E.toFieldExt (piAction E A.alg (E.G.inv σ) ι) l =
            f.val (piAction E A.alg (E.G.inv σ) ι) := congrFun hz (piAction E A.alg (E.G.inv σ) ι)
        rw [hσ, f.property, ← E.act_mul, finGroup_mul_right_inv, E.act_one]
      rw [hc, fieldFinSum_mul_right]
      change E.K.mul (galoisTrace E a0) (f.val ι) = E.K.mul (E.embed r0) (f.val ι)
      rw [hr0]
    rw [htr]
    change E.K.mul (E.embed (k.inv r0)) (E.K.mul (E.embed r0) (f.val ι)) = f.val ι
    rw [← E.K.mul_assoc, ← E.embed_mul, k.mul_comm (k.inv r0) r0,
        k.mul_inv_cancel r0 hr0ne, E.embed_one, E.K.one_mul]

/-! ## Section 7: Part 3 — Galois / Tannakian Descent for Finite `G`-Sets -/

private def evalGSetHom {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G)
    (x : Fin X.size) : KAlgHom (MapGAlg E (Fin X.size) X.act) E.toKAlg where
  toFun f := f.val x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_smul _ _ := rfl

private def avgGSet {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G)
    (φ : Fin X.size → E.K.Carrier) (a : E.K.Carrier) :
    (MapGAlg E (Fin X.size) X.act).Carrier :=
  ⟨fun x => fieldFinSum E.K (fun τ : Fin E.G.order =>
      E.act τ (E.K.mul (φ (X.act (E.G.inv τ) x)) a)),
   fun σ x => by
     dsimp only
     rw [galois_act_finSum]
     have hc : fieldFinSum E.K (fun τ => E.act σ (E.act τ (E.K.mul (φ (X.act (E.G.inv τ) x)) a))) =
         fieldFinSum E.K (fun τ => E.act (E.G.mul σ τ) (E.K.mul (φ (X.act (E.G.inv (E.G.mul σ τ)) (X.act σ x))) a)) := by
       apply fieldFinSum_congr; intro τ
       rw [← E.act_mul, finGroup_inv_mul, X.act_mul, ← X.act_mul (E.G.inv σ) σ x,
           E.G.mul_left_inv, X.act_one]
     rw [hc]
     exact (fieldFinSum_reindex E.K (fun τ => E.G.mul σ τ) (fun τ => E.G.mul (E.G.inv σ) τ)
       (fun τ => by rw [← E.G.mul_assoc, E.G.mul_left_inv, E.G.one_mul])
       (fun τ => by rw [← E.G.mul_assoc, finGroup_mul_right_inv, E.G.one_mul])
       (fun τ => E.act τ (E.K.mul (φ (X.act (E.G.inv τ) (X.act σ x))) a))).symm⟩

private def descentInvList {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G)
    (l_split : List (E.K.Carrier × E.K.Carrier))
    (φ : Fin X.size → E.K.Carrier) :
    List ((MapGAlg E (Fin X.size) X.act).Carrier × E.K.Carrier) :=
  l_split.map (fun p => (avgGSet E X φ p.1, p.2))

private theorem descentComparison_inv_aux {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G)
    (l_split : List (E.K.Carrier × E.K.Carrier))
    (φ : Fin X.size → E.K.Carrier) (x : Fin X.size) :
    rawEvalAt (MapGAlg E (Fin X.size) X.act) E.toFieldExt (evalGSetHom E X x)
      (descentInvList E X l_split φ) =
    fieldFinSum E.K (fun τ : Fin E.G.order =>
      E.K.mul (E.act τ (φ (X.act (E.G.inv τ) x)))
              (rawEvalAt E.toKAlg E.toFieldExt (E.actHom τ) l_split)) := by
  induction l_split with
  | nil =>
    change E.K.zero = fieldFinSum E.K (fun τ => E.K.mul (E.act τ (φ (X.act (E.G.inv τ) x))) E.K.zero)
    rw [fieldFinSum_congr E.K (g := fun _ => E.K.zero) (fun τ => field_mul_zero E.K _), fieldFinSum_zero]
  | cons p rest ih =>
    change E.K.add (E.K.mul p.2 (fieldFinSum E.K (fun τ => E.act τ (E.K.mul (φ (X.act (E.G.inv τ) x)) p.1))))
                   (rawEvalAt _ _ _ (descentInvList E X rest φ)) =
           fieldFinSum E.K (fun τ => E.K.mul (E.act τ (φ (X.act (E.G.inv τ) x)))
             (E.K.add (E.K.mul p.2 (E.act τ p.1)) (rawEvalAt E.toKAlg E.toFieldExt (E.actHom τ) rest)))
    rw [ih, ← fieldFinSum_mul_left, ← fieldFinSum_add]
    apply fieldFinSum_congr; intro τ
    rw [E.act_mul_val, E.K.left_distrib]
    apply congrArg (fun t => E.K.add t _)
    rw [← E.K.mul_assoc, E.K.mul_comm p.2 (E.act τ _), E.K.mul_assoc]

private theorem descentComparison_inv {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G)
    (l_split : List (E.K.Carrier × E.K.Carrier))
    (hl : ∀ σ : Fin E.G.order,
      rawEvalAt E.toKAlg E.toFieldExt (E.actHom σ) l_split =
      if σ = E.G.one then E.K.one else E.K.zero)
    (φ : Fin X.size → E.K.Carrier) :
    descentComparison E X (Quot.mk _ (descentInvList E X l_split φ)) = φ := by
  funext x
  change rawEvalAt (MapGAlg E (Fin X.size) X.act) E.toFieldExt (evalGSetHom E X x)
    (descentInvList E X l_split φ) = φ x
  rw [descentComparison_inv_aux]
  have hc : fieldFinSum E.K (fun τ : Fin E.G.order =>
      E.K.mul (E.act τ (φ (X.act (E.G.inv τ) x))) (rawEvalAt E.toKAlg E.toFieldExt (E.actHom τ) l_split)) =
      fieldFinSum E.K (fun τ : Fin E.G.order => if τ = E.G.one then φ x else E.K.zero) := by
    apply fieldFinSum_congr; intro τ
    rw [hl τ]
    by_cases h : τ = E.G.one
    · subst h; rw [if_pos rfl, if_pos rfl, finGroup_inv_one, X.act_one, E.act_one, field_mul_one]
    · rw [if_neg h, if_neg h, field_mul_zero]
  rw [hc, fieldFinSum_ite_eq]

private theorem descentInv_zero {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G)
    (l_split : List (E.K.Carrier × E.K.Carrier)) :
    TensorRel (MapGAlg E (Fin X.size) X.act) E.toFieldExt
      (descentInvList E X l_split (fun _ => E.K.zero)) [] := by
  induction l_split with
  | nil => exact TensorRel.refl []
  | cons p rest ih =>
    have hz : avgGSet E X (fun _ => E.K.zero) p.1 = (MapGAlg E (Fin X.size) X.act).zero := by
      apply Subtype.ext; funext x
      change fieldFinSum E.K (fun τ => E.act τ (E.K.mul E.K.zero p.1)) = E.K.zero
      rw [fieldFinSum_congr E.K (g := fun _ => E.K.zero) (fun τ => by rw [field_zero_mul, E.act_zero]),
          fieldFinSum_zero]
    have h1 : TensorRel (MapGAlg E (Fin X.size) X.act) E.toFieldExt
        [(avgGSet E X (fun _ => E.K.zero) p.1, p.2)] [] := by
      rw [hz]; exact TensorRel.zero_left p.2
    exact TensorRel.append_congr h1 ih

private theorem descentInv_add {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G)
    (l_split : List (E.K.Carrier × E.K.Carrier))
    (φ1 φ2 : Fin X.size → E.K.Carrier) :
    TensorRel (MapGAlg E (Fin X.size) X.act) E.toFieldExt
      (descentInvList E X l_split (fun x => E.K.add (φ1 x) (φ2 x)))
      (descentInvList E X l_split φ1 ++ descentInvList E X l_split φ2) := by
  induction l_split with
  | nil => exact TensorRel.refl []
  | cons p rest ih =>
    have ha : avgGSet E X (fun x => E.K.add (φ1 x) (φ2 x)) p.1 =
        (MapGAlg E (Fin X.size) X.act).add (avgGSet E X φ1 p.1) (avgGSet E X φ2 p.1) := by
      apply Subtype.ext; funext x
      change fieldFinSum E.K (fun τ => E.act τ (E.K.mul (E.K.add (φ1 _) (φ2 _)) p.1)) =
             E.K.add (fieldFinSum E.K _) (fieldFinSum E.K _)
      rw [← fieldFinSum_add]
      apply fieldFinSum_congr; intro τ
      rw [field_right_distrib, E.act_add]
    have h1 : TensorRel (MapGAlg E (Fin X.size) X.act) E.toFieldExt
        [(avgGSet E X (fun x => E.K.add (φ1 x) (φ2 x)) p.1, p.2)]
        [(avgGSet E X φ1 p.1, p.2), (avgGSet E X φ2 p.1, p.2)] := by
      rw [ha]; exact TensorRel.add_left _ _ _
    have h2 := TensorRel.append_congr h1 ih
    exact TensorRel.trans h2 (tensorRel_swap_mid [(avgGSet E X φ1 p.1, p.2)] [(avgGSet E X φ2 p.1, p.2)] _ _)

private theorem descentInv_pure {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G)
    (l_split : List (E.K.Carrier × E.K.Carrier))
    (f : (MapGAlg E (Fin X.size) X.act).Carrier) (c : E.K.Carrier) :
    TensorRel (MapGAlg E (Fin X.size) X.act) E.toFieldExt
      (descentInvList E X l_split (fun x => E.K.mul c (f.val x)))
      [(f, traceListSum E c l_split)] := by
  induction l_split with
  | nil => exact TensorRel.symm (TensorRel.zero_right f)
  | cons p rest ih =>
    have havg : ∃ r : k.Carrier,
        E.embed r = galoisTrace E (E.K.mul c p.1) ∧
        avgGSet E X (fun x => E.K.mul c (f.val x)) p.1 = (MapGAlg E (Fin X.size) X.act).smul r f := by
      rcases E.fixed_field (galoisTrace E (E.K.mul c p.1)) (fun σ => galoisTrace_inv E σ _) with ⟨r, hr⟩
      refine ⟨r, hr, Subtype.ext (funext fun x => ?_)⟩
      change fieldFinSum E.K (fun τ => E.act τ (E.K.mul (E.K.mul c (f.val (X.act (E.G.inv τ) x))) p.1)) =
             E.K.mul (E.embed r) (f.val x)
      rw [hr]
      unfold galoisTrace
      rw [← fieldFinSum_mul_right]
      apply fieldFinSum_congr; intro τ
      rw [f.property, E.act_mul_val, E.act_mul_val, E.act_mul_val,
          ← E.act_mul, finGroup_mul_right_inv, E.act_one,
          E.K.mul_assoc (E.act τ c), E.K.mul_comm (f.val x) (E.act τ p.1), ← E.K.mul_assoc]
    rcases havg with ⟨r, hr, hsm⟩
    have h1 : TensorRel (MapGAlg E (Fin X.size) X.act) E.toFieldExt
        [(avgGSet E X (fun x => E.K.mul c (f.val x)) p.1, p.2)]
        [(f, E.K.mul p.2 (galoisTrace E (E.K.mul c p.1)))] := by
      rw [hsm, ← hr, E.K.mul_comm p.2 (E.embed r)]
      exact TensorRel.smul_mid r f p.2
    have h2 := TensorRel.append_congr h1 ih
    exact TensorRel.trans h2 (TensorRel.symm (TensorRel.add_right f _ _))

private theorem inv_descentComparison {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G)
    (l_split : List (E.K.Carrier × E.K.Carrier))
    (hl : ∀ σ : Fin E.G.order,
      rawEvalAt E.toKAlg E.toFieldExt (E.actHom σ) l_split =
      if σ = E.G.one then E.K.one else E.K.zero)
    (z : BaseChangeCarrier (MapGAlg E (Fin X.size) X.act) E.toFieldExt) :
    Quot.mk _ (descentInvList E X l_split (descentComparison E X z)) = z := by
  induction z using Quot.ind with | _ l =>
  apply Quot.sound
  induction l with
  | nil => exact descentInv_zero E X l_split
  | cons p rest ih =>
    have hadd := descentInv_add E X l_split
      (fun x => E.K.mul p.2 (p.1.val x))
      (descentComparison E X (Quot.mk _ rest))
    have hp := descentInv_pure E X l_split p.1 p.2
    rw [galois_trace_decomp E l_split hl p.2] at hp
    exact TensorRel.trans hadd (TensorRel.append_congr hp ih)

private theorem part3a_descent_bijective {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G) :
    IsBijective (descentComparison E X) := by
  rcases galois_delta_list E with ⟨l_split, hl⟩
  constructor
  · intro z1 z2 h
    rw [← inv_descentComparison E X l_split hl z1, ← inv_descentComparison E X l_split hl z2, h]
  · intro φ
    exact ⟨Quot.mk _ (descentInvList E X l_split φ), descentComparison_inv E X l_split hl φ⟩

private def descentComparisonHom {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G) :
    KAlgHom (mkBaseChangeAlg (MapGAlg E (Fin X.size) X.act) E.toFieldExt).alg (ProdKAlg E.K X.size) where
  toFun := descentComparison E X
  map_zero := funext fun _ => rfl
  map_one := funext fun x => by
    change evalAtTensor (MapGAlg E (Fin X.size) X.act) E.toFieldExt (evalGSetHom E X x)
      (pureTensor (MapGAlg E (Fin X.size) X.act).one E.K.one) = E.K.one
    rw [evalAtTensor_pure, E.K.one_mul]; rfl
  map_add z1 z2 := funext fun x => by
    induction z1 using Quot.ind with | _ l1 =>
    induction z2 using Quot.ind with | _ l2 =>
    exact evalAtTensor_add (MapGAlg E (Fin X.size) X.act) E.toFieldExt (evalGSetHom E X x) l1 l2
  map_mul z1 z2 := funext fun x => by
    induction z1 using Quot.ind with | _ l1 =>
    induction z2 using Quot.ind with | _ l2 =>
    exact evalAtTensor_mul (MapGAlg E (Fin X.size) X.act) E.toFieldExt (evalGSetHom E X x) l1 l2
  map_smul c z := funext fun x => by
    induction z using Quot.ind with | _ l =>
    exact evalAtTensor_smul (MapGAlg E (Fin X.size) X.act) E.toFieldExt (evalGSetHom E X x) c l

private def mkKAlgIsoOfInv {k : FieldStruct} {A B : KAlg k}
    (hom : KAlgHom A B) (invFun : B.Carrier → A.Carrier)
    (hhi : ∀ b, hom.toFun (invFun b) = b)
    (hih : ∀ a, invFun (hom.toFun a) = a) : KAlgIso A B where
  hom := hom
  inv := {
    toFun := invFun
    map_zero := by rw [← hom.map_zero, hih]
    map_one := by rw [← hom.map_one, hih]
    map_add b1 b2 := by rw [← hih (A.add (invFun b1) (invFun b2)), hom.map_add, hhi, hhi]
    map_mul b1 b2 := by rw [← hih (A.mul (invFun b1) (invFun b2)), hom.map_mul, hhi, hhi]
    map_smul r b := by rw [← hih (A.smul r (invFun b)), hom.map_smul, hhi]
  }
  hom_inv := hhi
  inv_hom := hih

private theorem part3b_and_3c {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G) :
    (∃ S : SplitEtaleAlg E, S.alg = MapGAlg E (Fin X.size) X.act ∧ S.deg = X.size) ∧
    (∃ (ev : Fin X.size → KAlgHom (MapGAlg E (Fin X.size) X.act) E.toKAlg),
      (∀ x f, (ev x).toFun f = f.val x) ∧
      IsBijective ev ∧
      (∀ σ x, ev (X.act σ x) = piAction E (MapGAlg E (Fin X.size) X.act) σ (ev x))) := by
  rcases galois_delta_list E with ⟨l_split, hl⟩
  let S : SplitEtaleAlg E := {
    alg := MapGAlg E (Fin X.size) X.act
    deg := X.size
    bc := mkBaseChangeAlg (MapGAlg E (Fin X.size) X.act) E.toFieldExt
    splitIso := mkKAlgIsoOfInv (descentComparisonHom E X)
      (fun φ => Quot.mk _ (descentInvList E X l_split φ))
      (descentComparison_inv E X l_split hl)
      (inv_descentComparison E X l_split hl)
  }
  refine ⟨⟨S, rfl, rfl⟩, ⟨evalGSetHom E X, fun _ _ => rfl, ?_, fun σ x => kalgHom_ext fun f => f.property σ x⟩⟩
  have ⟨hlr, hrl⟩ := part2a_pi_bijection E S
  have heq : evalGSetHom E X = splitToHom S := by
    funext x
    apply kalgHom_ext; intro f
    change f.val x = evalAtTensor (MapGAlg E (Fin X.size) X.act) E.toFieldExt (evalGSetHom E X x) (pureTensor f E.K.one)
    rw [evalAtTensor_pure, E.K.one_mul]; rfl
  rw [heq]
  constructor
  · intro x1 x2 h
    have := congrArg (splitOfHom S) h
    rw [hlr, hlr] at this
    exact this
  · intro ι
    exact ⟨splitOfHom S ι, hrl ι⟩

/-! ## Section 8: Part 4 — Concrete Non-Degenerate Instantiation (`𝔽_9 / 𝔽_3`, `G = ℤ/2ℤ`) -/

private def f3Add (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Neg (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Mul (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Inv (a : Fin 3) : Fin 3 := a

private def F3Field : FieldStruct where
  Carrier := Fin 3
  decEq := inferInstance
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f3Add
  neg := f3Neg
  mul := f3Mul
  inv := f3Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  inv_zero := by decide

private def f9Add (x y : Fin 3 × Fin 3) : Fin 3 × Fin 3 := (f3Add x.1 y.1, f3Add x.2 y.2)
private def f9Neg (x : Fin 3 × Fin 3) : Fin 3 × Fin 3 := (f3Neg x.1, f3Neg x.2)
private def f9Mul (x y : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (f3Add (f3Mul x.1 y.1) (f3Mul ⟨2, by decide⟩ (f3Mul x.2 y.2)),
   f3Add (f3Mul x.1 y.2) (f3Mul x.2 y.1))
private def f9Inv (x : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  let norm := f3Add (f3Mul x.1 x.1) (f3Mul x.2 x.2)
  (f3Mul x.1 norm, f3Mul (f3Neg x.2) norm)

private instance decForallProdFin3 (P : Fin 3 × Fin 3 → Prop) [∀ a b, Decidable (P (a, b))] :
    Decidable (∀ x : Fin 3 × Fin 3, P x) :=
  if h : ∀ a b, P (a, b) then isTrue (fun ⟨a, b⟩ => h a b)
  else isFalse (fun h' => h (fun a b => h' (a, b)))

private def F9Field : FieldStruct where
  Carrier := Fin 3 × Fin 3
  decEq := inferInstance
  zero := (⟨0, by decide⟩, ⟨0, by decide⟩)
  one := (⟨1, by decide⟩, ⟨0, by decide⟩)
  add := f9Add
  neg := f9Neg
  mul := f9Mul
  inv := f9Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  inv_zero := by decide

private def Z2Group : FinGroup where
  order := 2
  pos := by decide
  one := ⟨0, by decide⟩
  mul a b := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  inv a := a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_left_inv := by decide

private def f9Act (σ : Fin 2) (x : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  if σ.val = 0 then x else (x.1, f3Neg x.2)

private theorem f9_split_calc0 (u v : Fin 3 × Fin 3) :
    F9Field.add
      (F9Field.mul (F9Field.mul (⟨2, by decide⟩, ⟨0, by decide⟩) (F9Field.add u v))
                   (f9Act ⟨0, by decide⟩ (⟨1, by decide⟩, ⟨0, by decide⟩)))
      (F9Field.add
        (F9Field.mul (F9Field.mul (⟨0, by decide⟩, ⟨1, by decide⟩) (F9Field.add u (F9Field.neg v)))
                     (f9Act ⟨0, by decide⟩ (⟨0, by decide⟩, ⟨1, by decide⟩)))
        F9Field.zero) = u := by
  dsimp only [F9Field]; revert u v; decide

private theorem f9_split_calc1 (u v : Fin 3 × Fin 3) :
    F9Field.add
      (F9Field.mul (F9Field.mul (⟨2, by decide⟩, ⟨0, by decide⟩) (F9Field.add u v))
                   (f9Act ⟨1, by decide⟩ (⟨1, by decide⟩, ⟨0, by decide⟩)))
      (F9Field.add
        (F9Field.mul (F9Field.mul (⟨0, by decide⟩, ⟨1, by decide⟩) (F9Field.add u (F9Field.neg v)))
                     (f9Act ⟨1, by decide⟩ (⟨0, by decide⟩, ⟨1, by decide⟩)))
        F9Field.zero) = v := by
  dsimp only [F9Field]; revert u v; decide

private def F9_over_F3 : GaloisExt F3Field where
  K := F9Field
  embed r := (r, ⟨0, by decide⟩)
  embed_zero := rfl
  embed_one := rfl
  embed_add := by dsimp only [F3Field, F9Field]; decide
  embed_mul := by dsimp only [F3Field, F9Field]; decide
  G := Z2Group
  act := f9Act
  act_one := by dsimp only [F9Field, Z2Group]; decide
  act_mul := by dsimp only [F9Field, Z2Group]; decide
  act_zero := by dsimp only [F9Field, Z2Group]; decide
  act_one_val := by dsimp only [F9Field, Z2Group]; decide
  act_add := by dsimp only [F9Field, Z2Group]; decide
  act_mul_val := by dsimp only [F9Field, Z2Group]; decide
  act_embed := by dsimp only [F3Field, F9Field, Z2Group]; decide
  fixed_field := by
    rintro ⟨a, b⟩ h
    have h1 := congrArg Prod.snd (h ⟨1, by decide⟩)
    have hb : b = ⟨0, by decide⟩ := by
      clear h; revert a b h1; decide
    exact ⟨a, by rw [hb]⟩
  galois_split φ := by
    let u := φ ⟨0, by decide⟩
    let v := φ ⟨1, by decide⟩
    refine ⟨Quot.mk _
      [((⟨1, by decide⟩, ⟨0, by decide⟩), F9Field.mul (⟨2, by decide⟩, ⟨0, by decide⟩) (F9Field.add u v)),
       ((⟨0, by decide⟩, ⟨1, by decide⟩), F9Field.mul (⟨0, by decide⟩, ⟨1, by decide⟩) (F9Field.add u (F9Field.neg v)))], ?_⟩
    intro σ
    match σ with
    | ⟨0, _⟩ => exact f9_split_calc0 u v
    | ⟨1, _⟩ => exact f9_split_calc1 u v

private def Z2RegGSet : FinGSet Z2Group where
  size := 2
  act := Z2Group.mul
  act_one := Z2Group.one_mul
  act_mul := Z2Group.mul_assoc

private theorem part4_concrete_instance :
    ∃ (k : FieldStruct) (E : GaloisExt k) (A : SplitEtaleAlg E),
      E.G.order = 2 ∧ A.deg = 2 ∧
      ∃ ι1 ι2 : KAlgHom A.alg E.toKAlg, ∃ a : A.alg.Carrier, ι1.toFun a ≠ ι2.toFun a := by
  rcases (part3b_and_3c F9_over_F3 Z2RegGSet).1 with ⟨S, hSalg, hSdeg⟩
  refine ⟨F3Field, F9_over_F3, S, rfl, hSdeg, ?_⟩
  let a0 : (MapGAlg F9_over_F3 (Fin 2) Z2RegGSet.act).Carrier :=
    ⟨fun x => if x.val = 0 then (⟨0, by decide⟩, ⟨1, by decide⟩) else (⟨0, by decide⟩, ⟨2, by decide⟩),
     by dsimp only [F9_over_F3, F9Field, Z2RegGSet, Z2Group]; decide⟩
  let ι1 : KAlgHom S.alg F9_over_F3.toKAlg := hSalg.symm ▸ evalGSetHom F9_over_F3 Z2RegGSet ⟨0, by decide⟩
  let ι2 : KAlgHom S.alg F9_over_F3.toKAlg := hSalg.symm ▸ evalGSetHom F9_over_F3 Z2RegGSet ⟨1, by decide⟩
  let a : S.alg.Carrier := hSalg.symm ▸ a0
  refine ⟨ι1, ι2, a, ?_⟩
  have hcast : ∀ (B : KAlg F3Field) (heq : B = MapGAlg F9_over_F3 (Fin 2) Z2RegGSet.act),
      (heq.symm ▸ evalGSetHom F9_over_F3 Z2RegGSet ⟨0, by decide⟩ : KAlgHom B F9_over_F3.toKAlg).toFun (heq.symm ▸ a0) ≠
      (heq.symm ▸ evalGSetHom F9_over_F3 Z2RegGSet ⟨1, by decide⟩ : KAlgHom B F9_over_F3.toKAlg).toFun (heq.symm ▸ a0) := by
    intro B heq
    subst heq
    dsimp only [evalGSetHom, a0, F9_over_F3, F9Field]
    decide
  exact hcast S.alg hSalg

end OMA.P_mo_320766

/-- Complete constructive proof of `OMA.S_mo_320766.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_320766.main := by
  refine ⟨OMA.P_mo_320766.part1a_artin_monoid_chars,
          OMA.P_mo_320766.part1b_artin_kalg_homs,
          fun _ E A =>
            ⟨⟨OMA.P_mo_320766.splitToHom A, OMA.P_mo_320766.splitOfHom A,
              OMA.P_mo_320766.part2a_pi_bijection E A⟩,
             OMA.P_mo_320766.part2b_eval_bijective E A,
             OMA.P_mo_320766.part2b_eval_equivariant E A.alg,
             fun B f l ι => OMA.P_mo_320766.part2c_eval_natural E A.alg B.alg f l ι,
             OMA.P_mo_320766.part2d_recon_bijective E A⟩,
          fun _ E X =>
            ⟨OMA.P_mo_320766.part3a_descent_bijective E X,
             (OMA.P_mo_320766.part3b_and_3c E X).1,
             (OMA.P_mo_320766.part3b_and_3c E X).2⟩,
          OMA.P_mo_320766.part4_concrete_instance⟩
