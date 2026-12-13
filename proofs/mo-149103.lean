import OMAStatements.S_mo_149103

namespace OMA.P_mo_149103

open OMA.S_mo_149103

section RingBasics

variable {K : Type} {z o : K} {add : K → K → K} {neg : K → K} {mul : K → K → K}

private theorem r_add_assoc (hr : IsCommRing K z o add neg mul) (a b c : K) :
    add (add a b) c = add a (add b c) := hr.1 a b c

private theorem r_add_comm (hr : IsCommRing K z o add neg mul) (a b : K) :
    add a b = add b a := hr.2.1 a b

private theorem r_zero_add (hr : IsCommRing K z o add neg mul) (a : K) :
    add z a = a := hr.2.2.1 a

private theorem r_add_zero (hr : IsCommRing K z o add neg mul) (a : K) :
    add a z = a := by
  rw [r_add_comm hr, r_zero_add hr]

private theorem r_neg_add (hr : IsCommRing K z o add neg mul) (a : K) :
    add (neg a) a = z := hr.2.2.2.1 a

private theorem r_add_neg (hr : IsCommRing K z o add neg mul) (a : K) :
    add a (neg a) = z := by
  rw [r_add_comm hr, r_neg_add hr]

private theorem r_mul_assoc (hr : IsCommRing K z o add neg mul) (a b c : K) :
    mul (mul a b) c = mul a (mul b c) := hr.2.2.2.2.1 a b c

private theorem r_mul_comm (hr : IsCommRing K z o add neg mul) (a b : K) :
    mul a b = mul b a := hr.2.2.2.2.2.1 a b

private theorem r_one_mul (hr : IsCommRing K z o add neg mul) (a : K) :
    mul o a = a := hr.2.2.2.2.2.2.1 a

private theorem r_mul_one (hr : IsCommRing K z o add neg mul) (a : K) :
    mul a o = a := by
  rw [r_mul_comm hr, r_one_mul hr]

private theorem r_left_distrib (hr : IsCommRing K z o add neg mul) (a b c : K) :
    mul a (add b c) = add (mul a b) (mul a c) := hr.2.2.2.2.2.2.2 a b c

private theorem r_right_distrib (hr : IsCommRing K z o add neg mul) (a b c : K) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  rw [r_mul_comm hr, r_left_distrib hr, r_mul_comm hr c a, r_mul_comm hr c b]

private theorem r_add_left_cancel (hr : IsCommRing K z o add neg mul) {a b c : K}
    (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← r_add_assoc hr, ← r_add_assoc hr, r_neg_add hr, r_zero_add hr, r_zero_add hr] at h1
  exact h1

private theorem r_neg_unique (hr : IsCommRing K z o add neg mul) {a b : K}
    (h : add a b = z) : b = neg a := by
  apply r_add_left_cancel hr (a := a)
  rw [h, r_add_neg hr]

private theorem r_neg_zero (hr : IsCommRing K z o add neg mul) : neg z = z :=
  (r_neg_unique hr (r_zero_add hr z)).symm

private theorem r_neg_neg (hr : IsCommRing K z o add neg mul) (a : K) : neg (neg a) = a :=
  (r_neg_unique hr (r_neg_add hr a)).symm

private theorem r_neg_add_distrib (hr : IsCommRing K z o add neg mul) (a b : K) :
    neg (add a b) = add (neg a) (neg b) := by
  symm
  apply r_neg_unique hr
  rw [r_add_assoc hr, r_add_comm hr b, r_add_assoc hr (neg a) (neg b) b,
    r_neg_add hr, r_add_zero hr, r_add_neg hr]

private theorem r_mul_zero (hr : IsCommRing K z o add neg mul) (a : K) : mul a z = z := by
  have h : add (mul a z) (mul a z) = add (mul a z) z := by
    rw [← r_left_distrib hr, r_zero_add hr, r_add_zero hr]
  exact r_add_left_cancel hr h

private theorem r_zero_mul (hr : IsCommRing K z o add neg mul) (a : K) : mul z a = z := by
  rw [r_mul_comm hr, r_mul_zero hr]

private theorem r_mul_neg (hr : IsCommRing K z o add neg mul) (a b : K) :
    mul a (neg b) = neg (mul a b) := by
  apply r_neg_unique hr
  rw [← r_left_distrib hr, r_add_neg hr, r_mul_zero hr]

private theorem r_neg_mul (hr : IsCommRing K z o add neg mul) (a b : K) :
    mul (neg a) b = neg (mul a b) := by
  rw [r_mul_comm hr, r_mul_neg hr, r_mul_comm hr]

private theorem r_add_four (hr : IsCommRing K z o add neg mul) (a b c d : K) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [r_add_assoc hr, ← r_add_assoc hr b c d, r_add_comm hr b c,
    r_add_assoc hr c b d, ← r_add_assoc hr a c]

private theorem finSum_congr {m : Nat} {f g : Fin m → K} (h : ∀ i, f i = g i) :
    finSum z add m f = finSum z add m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold finSum
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSum_zero (hr : IsCommRing K z o add neg mul) {m : Nat} {f : Fin m → K}
    (h : ∀ i, f i = z) : finSum z add m f = z := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold finSum
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩, r_zero_add hr]

private theorem finSum_add (hr : IsCommRing K z o add neg mul) {m : Nat} (f g : Fin m → K) :
    finSum z add m (fun i => add (f i) (g i)) = add (finSum z add m f) (finSum z add m g) := by
  induction m with
  | zero => exact (r_zero_add hr z).symm
  | succ k ih =>
    unfold finSum
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    exact r_add_four hr _ _ _ _

private theorem finSum_mul_left (hr : IsCommRing K z o add neg mul) {m : Nat} (c : K) (f : Fin m → K) :
    mul c (finSum z add m f) = finSum z add m (fun i => mul c (f i)) := by
  induction m with
  | zero => exact r_mul_zero hr c
  | succ k ih =>
    unfold finSum
    rw [r_left_distrib hr, ih (fun i => f i.castSucc)]

private theorem finSum_mul_right (hr : IsCommRing K z o add neg mul) {m : Nat} (f : Fin m → K) (c : K) :
    mul (finSum z add m f) c = finSum z add m (fun i => mul (f i) c) := by
  induction m with
  | zero => exact r_zero_mul hr c
  | succ k ih =>
    unfold finSum
    rw [r_right_distrib hr, ih (fun i => f i.castSucc)]

private theorem finSum_single (hr : IsCommRing K z o add neg mul) {m : Nat} (f : Fin m → K)
    (k : Fin m) (h : ∀ i : Fin m, i ≠ k → f i = z) :
    finSum z add m f = f k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ r ih =>
    unfold finSum
    by_cases hk : k.val = r
    · have hkeq : k = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hk
      rw [hkeq]
      have hrest : finSum z add r (fun i => f i.castSucc) = z := by
        apply finSum_zero hr
        intro i
        apply h i.castSucc
        intro heq
        have hlt : i.val < r := i.isLt
        have hval : i.val = r := by
          have := congrArg Fin.val heq
          simpa [hkeq] using this
        omega
      rw [hrest, r_zero_add hr]
    · have hklt : k.val < r := by have := k.isLt; omega
      have hlast : f ⟨r, Nat.lt_succ_self r⟩ = z := by
        apply h ⟨r, Nat.lt_succ_self r⟩
        intro heq
        exact hk (congrArg Fin.val heq).symm
      rw [hlast, r_add_zero hr]
      have hsub := ih (fun i => f i.castSucc) ⟨k.val, hklt⟩ (by
        intro i hi
        apply h i.castSucc
        intro heq
        apply hi
        exact Fin.ext (by simpa using congrArg Fin.val heq))
      have hcast : (⟨k.val, hklt⟩ : Fin r).castSucc = k := Fin.ext rfl
      rw [hcast] at hsub
      exact hsub

private theorem finSum_succ_first (hr : IsCommRing K z o add neg mul) {m : Nat} (f : Fin (m + 1) → K) :
    finSum z add (m + 1) f =
      add (f ⟨0, Nat.zero_lt_succ m⟩) (finSum z add m (fun i => f i.succ)) := by
  induction m with
  | zero =>
    change add z (f ⟨0, Nat.zero_lt_one⟩) = add (f ⟨0, Nat.zero_lt_one⟩) z
    rw [r_zero_add hr, r_add_zero hr]
  | succ k ih =>
    change add (finSum z add (k + 1) (fun i => f i.castSucc)) (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
      add (f ⟨0, Nat.zero_lt_succ (k + 1)⟩)
        (add (finSum z add k (fun i => f i.castSucc.succ)) (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩))
    rw [ih (fun i => f i.castSucc), r_add_assoc hr]
    rfl

private theorem finSum_rev (hr : IsCommRing K z o add neg mul) :
    ∀ (m : Nat) (f : Fin m → K),
      finSum z add m f =
        finSum z add m (fun i => f ⟨m - 1 - i.val, by omega⟩)
  | 0, _ => rfl
  | m + 1, f => by
    rw [finSum_succ_first hr (fun i => f ⟨m + 1 - 1 - i.val, by omega⟩)]
    change add (finSum z add m (fun i => f i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩) =
      add (f ⟨m, Nat.lt_succ_self m⟩)
        (finSum z add m (fun i => f ⟨m - (i.val + 1), by omega⟩))
    rw [r_add_comm hr]
    apply congrArg (add (f ⟨m, Nat.lt_succ_self m⟩))
    rw [finSum_rev hr m (fun i => f i.castSucc)]
    apply finSum_congr
    intro i
    apply congrArg f
    apply Fin.ext
    change m - 1 - i.val = m - (i.val + 1)
    omega

private theorem finSum_swap_tri (hr : IsCommRing K z o add neg mul) :
    ∀ (k : Nat) (F : Nat → Nat → K),
      finSum z add (k + 1) (fun j => finSum z add (j.val + 1) (fun r => F r.val (j.val - r.val))) =
        finSum z add (k + 1) (fun r => finSum z add (k - r.val + 1) (fun s => F r.val s.val))
  | 0, F => by
    change add z (add z (F 0 0)) = add z (add z (F 0 0))
    rfl
  | k + 1, F => by
    change add
        (finSum z add (k + 1) (fun j => finSum z add (j.val + 1) (fun r => F r.val (j.val - r.val))))
        (finSum z add (k + 2) (fun r => F r.val (k + 1 - r.val))) =
      add
        (finSum z add (k + 1) (fun r => finSum z add (k + 1 - r.val + 1) (fun s => F r.val s.val)))
        (finSum z add (k + 1 - (k + 1) + 1) (fun s => F (k + 1) s.val))
    rw [finSum_swap_tri hr k F]
    have hsplit : finSum z add (k + 2) (fun r => F r.val (k + 1 - r.val)) =
        add (finSum z add (k + 1) (fun r => F r.val (k + 1 - r.val))) (F (k + 1) 0) := by
      unfold finSum
      simp only [Nat.sub_self]
      rfl
    rw [hsplit, ← r_add_assoc hr, ← finSum_add hr]
    have hlast : F (k + 1) 0 = finSum z add (k + 1 - (k + 1) + 1) (fun s => F (k + 1) s.val) := by
      have h0 : k + 1 - (k + 1) + 1 = 1 := by omega
      rw [h0]
      change F (k + 1) 0 = add z (F (k + 1) 0)
      exact (r_zero_add hr _).symm
    rw [← hlast]
    apply congrArg (fun x => add x (F (k + 1) 0))
    apply finSum_congr
    intro r
    have hsub : k + 1 - r.val + 1 = (k - r.val + 1) + 1 := by have := r.isLt; omega
    rw [hsub]
    change add (finSum z add (k - r.val + 1) (fun s => F r.val s.val)) (F r.val (k + 1 - r.val)) =
      add (finSum z add (k - r.val + 1) (fun s => F r.val s.val)) (F r.val (k - r.val + 1))
    have heq : k + 1 - r.val = k - r.val + 1 := by have := r.isLt; omega
    rw [heq]

end RingBasics

section Part1JetRing

variable {K : Type} {z o : K} {add : K → K → K} {neg : K → K} {mul : K → K → K}

private theorem jetRing_isCommRing (hr : IsCommRing K z o add neg mul) (n : Nat) :
    IsCommRing (JetRing K n) (jetZero z n) (jetOne z o n)
      (jetAdd add) (jetNeg neg) (jetMul z add mul) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; funext i; exact r_add_assoc hr (a i) (b i) (c i)
  · intro a b; funext i; exact r_add_comm hr (a i) (b i)
  · intro a; funext i; exact r_zero_add hr (a i)
  · intro a; funext i; exact r_neg_add hr (a i)
  · intro a b c
    funext i
    unfold jetMul
    have hL : finSum z add (i.val + 1) (fun j =>
        mul (finSum z add (j.val + 1) (fun r =>
          mul (a ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.lt_of_lt_of_le j.isLt i.isLt)⟩)
              (b ⟨j.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le j.val r.val) (Nat.lt_of_lt_of_le j.isLt i.isLt)⟩)))
          (c ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩)) =
        finSum z add (i.val + 1) (fun j =>
          finSum z add (j.val + 1) (fun r =>
            mul (a ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.lt_of_lt_of_le j.isLt i.isLt)⟩)
              (mul (b ⟨j.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le j.val r.val) (Nat.lt_of_lt_of_le j.isLt i.isLt)⟩)
                (c ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩)))) := by
      apply finSum_congr
      intro j
      rw [finSum_mul_right hr]
      apply finSum_congr
      intro r
      exact r_mul_assoc hr _ _ _
    rw [hL]
    let F : Nat → Nat → K := fun r s =>
      if h : r + s ≤ i.val then
        mul (a ⟨r, by omega⟩)
          (mul (b ⟨s, by omega⟩) (c ⟨i.val - (r + s), by omega⟩))
      else z
    have hL2 : finSum z add (i.val + 1) (fun j =>
        finSum z add (j.val + 1) (fun r =>
          mul (a ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.lt_of_lt_of_le j.isLt i.isLt)⟩)
            (mul (b ⟨j.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le j.val r.val) (Nat.lt_of_lt_of_le j.isLt i.isLt)⟩)
              (c ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩)))) =
        finSum z add (i.val + 1) (fun j => finSum z add (j.val + 1) (fun r => F r.val (j.val - r.val))) := by
      apply finSum_congr
      intro j
      apply finSum_congr
      intro r
      have hcond : r.val + (j.val - r.val) ≤ i.val := by have := r.isLt; have := j.isLt; omega
      dsimp only [F]
      rw [dif_pos hcond]
      have hsub : i.val - (r.val + (j.val - r.val)) = i.val - j.val := by have := r.isLt; omega
      congr 2
      congr 1
      exact Fin.ext hsub.symm
    rw [hL2, finSum_swap_tri hr i.val F]
    apply finSum_congr
    intro r
    rw [finSum_mul_left hr]
    apply finSum_congr
    intro s
    have hcond : r.val + s.val ≤ i.val := by have := r.isLt; have := s.isLt; omega
    dsimp only [F]
    rw [dif_pos hcond]
    have hsub : i.val - (r.val + s.val) = i.val - r.val - s.val := by omega
    congr 2
    congr 1
    exact Fin.ext hsub
  · intro a b
    funext i
    unfold jetMul
    rw [finSum_rev hr (i.val + 1)]
    apply finSum_congr
    intro j
    rw [r_mul_comm hr]
    have h1 : i.val + 1 - 1 - j.val = i.val - j.val := by omega
    have h2 : i.val - (i.val + 1 - 1 - j.val) = j.val := by have := j.isLt; omega
    exact congrArg₂ mul (congrArg b (Fin.ext h2)) (congrArg a (Fin.ext h1))
  · intro a
    funext i
    unfold jetMul jetOne
    have h0 : (0 : Nat) < i.val + 1 := Nat.zero_lt_succ i.val
    rw [finSum_single hr _ ⟨0, h0⟩]
    · simp only [↓reduceIte, Nat.sub_zero]
      exact r_one_mul hr (a i)
    · intro j hj
      have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [hne, ↓reduceIte]
      exact r_zero_mul hr _
  · intro a b c
    funext i
    unfold jetMul jetAdd
    rw [← finSum_add hr]
    apply finSum_congr
    intro j
    exact r_left_distrib hr _ _ _

private theorem jetEval0_hom (hr : IsCommRing K z o add neg mul) (n : Nat) :
    IsRingHom (jetZero z (n + 1)) (jetOne z o (n + 1)) (jetAdd add) (jetMul z add mul)
      z o add mul (@jetEval0 K n) := by
  refine ⟨rfl, rfl, fun _ _ => rfl, ?_⟩
  intro f g
  change add z (mul (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩)) =
    mul (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩)
  exact r_zero_add hr _

private theorem jetConst_hom (hr : IsCommRing K z o add neg mul) (n : Nat) :
    IsRingHom z o add mul
      (jetZero z (n + 1)) (jetOne z o (n + 1)) (jetAdd add) (jetMul z add mul)
      (jetConst z n) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · funext i; unfold jetConst jetZero; by_cases h : i.val = 0 <;> simp [h]
  · intro a b
    funext i
    unfold jetConst jetAdd
    by_cases h : i.val = 0
    · simp [h]
    · simp [h, r_zero_add hr]
  · intro a b
    funext i
    unfold jetConst jetMul
    by_cases hi : i.val = 0
    · have hieq : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
      rw [hieq]
      change mul a b = add z (mul a b)
      exact (r_zero_add hr _).symm
    · simp only [hi, ↓reduceIte]
      symm
      apply finSum_zero hr
      intro j
      by_cases hj : j.val = 0
      · have hne : i.val - 0 ≠ 0 := by omega
        simp only [hj, ↓reduceIte, hne]
        exact r_mul_zero hr _
      · simp only [hj, ↓reduceIte]
        exact r_zero_mul hr _

private theorem jetTrunc_hom (n : Nat) :
    IsRingHom (jetZero z (n + 1)) (jetOne z o (n + 1)) (jetAdd add) (jetMul z add mul)
      (jetZero z n) (jetOne z o n) (jetAdd add) (jetMul z add mul) (@jetTrunc K n) := by
  refine ⟨rfl, rfl, fun _ _ => rfl, ?_⟩
  intro f g
  funext i
  rfl

private def jetInvStep (z : K) (add : K → K → K) (neg : K → K) (mul : K → K → K)
    {n : Nat} (f : JetRing K (n + 1)) (u : K) :
    (k : Nat) → (k < n + 1) → K
  | 0, _ => u
  | k + 1, hk =>
    neg (mul u (finSum z add (k + 1) (fun j =>
      mul (jetInvStep z add neg mul f u j.val (Nat.lt_trans j.isLt hk))
          (f ⟨k + 1 - j.val, by omega⟩))))

private theorem jet_unit_iff (hr : IsCommRing K z o add neg mul) (n : Nat)
    (f : JetRing K (n + 1)) :
    (∃ g : JetRing K (n + 1), jetMul z add mul f g = jetOne z o (n + 1)) ↔
    (∃ u : K, mul (jetEval0 f) u = o) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨jetEval0 g, ?_⟩
    have h0 := congrArg jetEval0 hg
    rw [(jetEval0_hom hr n).2.2.2 f g, (jetEval0_hom hr n).2.1] at h0
    exact h0
  · rintro ⟨u, hu⟩
    let g : JetRing K (n + 1) := fun i => jetInvStep z add neg mul f u i.val i.isLt
    refine ⟨g, ?_⟩
    rw [r_mul_comm (jetRing_isCommRing hr (n + 1)) f g]
    funext i
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      dsimp only [g, jetMul, jetOne]
      unfold finSum
      unfold finSum
      unfold jetInvStep
      simp only [Nat.sub_zero, ↓reduceIte]
      change add z (mul u (jetEval0 f)) = o
      rw [r_zero_add hr, r_mul_comm hr, hu]
    | succ k =>
      dsimp only [g, jetMul, jetOne]
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [hne, ↓reduceIte]
      unfold finSum
      simp only [Nat.sub_self]
      have hlast : jetInvStep z add neg mul f u (k + 1) hiv =
          neg (mul u (finSum z add (k + 1) (fun j =>
            mul (jetInvStep z add neg mul f u j.val (Nat.lt_trans j.isLt hiv))
                (f ⟨k + 1 - j.val, by omega⟩)))) := by
        rw [jetInvStep]
      rw [hlast]
      let S := finSum z add (k + 1) (fun j =>
        mul (jetInvStep z add neg mul f u j.val (Nat.lt_trans j.isLt hiv))
            (f ⟨k + 1 - j.val, by omega⟩))
      change add S (mul (neg (mul u S)) (jetEval0 f)) = z
      rw [r_neg_mul hr, r_mul_comm hr u S, r_mul_assoc hr S u (jetEval0 f),
        r_mul_comm hr u (jetEval0 f), hu, r_mul_one hr, r_add_neg hr]

end Part1JetRing

section Mat2Basics

variable {A : Type} {zA oA : A} {addA : A → A → A} {negA : A → A} {mulA : A → A → A}

private theorem matMul_assoc (hr : IsCommRing A zA oA addA negA mulA) (M N P : Mat2 A) :
    matMul addA mulA (matMul addA mulA M N) P = matMul addA mulA M (matMul addA mulA N P) := by
  rcases M with ⟨a1, b1, c1, d1⟩
  rcases N with ⟨a2, b2, c2, d2⟩
  rcases P with ⟨a3, b3, c3, d3⟩
  unfold matMul
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
  · rw [r_right_distrib hr, r_right_distrib hr, r_left_distrib hr, r_left_distrib hr,
      r_mul_assoc hr, r_mul_assoc hr, r_mul_assoc hr, r_mul_assoc hr, r_add_four hr]
  · rw [r_right_distrib hr, r_right_distrib hr, r_left_distrib hr, r_left_distrib hr,
      r_mul_assoc hr, r_mul_assoc hr, r_mul_assoc hr, r_mul_assoc hr, r_add_four hr]
  · rw [r_right_distrib hr, r_right_distrib hr, r_left_distrib hr, r_left_distrib hr,
      r_mul_assoc hr, r_mul_assoc hr, r_mul_assoc hr, r_mul_assoc hr, r_add_four hr]
  · rw [r_right_distrib hr, r_right_distrib hr, r_left_distrib hr, r_left_distrib hr,
      r_mul_assoc hr, r_mul_assoc hr, r_mul_assoc hr, r_mul_assoc hr, r_add_four hr]

private theorem matMul_one (hr : IsCommRing A zA oA addA negA mulA) (M : Mat2 A) :
    matMul addA mulA M (matOne zA oA) = M := by
  rcases M with ⟨a, b, c, d⟩
  unfold matMul matOne
  simp only [r_mul_one hr, r_mul_zero hr, r_add_zero hr, r_zero_add hr]; rfl

private theorem one_matMul (hr : IsCommRing A zA oA addA negA mulA) (M : Mat2 A) :
    matMul addA mulA (matOne zA oA) M = M := by
  rcases M with ⟨a, b, c, d⟩
  unfold matMul matOne
  simp only [r_one_mul hr, r_zero_mul hr, r_add_zero hr, r_zero_add hr]; rfl

private theorem matMul_inv (hr : IsCommRing A zA oA addA negA mulA) (M : Mat2 A)
    (hM : IsSL2 oA addA negA mulA M) :
    matMul addA mulA M (matInv negA M) = matOne zA oA := by
  rcases M with ⟨a, b, c, d⟩
  unfold IsSL2 matDet at hM
  unfold matMul matInv matOne
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
  · rw [r_mul_neg hr]; exact hM
  · rw [r_mul_neg hr, r_mul_comm hr b a, r_neg_add hr]
  · rw [r_mul_neg hr, r_mul_comm hr d c, r_add_neg hr]
  · rw [r_mul_neg hr, r_add_comm hr, r_mul_comm hr d a, r_mul_comm hr c b]; exact hM

private theorem inv_matMul (hr : IsCommRing A zA oA addA negA mulA) (M : Mat2 A)
    (hM : IsSL2 oA addA negA mulA M) :
    matMul addA mulA (matInv negA M) M = matOne zA oA := by
  rcases M with ⟨a, b, c, d⟩
  unfold IsSL2 matDet at hM
  unfold matMul matInv matOne
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
  · rw [r_neg_mul hr, r_mul_comm hr d a]; exact hM
  · rw [r_neg_mul hr, r_mul_comm hr d b, r_add_neg hr]
  · rw [r_neg_mul hr, r_mul_comm hr c a, r_neg_add hr]
  · rw [r_neg_mul hr, r_add_comm hr, r_mul_comm hr c b]; exact hM

private theorem matDet_mul (hr : IsCommRing A zA oA addA negA mulA) (M N : Mat2 A) :
    matDet addA negA mulA (matMul addA mulA M N) =
      mulA (matDet addA negA mulA M) (matDet addA negA mulA N) := by
  rcases M with ⟨a, b, c, d⟩
  rcases N with ⟨e, f, g, h⟩
  unfold matDet matMul
  dsimp only
  have h1 : mulA (addA (mulA a e) (mulA b g)) (addA (mulA c f) (mulA d h)) =
      addA (addA (mulA (mulA a e) (mulA c f)) (mulA (mulA a e) (mulA d h)))
           (addA (mulA (mulA b g) (mulA c f)) (mulA (mulA b g) (mulA d h))) := by
    rw [r_right_distrib hr, r_left_distrib hr, r_left_distrib hr]
  have h2 : mulA (addA (mulA a f) (mulA b h)) (addA (mulA c e) (mulA d g)) =
      addA (addA (mulA (mulA a f) (mulA c e)) (mulA (mulA a f) (mulA d g)))
           (addA (mulA (mulA b h) (mulA c e)) (mulA (mulA b h) (mulA d g))) := by
    rw [r_right_distrib hr, r_left_distrib hr, r_left_distrib hr]
  have heq1 : mulA (mulA a e) (mulA c f) = mulA (mulA a f) (mulA c e) := by
    rw [r_mul_assoc hr, r_mul_assoc hr, r_mul_comm hr e, r_mul_assoc hr c f e,
      r_mul_comm hr f e, ← r_mul_assoc hr c e f, r_mul_comm hr (mulA c e) f]
  have heq2 : mulA (mulA b g) (mulA d h) = mulA (mulA b h) (mulA d g) := by
    rw [r_mul_assoc hr, r_mul_assoc hr, r_mul_comm hr g, r_mul_assoc hr d h g,
      r_mul_comm hr h g, ← r_mul_assoc hr d g h, r_mul_comm hr (mulA d g) h]
  have heq3 : mulA (mulA a e) (mulA d h) = mulA (mulA a d) (mulA e h) := by
    rw [r_mul_assoc hr, r_mul_assoc hr, ← r_mul_assoc hr e d h, r_mul_comm hr e d, r_mul_assoc hr]
  have heq4 : mulA (mulA b g) (mulA c f) = mulA (mulA b c) (mulA f g) := by
    rw [r_mul_assoc hr, r_mul_assoc hr, ← r_mul_assoc hr g c f, r_mul_comm hr g c,
      r_mul_assoc hr c g f, r_mul_comm hr g f]
  have heq5 : mulA (mulA a f) (mulA d g) = mulA (mulA a d) (mulA f g) := by
    rw [r_mul_assoc hr, r_mul_assoc hr, ← r_mul_assoc hr f d g, r_mul_comm hr f d, r_mul_assoc hr]
  have heq6 : mulA (mulA b h) (mulA c e) = mulA (mulA b c) (mulA e h) := by
    rw [r_mul_assoc hr, r_mul_assoc hr, ← r_mul_assoc hr h c e, r_mul_comm hr h c,
      r_mul_assoc hr c h e, r_mul_comm hr h e]
  rw [h1, h2, heq1, heq2, heq3, heq4, heq5, heq6]
  let p1 := mulA (mulA a f) (mulA c e)
  let p2 := mulA (mulA b h) (mulA d g)
  let q1 := mulA (mulA a d) (mulA e h)
  let q2 := mulA (mulA b c) (mulA f g)
  let q3 := mulA (mulA a d) (mulA f g)
  let q4 := mulA (mulA b c) (mulA e h)
  have hL : addA (addA (addA p1 q1) (addA q2 p2)) (negA (addA (addA p1 q3) (addA q4 p2))) =
      addA (addA q1 q2) (addA (negA q3) (negA q4)) := by
    rw [r_neg_add_distrib hr, r_neg_add_distrib hr, r_neg_add_distrib hr]
    rw [r_add_four hr (addA p1 q1) (addA q2 p2) (addA (negA p1) (negA q3)) (addA (negA q4) (negA p2))]
    rw [r_add_four hr p1 q1 (negA p1) (negA q3), r_add_neg hr, r_zero_add hr]
    rw [r_add_four hr q2 p2 (negA q4) (negA p2), r_add_neg hr, r_add_zero hr]
    rw [r_add_four hr q1 (negA q3) q2 (negA q4)]
  rw [hL]
  have hR : mulA (addA (mulA a d) (negA (mulA b c))) (addA (mulA e h) (negA (mulA f g))) =
      addA (addA q1 q2) (addA (negA q3) (negA q4)) := by
    rw [r_right_distrib hr, r_left_distrib hr, r_left_distrib hr,
      r_mul_neg hr, r_neg_mul hr, r_neg_mul hr, r_mul_neg hr, r_neg_neg hr]
    rw [r_add_four hr q1 (negA q3) (negA q4) q2]
    rw [r_add_comm hr (negA q3) q2, r_add_four hr q1 (negA q4) q2 (negA q3),
      r_add_comm hr (negA q4) (negA q3)]
  rw [hR]

private theorem matDet_inv (hr : IsCommRing A zA oA addA negA mulA) (M : Mat2 A) :
    matDet addA negA mulA (matInv negA M) = matDet addA negA mulA M := by
  rcases M with ⟨a, b, c, d⟩
  unfold matDet matInv
  dsimp only
  rw [r_mul_comm hr d a, r_neg_mul hr, r_mul_neg hr, r_neg_neg hr]

private theorem isSL2_mul (hr : IsCommRing A zA oA addA negA mulA) {M N : Mat2 A}
    (hM : IsSL2 oA addA negA mulA M) (hN : IsSL2 oA addA negA mulA N) :
    IsSL2 oA addA negA mulA (matMul addA mulA M N) := by
  unfold IsSL2 at *
  rw [matDet_mul hr, hM, hN, r_one_mul hr]

private theorem isSL2_inv (hr : IsCommRing A zA oA addA negA mulA) {M : Mat2 A}
    (hM : IsSL2 oA addA negA mulA M) :
    IsSL2 oA addA negA mulA (matInv negA M) := by
  unfold IsSL2 at *
  rw [matDet_inv hr]
  exact hM

private theorem hom_neg {B : Type} {zB oB : B} {addB : B → B → B} {negB : B → B} {mulB : B → B → B}
    (hrA : IsCommRing A zA oA addA negA mulA) (hrB : IsCommRing B zB oB addB negB mulB)
    {φ : A → B} (hφ : IsRingHom zA oA addA mulA zB oB addB mulB φ) (a : A) :
    φ (negA a) = negB (φ a) := by
  apply r_neg_unique hrB
  rw [← hφ.2.2.1, r_add_neg hrA, hφ.1]

private theorem matMap_mul {B : Type} {zB oB : B} {addB : B → B → B} {mulB : B → B → B}
    {φ : A → B} (hφ : IsRingHom zA oA addA mulA zB oB addB mulB φ) (M N : Mat2 A) :
    matMap φ (matMul addA mulA M N) = matMul addB mulB (matMap φ M) (matMap φ N) := by
  rcases M with ⟨a1, b1, c1, d1⟩
  rcases N with ⟨a2, b2, c2, d2⟩
  unfold matMap matMul
  simp only [hφ.2.2.1, hφ.2.2.2]; rfl

private theorem matMap_one {B : Type} {zB oB : B} {addB : B → B → B} {mulB : B → B → B}
    {φ : A → B} (hφ : IsRingHom zA oA addA mulA zB oB addB mulB φ) :
    matMap φ (matOne zA oA) = matOne zB oB := by
  unfold matMap matOne
  simp only [hφ.1, hφ.2.1]; rfl

private theorem matMap_inv {B : Type} {zB oB : B} {addB : B → B → B} {negB : B → B} {mulB : B → B → B}
    (hrA : IsCommRing A zA oA addA negA mulA) (hrB : IsCommRing B zB oB addB negB mulB)
    {φ : A → B} (hφ : IsRingHom zA oA addA mulA zB oB addB mulB φ) (M : Mat2 A) :
    matMap φ (matInv negA M) = matInv negB (matMap φ M) := by
  rcases M with ⟨a, b, c, d⟩
  unfold matMap matInv
  simp only [hom_neg hrA hrB hφ]; rfl

private theorem matMap_isSL2 {B : Type} {zB oB : B} {addB : B → B → B} {negB : B → B} {mulB : B → B → B}
    (hrA : IsCommRing A zA oA addA negA mulA) (hrB : IsCommRing B zB oB addB negB mulB)
    {φ : A → B} (hφ : IsRingHom zA oA addA mulA zB oB addB mulB φ) {M : Mat2 A}
    (hM : IsSL2 oA addA negA mulA M) :
    IsSL2 oB addB negB mulB (matMap φ M) := by
  rcases M with ⟨a, b, c, d⟩
  unfold IsSL2 matDet matMap at *
  have h1 := congrArg φ hM
  rw [hφ.2.2.1, hom_neg hrA hrB hφ, hφ.2.2.2, hφ.2.2.2, hφ.2.1] at h1
  exact h1

private theorem inElemSL2_mul (hr : IsCommRing A zA oA addA negA mulA) {M N : Mat2 A}
    (hM : InElemSL2 zA oA addA mulA M) (hN : InElemSL2 zA oA addA mulA N) :
    InElemSL2 zA oA addA mulA (matMul addA mulA M N) := by
  induction hM with
  | one =>
    rw [one_matMul hr]
    exact hN
  | mulPos r X _ ih =>
    rw [matMul_assoc hr]
    exact InElemSL2.mulPos r _ ih
  | mulNeg r X _ ih =>
    rw [matMul_assoc hr]
    exact InElemSL2.mulNeg r _ ih

private theorem inElemSL2_pos (hr : IsCommRing A zA oA addA negA mulA) (r : A) :
    InElemSL2 zA oA addA mulA (elemPos zA oA r) := by
  rw [← matMul_one hr (elemPos zA oA r)]
  exact InElemSL2.mulPos r _ InElemSL2.one

private theorem elem_of_unit_a (hr : IsCommRing A zA oA addA negA mulA)
    (M : Mat2 A) (hM : IsSL2 oA addA negA mulA M) (aInv : A) (ha : mulA M.1 aInv = oA) :
    InElemSL2 zA oA addA mulA M := by
  rcases M with ⟨a, b, c, d⟩
  dsimp only at ha
  have hwa1 : matMul addA mulA (elemNeg zA oA (negA aInv)) (elemPos zA oA a) =
      (oA, a, negA aInv, addA (mulA (negA aInv) a) oA) := by
    unfold elemNeg elemPos matMul
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
    · rw [r_one_mul hr, r_zero_mul hr, r_add_zero hr]
    · rw [r_one_mul hr, r_zero_mul hr, r_add_zero hr]
    · rw [r_mul_one hr, r_mul_zero hr, r_add_zero hr]
    · rw [r_one_mul hr]
  have hwa1' : addA (mulA (negA aInv) a) oA = zA := by
    rw [r_neg_mul hr, r_mul_comm hr aInv a, ha, r_neg_add hr]
  rw [hwa1'] at hwa1
  have hwa : matMul addA mulA (elemPos zA oA a)
      (matMul addA mulA (elemNeg zA oA (negA aInv)) (elemPos zA oA a)) =
      (zA, a, negA aInv, zA) := by
    rw [hwa1]
    unfold elemPos matMul
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
    · rw [r_one_mul hr, r_mul_neg hr, ha, r_add_neg hr]
    · rw [r_one_mul hr, r_mul_zero hr, r_add_zero hr]
    · rw [r_zero_mul hr, r_one_mul hr, r_zero_add hr]
    · rw [r_zero_mul hr, r_one_mul hr, r_zero_add hr]
  have hw1_step : matMul addA mulA (elemNeg zA oA oA) (elemPos zA oA (negA oA)) =
      (oA, negA oA, oA, zA) := by
    unfold elemNeg elemPos matMul
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
    · rw [r_one_mul hr, r_zero_mul hr, r_add_zero hr]
    · rw [r_one_mul hr, r_zero_mul hr, r_add_zero hr]
    · rw [r_mul_one hr, r_mul_zero hr, r_add_zero hr]
    · rw [r_one_mul hr, r_one_mul hr, r_neg_add hr]
  have hw1 : matMul addA mulA (elemPos zA oA (negA oA))
      (matMul addA mulA (elemNeg zA oA oA) (elemPos zA oA (negA oA))) =
      (zA, negA oA, oA, zA) := by
    rw [hw1_step]
    unfold elemPos matMul
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
    · rw [r_one_mul hr, r_mul_one hr, r_add_neg hr]
    · rw [r_one_mul hr, r_mul_zero hr, r_add_zero hr]
    · rw [r_zero_mul hr, r_one_mul hr, r_zero_add hr]
    · rw [r_zero_mul hr, r_one_mul hr, r_zero_add hr]
  have hdiag_eq : matMul addA mulA (zA, a, negA aInv, zA) (zA, negA oA, oA, zA) =
      (a, zA, zA, aInv) := by
    unfold matMul
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
    · rw [r_zero_mul hr, r_mul_one hr, r_zero_add hr]
    · rw [r_zero_mul hr, r_mul_zero hr, r_add_zero hr]
    · rw [r_mul_zero hr, r_zero_mul hr, r_add_zero hr]
    · rw [r_neg_mul hr, r_mul_neg hr, r_neg_neg hr, r_mul_one hr, r_zero_mul hr, r_add_zero hr]
  have hwa_in : InElemSL2 zA oA addA mulA (zA, a, negA aInv, zA) := by
    rw [← hwa]
    exact InElemSL2.mulPos _ _ (InElemSL2.mulNeg _ _ (inElemSL2_pos hr a))
  have hw1_in : InElemSL2 zA oA addA mulA (zA, negA oA, oA, zA) := by
    rw [← hw1]
    exact InElemSL2.mulPos _ _ (InElemSL2.mulNeg _ _ (inElemSL2_pos hr (negA oA)))
  have hdiag_in : InElemSL2 zA oA addA mulA (a, zA, zA, aInv) := by
    rw [← hdiag_eq]
    exact inElemSL2_mul hr hwa_in hw1_in
  have hM_step : matMul addA mulA (a, zA, zA, aInv) (elemPos zA oA (mulA aInv b)) =
      (a, b, zA, aInv) := by
    unfold elemPos matMul
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
    · rw [r_mul_one hr, r_zero_mul hr, r_add_zero hr]
    · rw [← r_mul_assoc hr, ha, r_one_mul hr, r_zero_mul hr, r_add_zero hr]
    · rw [r_zero_mul hr, r_mul_zero hr, r_add_zero hr]
    · rw [r_zero_mul hr, r_mul_one hr, r_zero_add hr]
  have hM_eq : matMul addA mulA (elemNeg zA oA (mulA c aInv))
      (matMul addA mulA (a, zA, zA, aInv) (elemPos zA oA (mulA aInv b))) = (a, b, c, d) := by
    rw [hM_step]
    unfold elemNeg matMul
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
    · rw [r_one_mul hr, r_zero_mul hr, r_add_zero hr]
    · rw [r_one_mul hr, r_zero_mul hr, r_add_zero hr]
    · rw [r_mul_assoc hr, r_mul_comm hr aInv a, ha, r_mul_one hr, r_one_mul hr, r_add_zero hr]
    · rw [r_one_mul hr]
      unfold IsSL2 matDet at hM
      dsimp only at hM
      have hbc : addA (mulA b c) oA = mulA a d := by
        rw [← hM, r_add_comm hr (mulA b c), r_add_assoc hr, r_neg_add hr, r_add_zero hr]
      have hstep : addA (mulA (mulA c aInv) b) aInv = mulA aInv (addA (mulA b c) oA) := by
        rw [r_left_distrib hr, r_mul_one hr]
        apply congrArg (fun x => addA x aInv)
        rw [r_mul_comm hr c aInv, r_mul_assoc hr, r_mul_comm hr c b]
      rw [hstep, hbc, ← r_mul_assoc hr, r_mul_comm hr aInv a, ha, r_one_mul hr]
  rw [← hM_eq]
  exact InElemSL2.mulNeg _ _ (inElemSL2_mul hr hdiag_in (inElemSL2_pos hr (mulA aInv b)))

end Mat2Basics

section Part2And3And4

variable {K : Type} {z o : K} {add : K → K → K} {neg : K → K} {mul : K → K → K}

private theorem part2_levi (hr : IsCommRing K z o add neg mul) (n : Nat)
    (M : Mat2 (JetRing K (n + 1)))
    (hM : IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) M) :
    ∃ g : Mat2 K, ∃ u : Mat2 (JetRing K (n + 1)),
      IsSL2 o add neg mul g ∧
      IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) u ∧
      matMap jetEval0 u = matOne z o ∧
      M = matMul (jetAdd add) (jetMul z add mul) (matMap (jetConst z n) g) u ∧
      (∀ g' u',
        IsSL2 o add neg mul g' →
        IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) u' →
        matMap jetEval0 u' = matOne z o →
        M = matMul (jetAdd add) (jetMul z add mul) (matMap (jetConst z n) g') u' →
        g' = g ∧ u' = u) := by
  have hR := jetRing_isCommRing hr (n + 1)
  have hev := jetEval0_hom hr n
  have hco := jetConst_hom hr n
  let g := matMap (@jetEval0 K n) M
  have hg : IsSL2 o add neg mul g := matMap_isSL2 hR hr hev hM
  let gc := matMap (jetConst z n) g
  have hgc : IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) gc :=
    matMap_isSL2 hr hR hco hg
  let u := matMul (jetAdd add) (jetMul z add mul) (matInv (jetNeg neg) gc) M
  have hu : IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) u :=
    isSL2_mul hR (isSL2_inv hR hgc) hM
  have hev_const : ∀ X : Mat2 K, matMap (@jetEval0 K n) (matMap (jetConst z n) X) = X := by
    rintro ⟨a, b, c, d⟩; rfl
  have hu0 : matMap (@jetEval0 K n) u = matOne z o := by
    dsimp only [u]
    rw [matMap_mul hev, matMap_inv hR hr hev, hev_const g]
    exact inv_matMul hr g hg
  have hfac : M = matMul (jetAdd add) (jetMul z add mul) gc u := by
    dsimp only [u]
    rw [← matMul_assoc hR, matMul_inv hR gc hgc, one_matMul hR]
  refine ⟨g, u, hg, hu, hu0, hfac, ?_⟩
  intro g' u' _ _ hu'0 hM'
  have hg' : g' = g := by
    have h0 := congrArg (matMap (@jetEval0 K n)) hM'
    rw [matMap_mul hev, hev_const g', hu'0, matMul_one hr] at h0
    exact h0.symm
  refine ⟨hg', ?_⟩
  subst hg'
  have hmul := congrArg (matMul (jetAdd add) (jetMul z add mul) (matInv (jetNeg neg) gc)) hM'
  rw [← matMul_assoc hR, inv_matMul hR gc hgc, one_matMul hR] at hmul
  exact hmul.symm

private theorem part2_normal (hr : IsCommRing K z o add neg mul) (n : Nat)
    (M u : Mat2 (JetRing K (n + 1)))
    (hM : IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) M)
    (hu : IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) u)
    (hu0 : matMap jetEval0 u = matOne z o) :
    let conj := matMul (jetAdd add) (jetMul z add mul)
      (matMul (jetAdd add) (jetMul z add mul) M u) (matInv (jetNeg neg) M)
    IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) conj ∧
    matMap jetEval0 conj = matOne z o := by
  have hR := jetRing_isCommRing hr (n + 1)
  have hev := jetEval0_hom hr n
  constructor
  · exact isSL2_mul hR (isSL2_mul hR hM hu) (isSL2_inv hR hM)
  · rw [matMap_mul hev, matMap_mul hev, matMap_inv hR hr hev, hu0, matMul_one hr]
    exact matMul_inv hr (matMap jetEval0 M) (matMap_isSL2 hR hr hev hM)

private theorem part2_elem_gen (hf : IsField K z o add neg mul) (n : Nat)
    (M : Mat2 (JetRing K (n + 1)))
    (hM : IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) M) :
    InElemSL2 (jetZero z (n + 1)) (jetOne z o (n + 1))
      (jetAdd add) (jetMul z add mul) M := by
  have hr := hf.1
  have hR := jetRing_isCommRing hr (n + 1)
  have hev := jetEval0_hom hr n
  rcases hf.2.2 (jetEval0 M.1) with ha0 | ⟨u, hu⟩
  · have hM0 : IsSL2 o add neg mul (matMap (@jetEval0 K n) M) := matMap_isSL2 hR hr hev hM
    unfold IsSL2 matDet matMap at hM0
    dsimp only at hM0
    rw [ha0, r_zero_mul hr, r_zero_add hr] at hM0
    rcases hf.2.2 (jetEval0 M.2.2.1) with hc0 | ⟨v, hv⟩
    · rw [hc0, r_mul_zero hr, r_neg_zero hr] at hM0
      exact absurd hM0.symm hf.2.1
    · let E1 := elemPos (jetZero z (n + 1)) (jetOne z o (n + 1)) (jetOne z o (n + 1))
      let Eneg := elemPos (jetZero z (n + 1)) (jetOne z o (n + 1)) (jetNeg neg (jetOne z o (n + 1)))
      let M' := matMul (jetAdd add) (jetMul z add mul) E1 M
      have hE1 : IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) E1 := by
        unfold IsSL2 matDet E1 elemPos
        rw [r_one_mul hR, r_mul_zero hR, r_neg_zero hR, r_add_zero hR]
      have hM' : IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) M' :=
        isSL2_mul hR hE1 hM
      have hM'a0 : jetEval0 M'.1 = jetEval0 M.2.2.1 := by
        change add (jetEval0 (jetMul z add mul (jetOne z o (n + 1)) M.1))
          (jetEval0 (jetMul z add mul (jetOne z o (n + 1)) M.2.2.1)) = jetEval0 M.2.2.1
        rw [r_one_mul hR, r_one_mul hR, ha0, r_zero_add hr]
      have hunit : ∃ aInv : JetRing K (n + 1),
          jetMul z add mul M'.1 aInv = jetOne z o (n + 1) := by
        rw [jet_unit_iff hr n M'.1, hM'a0]
        exact ⟨v, hv⟩
      rcases hunit with ⟨aInv, haInv⟩
      have hM'_in : InElemSL2 (jetZero z (n + 1)) (jetOne z o (n + 1))
          (jetAdd add) (jetMul z add mul) M' :=
        elem_of_unit_a hR M' hM' aInv haInv
      have hback : matMul (jetAdd add) (jetMul z add mul) Eneg M' = M := by
        dsimp only [M']
        rw [← matMul_assoc hR]
        have hcancel : matMul (jetAdd add) (jetMul z add mul) Eneg E1 =
            matOne (jetZero z (n + 1)) (jetOne z o (n + 1)) := by
          unfold Eneg E1 elemPos matMul matOne
          dsimp only
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
          · rw [r_one_mul hR, r_mul_zero hR, r_add_zero hR]
          · rw [r_one_mul hR, r_mul_one hR, r_add_neg hR]
          · rw [r_zero_mul hR, r_one_mul hR, r_zero_add hR]
          · rw [r_zero_mul hR, r_one_mul hR, r_zero_add hR]
        rw [hcancel, one_matMul hR]
      rw [← hback]
      exact InElemSL2.mulPos _ _ hM'_in
  · have hunit : ∃ aInv : JetRing K (n + 1),
        jetMul z add mul M.1 aInv = jetOne z o (n + 1) := by
      rw [jet_unit_iff hr n M.1]
      exact ⟨u, hu⟩
    rcases hunit with ⟨aInv, haInv⟩
    exact elem_of_unit_a hR M hM aInv haInv

private theorem jetMul_term_term (hr : IsCommRing K z o add neg mul) (m : Nat) (hm : 1 ≤ m)
    (a b : K) :
    jetMul z add mul (jetTerm z m a) (jetTerm z m b) = jetZero z (m + 1) := by
  funext i
  unfold jetMul jetTerm jetZero
  apply finSum_zero hr
  intro j
  by_cases hj : j.val = m
  · have hne : i.val - m ≠ m := by have := i.isLt; omega
    simp only [hj, ↓reduceIte, hne]
    exact r_mul_zero hr _
  · simp only [hj, ↓reduceIte]
    exact r_zero_mul hr _

private theorem jetMul_const_term (hr : IsCommRing K z o add neg mul) (m : Nat) (c a : K) :
    jetMul z add mul (jetConst z m c) (jetTerm z m a) = jetTerm z m (mul c a) := by
  funext i
  unfold jetMul jetConst jetTerm
  have h0 : (0 : Nat) < i.val + 1 := Nat.zero_lt_succ i.val
  rw [finSum_single hr _ ⟨0, h0⟩]
  · simp only [↓reduceIte, Nat.sub_zero]
    by_cases hi : i.val = m
    · simp [hi]
    · simp [hi, r_mul_zero hr]
  · intro j hj
    have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [hne, ↓reduceIte]
    exact r_zero_mul hr _

private theorem jetAdd_term_term (hr : IsCommRing K z o add neg mul) (m : Nat) (a b : K) :
    jetAdd add (jetTerm z m a) (jetTerm z m b) = jetTerm z m (add a b) := by
  funext i
  unfold jetAdd jetTerm
  by_cases hi : i.val = m
  · simp [hi]
  · simp [hi, r_zero_add hr]

private theorem part3_congruence (hr : IsCommRing K z o add neg mul) (m : Nat) (hm : 1 ≤ m) :
    (∀ X : Mat2 K,
      IsSL2 (jetOne z o (m + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul)
        (jetShift z o add m X) ↔ matTrace add X = z) ∧
    (∀ X Y : Mat2 K,
      matMul (jetAdd add) (jetMul z add mul) (jetShift z o add m X) (jetShift z o add m Y) =
        jetShift z o add m (matAdd add X Y)) ∧
    (∀ M : Mat2 (JetRing K (m + 1)),
      IsSL2 (jetOne z o (m + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) M →
      matMap jetTrunc M = matOne (jetZero z m) (jetOne z o m) →
      ∃ X : Mat2 K, matTrace add X = z ∧ M = jetShift z o add m X ∧
        ∀ Y : Mat2 K, M = jetShift z o add m Y → Y = X) ∧
    (∀ (g X : Mat2 K),
      IsSL2 o add neg mul g →
      matMul (jetAdd add) (jetMul z add mul)
        (matMul (jetAdd add) (jetMul z add mul) (matMap (jetConst z m) g) (jetShift z o add m X))
        (matMap (jetConst z m) (matInv neg g)) =
        jetShift z o add m (matMul add mul (matMul add mul g X) (matInv neg g))) := by
  have hR := jetRing_isCommRing hr (m + 1)
  have hco := jetConst_hom hr m
  have hdet : ∀ X : Mat2 K,
      IsSL2 (jetOne z o (m + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul)
        (jetShift z o add m X) ↔ matTrace add X = z := by
    intro X
    rcases X with ⟨a, b, c, d⟩
    unfold IsSL2 matDet jetShift matTrace
    dsimp only
    have hd : jetAdd add
        (jetMul z add mul (jetAdd add (jetOne z o (m + 1)) (jetTerm z m a))
          (jetAdd add (jetOne z o (m + 1)) (jetTerm z m d)))
        (jetNeg neg (jetMul z add mul (jetTerm z m b) (jetTerm z m c))) =
        jetAdd add (jetOne z o (m + 1)) (jetTerm z m (add a d)) := by
      rw [jetMul_term_term hr m hm b c, r_neg_zero hR, r_add_zero hR,
        r_right_distrib hR, r_left_distrib hR, r_left_distrib hR,
        r_one_mul hR, r_one_mul hR, r_mul_one hR, jetMul_term_term hr m hm a d, r_add_zero hR,
        r_add_assoc hR, r_add_comm hR (jetTerm z m d), jetAdd_term_term hr m a d]
    rw [hd]
    constructor
    · intro heq
      have hmval := congrFun heq ⟨m, Nat.lt_succ_self m⟩
      unfold jetAdd jetOne jetTerm at hmval
      have hmne : m ≠ 0 := by omega
      simp only [hmne, ↓reduceIte, r_zero_add hr] at hmval
      exact hmval
    · intro htr
      rw [htr]
      funext i
      unfold jetAdd jetTerm
      by_cases hi : i.val = m
      · simp [hi, r_add_zero hr]
      · simp [hi, r_add_zero hr]
  refine ⟨hdet, ?_, ?_, ?_⟩
  · intro X Y
    rcases X with ⟨a1, b1, c1, d1⟩
    rcases Y with ⟨a2, b2, c2, d2⟩
    unfold jetShift matMul matAdd
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
    · rw [jetMul_term_term hr m hm b1 c2, r_add_zero hR,
        r_right_distrib hR, r_left_distrib hR, r_left_distrib hR,
        r_one_mul hR, r_one_mul hR, r_mul_one hR, jetMul_term_term hr m hm a1 a2, r_add_zero hR,
        r_add_assoc hR, r_add_comm hR (jetTerm z m a2), jetAdd_term_term hr m a1 a2]
    · rw [r_right_distrib hR, r_left_distrib hR, r_one_mul hR, r_mul_one hR,
        jetMul_term_term hr m hm a1 b2, jetMul_term_term hr m hm b1 d2,
        r_add_zero hR, r_add_zero hR, r_add_comm hR (jetTerm z m b2),
        jetAdd_term_term hr m b1 b2]
    · rw [r_right_distrib hR, r_left_distrib hR, r_one_mul hR, r_mul_one hR,
        jetMul_term_term hr m hm c1 a2, jetMul_term_term hr m hm d1 c2,
        r_add_zero hR, r_add_zero hR, jetAdd_term_term hr m c1 c2]
    · rw [jetMul_term_term hr m hm c1 b2, r_zero_add hR,
        r_right_distrib hR, r_left_distrib hR, r_left_distrib hR,
        r_one_mul hR, r_one_mul hR, r_mul_one hR, jetMul_term_term hr m hm d1 d2, r_add_zero hR,
        r_add_assoc hR, r_add_comm hR (jetTerm z m d2), jetAdd_term_term hr m d1 d2]
  · intro M hM htr
    rcases M with ⟨fa, fb, fc, fd⟩
    let X : Mat2 K := (fa ⟨m, Nat.lt_succ_self m⟩, fb ⟨m, Nat.lt_succ_self m⟩,
                       fc ⟨m, Nat.lt_succ_self m⟩, fd ⟨m, Nat.lt_succ_self m⟩)
    have htr1 : jetTrunc fa = jetOne z o m := congrArg Prod.fst htr
    have htr2 : jetTrunc fb = jetZero z m := congrArg (fun p => p.2.1) htr
    have htr3 : jetTrunc fc = jetZero z m := congrArg (fun p => p.2.2.1) htr
    have htr4 : jetTrunc fd = jetOne z o m := congrArg (fun p => p.2.2.2) htr
    have hmne : m ≠ 0 := by omega
    have hMeq : (fa, fb, fc, fd) = jetShift z o add m X := by
      unfold jetShift
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
      · funext i
        unfold jetAdd jetOne jetTerm
        by_cases hi : i.val = m
        · have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
          rw [hieq]; simp [hmne, r_zero_add hr, X]
        · have hilt : i.val < m := by have := i.isLt; omega
          have hti := congrFun htr1 ⟨i.val, hilt⟩
          unfold jetTrunc jetOne at hti
          have hcast : (⟨i.val, hilt⟩ : Fin m).castSucc = i := Fin.ext rfl
          rw [hcast] at hti
          simp only [hi, ↓reduceIte, r_add_zero hr]
          exact hti
      · funext i
        unfold jetTerm
        by_cases hi : i.val = m
        · have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
          rw [hieq]; simp [X]
        · have hilt : i.val < m := by have := i.isLt; omega
          have hti := congrFun htr2 ⟨i.val, hilt⟩
          unfold jetTrunc jetZero at hti
          have hcast : (⟨i.val, hilt⟩ : Fin m).castSucc = i := Fin.ext rfl
          rw [hcast] at hti
          simp only [hi, ↓reduceIte]
          exact hti
      · funext i
        unfold jetTerm
        by_cases hi : i.val = m
        · have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
          rw [hieq]; simp [X]
        · have hilt : i.val < m := by have := i.isLt; omega
          have hti := congrFun htr3 ⟨i.val, hilt⟩
          unfold jetTrunc jetZero at hti
          have hcast : (⟨i.val, hilt⟩ : Fin m).castSucc = i := Fin.ext rfl
          rw [hcast] at hti
          simp only [hi, ↓reduceIte]
          exact hti
      · funext i
        unfold jetAdd jetOne jetTerm
        by_cases hi : i.val = m
        · have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
          rw [hieq]; simp [hmne, r_zero_add hr, X]
        · have hilt : i.val < m := by have := i.isLt; omega
          have hti := congrFun htr4 ⟨i.val, hilt⟩
          unfold jetTrunc jetOne at hti
          have hcast : (⟨i.val, hilt⟩ : Fin m).castSucc = i := Fin.ext rfl
          rw [hcast] at hti
          simp only [hi, ↓reduceIte, r_add_zero hr]
          exact hti
    have hXtr : matTrace add X = z := by
      rw [← hdet X, ← hMeq]
      exact hM
    refine ⟨X, hXtr, hMeq, ?_⟩
    intro Y hY
    have hXY : jetShift z o add m Y = jetShift z o add m X := hY.symm.trans hMeq
    rcases Y with ⟨ya, yb, yc, yd⟩
    have h1 := congrFun (congrArg Prod.fst hXY) ⟨m, Nat.lt_succ_self m⟩
    have h2 := congrFun (congrArg (fun p => p.2.1) hXY) ⟨m, Nat.lt_succ_self m⟩
    have h3 := congrFun (congrArg (fun p => p.2.2.1) hXY) ⟨m, Nat.lt_succ_self m⟩
    have h4 := congrFun (congrArg (fun p => p.2.2.2) hXY) ⟨m, Nat.lt_succ_self m⟩
    unfold jetShift jetAdd jetOne jetTerm at h1 h2 h3 h4
    simp only [hmne, ↓reduceIte, r_zero_add hr] at h1 h2 h3 h4
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  · intro g X hg
    have hmat_add_left : ∀ (A1 B1 C1 : Mat2 (JetRing K (m + 1))),
        matMul (jetAdd add) (jetMul z add mul) A1 (matAdd (jetAdd add) B1 C1) =
          matAdd (jetAdd add) (matMul (jetAdd add) (jetMul z add mul) A1 B1)
            (matMul (jetAdd add) (jetMul z add mul) A1 C1) := by
      rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ ⟨a3, b3, c3, d3⟩
      unfold matMul matAdd
      simp only [r_left_distrib hR, r_add_four hR]; rfl
    have hmat_add_right : ∀ (A1 B1 C1 : Mat2 (JetRing K (m + 1))),
        matMul (jetAdd add) (jetMul z add mul) (matAdd (jetAdd add) A1 B1) C1 =
          matAdd (jetAdd add) (matMul (jetAdd add) (jetMul z add mul) A1 C1)
            (matMul (jetAdd add) (jetMul z add mul) B1 C1) := by
      rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ ⟨a3, b3, c3, d3⟩
      unfold matMul matAdd
      simp only [r_right_distrib hR, r_add_four hR]; rfl
    have hshift_decomp : ∀ Z : Mat2 K,
        jetShift z o add m Z =
          matAdd (jetAdd add) (matOne (jetZero z (m + 1)) (jetOne z o (m + 1)))
            (matMap (jetTerm z m) Z) := by
      rintro ⟨a, b, c, d⟩
      unfold jetShift matAdd matOne matMap
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
      · exact (r_zero_add hR _).symm
      · exact (r_zero_add hR _).symm
    have hconst_term_mul : ∀ (U V : Mat2 K),
        matMul (jetAdd add) (jetMul z add mul) (matMap (jetConst z m) U) (matMap (jetTerm z m) V) =
          matMap (jetTerm z m) (matMul add mul U V) := by
      rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
      unfold matMul matMap
      simp only [jetMul_const_term hr m, jetAdd_term_term hr m]; rfl
    have hterm_const_mul : ∀ (U V : Mat2 K),
        matMul (jetAdd add) (jetMul z add mul) (matMap (jetTerm z m) U) (matMap (jetConst z m) V) =
          matMap (jetTerm z m) (matMul add mul U V) := by
      rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
      unfold matMul matMap
      have hcomm : ∀ x y, jetMul z add mul (jetTerm z m x) (jetConst z m y) =
          jetTerm z m (mul x y) := by
        intro x y
        rw [r_mul_comm hR, jetMul_const_term hr m, r_mul_comm hr]
      simp only [hcomm, jetAdd_term_term hr m]; rfl
    rw [hshift_decomp X, hmat_add_left, matMul_one hR, hconst_term_mul,
      hmat_add_right, hterm_const_mul, ← matMap_mul hco, matMul_inv hr g hg,
      matMap_one hco, hshift_decomp]

private theorem part4_hopf (hr : IsCommRing K z o add neg mul) (n : Nat)
    (M N : Mat2 (JetRing K n)) (i : Fin n)
    (hM : IsSL2 (jetOne z o n) (jetAdd add) (jetNeg neg) (jetMul z add mul) M) :
    let MN := matMul (jetAdd add) (jetMul z add mul) M N
    let I2 := matOne (jetZero z n) (jetOne z o n)
    (hopfComulA z add mul M N i = coordA MN i ∧
     hopfComulB z add mul M N i = coordB MN i ∧
     hopfComulC z add mul M N i = coordC MN i ∧
     hopfComulD z add mul M N i = coordD MN i) ∧
    (coordA I2 i = hopfCounitDiag z o i ∧
     coordB I2 i = z ∧
     coordC I2 i = z ∧
     coordD I2 i = hopfCounitDiag z o i) ∧
    (hopfAntipodeA M i = coordA (matInv (jetNeg neg) M) i ∧
     hopfAntipodeB neg M i = coordB (matInv (jetNeg neg) M) i ∧
     hopfAntipodeC neg M i = coordC (matInv (jetNeg neg) M) i ∧
     hopfAntipodeD M i = coordD (matInv (jetNeg neg) M) i) ∧
    (finSum z add (i.val + 1) (fun j =>
       let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
       let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
       add (mul (hopfAntipodeA M j1) (coordA M j2))
           (mul (hopfAntipodeB neg M j1) (coordC M j2))) = hopfCounitDiag z o i ∧
     finSum z add (i.val + 1) (fun j =>
       let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
       let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
       add (mul (hopfAntipodeA M j1) (coordB M j2))
           (mul (hopfAntipodeB neg M j1) (coordD M j2))) = z ∧
     finSum z add (i.val + 1) (fun j =>
       let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
       let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
       add (mul (hopfAntipodeC neg M j1) (coordA M j2))
           (mul (hopfAntipodeD M j1) (coordC M j2))) = z ∧
     finSum z add (i.val + 1) (fun j =>
       let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
       let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
       add (mul (hopfAntipodeC neg M j1) (coordB M j2))
           (mul (hopfAntipodeD M j1) (coordD M j2))) = hopfCounitDiag z o i) := by
  have hR := jetRing_isCommRing hr n
  have hinv := inv_matMul hR M hM
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact finSum_add hr _ _
  · exact finSum_add hr _ _
  · exact finSum_add hr _ _
  · exact finSum_add hr _ _
  · have h1 := congrFun (congrArg Prod.fst hinv) i
    rw [finSum_add hr]
    exact h1
  · have h2 := congrFun (congrArg (fun p => p.2.1) hinv) i
    rw [finSum_add hr]
    exact h2
  · have h3 := congrFun (congrArg (fun p => p.2.2.1) hinv) i
    rw [finSum_add hr]
    exact h3
  · have h4 := congrFun (congrArg (fun p => p.2.2.2) hinv) i
    rw [finSum_add hr]
    exact h4

end Part2And3And4

end OMA.P_mo_149103

theorem OMA.solution : type_of% @OMA.S_mo_149103.main := by
  intro K z o add neg mul hr
  refine ⟨⟨OMA.P_mo_149103.jetRing_isCommRing hr,
           fun n => ⟨OMA.P_mo_149103.jetEval0_hom hr n,
                     OMA.P_mo_149103.jetConst_hom hr n,
                     fun _ => rfl,
                     OMA.P_mo_149103.jetTrunc_hom n⟩,
           OMA.P_mo_149103.jet_unit_iff hr⟩,
          ⟨OMA.P_mo_149103.part2_levi hr,
           OMA.P_mo_149103.part2_normal hr,
           OMA.P_mo_149103.part2_elem_gen⟩,
          OMA.P_mo_149103.part3_congruence hr,
          OMA.P_mo_149103.part4_hopf hr⟩
