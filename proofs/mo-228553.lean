import OMAStatements.S_mo_228553

namespace OMA.P_mo_228553

open OMA.S_mo_228553

private lemma add_hom_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h1 : f 0 + f 0 = f 0 + 0 := by
    rw [← hf 0 0, add_zero, add_zero]
  have h2 := congrArg (fun t => -(f 0) + t) h1
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h2
  exact h2

private lemma add_hom_neg {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) (x : A) : f (-x) = -f x := by
  have h1 : f x + f (-x) = 0 := by
    rw [← hf x (-x), add_neg_cancel, add_hom_zero hf]
  have h2 := congrArg (fun t => -(f x) + t) h1
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2

private lemma add_hom_sub {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) (x y : A) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, hf, add_hom_neg hf, ← sub_eq_add_neg]

private lemma add_hom_finset_sum {α A B : Type} [DecidableEq α]
    [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y)
    (s : Finset α) (g : α → A) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact add_hom_zero hf
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hf, ih]

private lemma finset_sum_sub {α A : Type} [DecidableEq α] [AddCommGroup A]
    (s : Finset α) (f g : α → A) :
    (∑ i ∈ s, (f i - g i)) = (∑ i ∈ s, f i) - (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Finset.sum_empty, sub_eq_add_neg,
      neg_zero, add_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    rw [add_assoc, ← add_assoc (-g a), add_comm (-g a) (∑ x ∈ s, f x),
      add_assoc, ← add_assoc]

private lemma finset_mul_sum {α R : Type} [DecidableEq α] [CommRing R]
    (c : R) (s : Finset α) (f : α → R) :
    c * (∑ i ∈ s, f i) = ∑ i ∈ s, c * f i := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, mul_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, left_distrib, ih]

private lemma my_mul_left_comm {R : Type} [CommRing R] (a b c : R) :
    a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

private lemma my_nsmul_add {P : Type} [AddCommGroup P] (n : Nat) (x y : P) :
    n • (x + y) = n • x + n • y := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, zero_nsmul, add_zero]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, succ_nsmul, ih]
    rw [add_assoc, ← add_assoc (k • y), add_comm (k • y) x, add_assoc, ← add_assoc]

private lemma my_nsmul_sub {P : Type} [AddCommGroup P] (n : Nat) (x y : P) :
    n • (x - y) = n • x - n • y := by
  have h1 : n • (x - y) + n • y = n • x := by
    rw [← my_nsmul_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  have h2 := congrArg (fun t => t + -(n • y)) h1
  rw [add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h2
  exact h2

lemma part1_core {J J' : Type} [AddCommGroup J] [AddCommGroup J']
    (sigma : J → J) (push : J → J') (pull : J' → J)
    (hdata : IsDoubleCoverData sigma push pull) :
    (∀ z : J, InPrym sigma z → push z = 0 ∧ sigma z = -z) ∧
    (∀ y : J, push y = 0 → sigma y = -y ∧ InPrym sigma (y + y)) ∧
    (∀ z : J, (∃ w : J', z = pull w) → InPrym sigma z → z + z = 0) ∧
    (∀ x : J, x + x = pull (push x) + (x - sigma x)) := by
  rcases hdata with ⟨⟨hsig_add, hsig_inv⟩, hpush_add, hpull_add, hpull_push, hpush_sig, hsig_pull⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z ⟨x, hx⟩
    rw [hx]
    constructor
    · rw [add_hom_sub hpush_add, hpush_sig, sub_eq_add_neg, add_neg_cancel]
    · rw [add_hom_sub hsig_add, hsig_inv, sub_eq_add_neg, sub_eq_add_neg,
        neg_add, neg_neg, add_comm]
  · intro y hy
    have hsum : y + sigma y = 0 := by
      rw [← hpull_push y, hy, add_hom_zero hpull_add]
    have hsy : sigma y = -y := by
      have h1 := congrArg (fun t => -y + t) hsum
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
      exact h1
    refine ⟨hsy, y, ?_⟩
    rw [hsy, sub_eq_add_neg, neg_neg]
  · intro z ⟨w, hw⟩ hz
    have h1 : sigma z = z := by
      rw [hw, hsig_pull]
    have h2 : sigma z = -z := by
      rcases hz with ⟨x, hx⟩
      rw [hx, add_hom_sub hsig_add, hsig_inv, sub_eq_add_neg, sub_eq_add_neg,
        neg_add, neg_neg, add_comm]
    have h3 : z = -z := h1.symm.trans h2
    conv_lhs => rhs; rw [h3]
    exact add_neg_cancel z
  · intro x
    rw [hpull_push x, sub_eq_add_neg, add_assoc, ← add_assoc (sigma x),
      add_comm (sigma x) x, add_assoc, add_neg_cancel, add_zero]

private lemma lin_inv_zero {R : Type} [CommRing R] {g : Nat}
    {T : (Fin g → R) → (Fin g → R)} (hT : IsLinearInvolution T) :
    T (fun _ => 0) = fun _ => 0 := by
  have h1 := hT.2.1 0 (fun _ => 0)
  funext i
  have h2 := congrFun h1 i
  rw [zero_mul, zero_mul] at h2
  exact h2

private lemma lin_inv_neg {R : Type} [CommRing R] {g : Nat}
    {T : (Fin g → R) → (Fin g → R)} (hT : IsLinearInvolution T) (u : Fin g → R) :
    T (fun i => -(u i)) = fun i => -(T u i) := by
  have h1 := hT.2.1 (-1) u
  have harg : (fun i => (-1 : R) * u i) = fun i => -(u i) := by
    funext i
    rw [neg_mul, one_mul]
  rw [harg] at h1
  rw [h1]
  funext i
  rw [neg_mul, one_mul]

private lemma lin_inv_sub {R : Type} [CommRing R] {g : Nat}
    {T : (Fin g → R) → (Fin g → R)} (hT : IsLinearInvolution T) (u v : Fin g → R) :
    T (fun i => u i - v i) = fun i => T u i - T v i := by
  have harg : (fun i => u i - v i) = fun i => u i + -(v i) := by
    funext i
    exact sub_eq_add_neg (u i) (v i)
  rw [harg, hT.1, lin_inv_neg hT]
  funext i
  exact (sub_eq_add_neg (T u i) (T v i)).symm

private lemma lin_inv_sum {R : Type} [CommRing R] {g m : Nat}
    {T : (Fin g → R) → (Fin g → R)} (hT : IsLinearInvolution T)
    (s : Finset (Fin m)) (c : Fin m → R) (v : Fin m → Fin g → R) :
    T (fun i => ∑ j ∈ s, c j * v j i) = fun i => ∑ j ∈ s, c j * T (v j) i := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun i : Fin g => ∑ j ∈ (∅ : Finset (Fin m)), c j * v j i) = fun _ => 0 := by
      funext i; exact Finset.sum_empty
    rw [h0, lin_inv_zero hT]
    funext i
    rw [Finset.sum_empty]
  | insert a s ha ih =>
    have harg : (fun i => ∑ j ∈ insert a s, c j * v j i) =
        fun i => c a * v a i + ∑ j ∈ s, c j * v j i := by
      funext i
      exact Finset.sum_insert ha
    rw [harg, hT.1, hT.2.1, ih]
    funext i
    dsimp only
    rw [Finset.sum_insert ha]

lemma part2_core {R : Type} [CommRing R] {g : Nat} (half : R)
    (T : (Fin g → R) → (Fin g → R))
    (hhalf : (2 : R) * half = 1) (hT : IsLinearInvolution T) :
    (∀ u : Fin g → R,
      (∀ i : Fin g, projPlus half T u i + projMinus half T u i = u i) ∧
      T (projPlus half T u) = projPlus half T u ∧
      T (projMinus half T u) = (fun i => -(projMinus half T u i)) ∧
      projPlus half T (projPlus half T u) = projPlus half T u ∧
      projMinus half T (projMinus half T u) = projMinus half T u ∧
      projPlus half T (projMinus half T u) = (fun _ => 0) ∧
      projMinus half T (projPlus half T u) = (fun _ => 0)) ∧
    (∀ v : Fin g → Fin g → R,
      (∀ w : Fin g → R, ∃ c : Fin g → R, linComb c v = w) →
      ∀ w : Fin g → R, T w = (fun i => -(w i)) →
        ∃ c : Fin g → R, linComb c (fun j => projMinus half T (v j)) = w) := by
  have h2x : ∀ x : R, half * (x + x) = x := by
    intro x
    have h1 : x + x = (2 : R) * x := by
      rw [two_mul]
    rw [h1, ← mul_assoc, mul_comm half 2, hhalf, one_mul]
  have hproj : ∀ u : Fin g → R,
      (∀ i : Fin g, projPlus half T u i + projMinus half T u i = u i) ∧
      T (projPlus half T u) = projPlus half T u ∧
      T (projMinus half T u) = (fun i => -(projMinus half T u i)) ∧
      projPlus half T (projPlus half T u) = projPlus half T u ∧
      projMinus half T (projMinus half T u) = projMinus half T u ∧
      projPlus half T (projMinus half T u) = (fun _ => 0) ∧
      projMinus half T (projPlus half T u) = (fun _ => 0) := by
    intro u
    have hTplus : T (projPlus half T u) = projPlus half T u := by
      unfold projPlus
      rw [hT.2.1, hT.1, hT.2.2]
      funext i
      rw [add_comm]
    have hTminus : T (projMinus half T u) = fun i => -(projMinus half T u i) := by
      unfold projMinus
      rw [hT.2.1, lin_inv_sub hT, hT.2.2]
      funext i
      dsimp only
      rw [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg, neg_add, neg_neg, add_comm]
    refine ⟨?_, hTplus, hTminus, ?_, ?_, ?_, ?_⟩
    · intro i
      unfold projPlus projMinus
      rw [← left_distrib, sub_eq_add_neg, add_assoc, ← add_assoc (T u i),
        add_comm (T u i) (u i), add_assoc, add_neg_cancel, add_zero]
      exact h2x (u i)
    · funext i
      change half * (projPlus half T u i + T (projPlus half T u) i) = projPlus half T u i
      rw [hTplus]
      exact h2x (projPlus half T u i)
    · funext i
      change half * (projMinus half T u i - T (projMinus half T u) i) = projMinus half T u i
      rw [hTminus]
      dsimp only
      rw [sub_eq_add_neg, neg_neg]
      exact h2x (projMinus half T u i)
    · funext i
      change half * (projMinus half T u i + T (projMinus half T u) i) = 0
      rw [hTminus]
      dsimp only
      rw [add_neg_cancel, mul_zero]
    · funext i
      change half * (projPlus half T u i - T (projPlus half T u) i) = 0
      rw [hTplus]
      rw [sub_eq_add_neg, add_neg_cancel, mul_zero]
  refine ⟨hproj, ?_⟩
  intro v hspan w hw
  rcases hspan w with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hcomm : projMinus half T (linComb c v) = linComb c (fun j => projMinus half T (v j)) := by
    funext i
    unfold projMinus linComb
    have hTv := congrFun (lin_inv_sum hT Finset.univ c v) i
    rw [hTv, ← finset_sum_sub, finset_mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg, ← left_distrib,
      my_mul_left_comm half (c j)]
  rw [← hcomm, hc]
  funext i
  unfold projMinus
  rw [hw]
  dsimp only
  rw [sub_eq_add_neg, neg_neg]
  exact h2x (w i)

lemma part3a_core {C J : Type} [AddCommGroup J]
    (alpha : C → J) (sigma : J → J) (d : Nat)
    (hsig : IsInvolutionHom sigma) :
    IsSymmetricMap d (abelPrymSum alpha sigma (d := d)) ∧
    (∀ p : Fin d → C, InPrym sigma (abelPrymSum alpha sigma p)) ∧
    ((∀ x : J, ∃ p : Fin d → C, ∑ i : Fin d, alpha (p i) = x) →
      ∀ z : J, InPrym sigma z → ∃ p : Fin d → C, abelPrymSum alpha sigma p = z) := by
  have hab : ∀ p : Fin d → C,
      abelPrymSum alpha sigma p =
        (∑ i : Fin d, alpha (p i)) - sigma (∑ i : Fin d, alpha (p i)) := by
    intro p
    unfold abelPrymSum
    rw [finset_sum_sub, add_hom_finset_sum hsig.1]
  refine ⟨?_, ?_, ?_⟩
  · intro π πInv h1 h2 p
    unfold abelPrymSum
    apply Finset.sum_bij (fun i _ => π i)
    · intro i _; exact Finset.mem_univ _
    · intro i1 _ i2 _ heq
      have h := congrArg πInv heq
      rw [h1, h1] at h
      exact h
    · intro j _
      exact ⟨πInv j, Finset.mem_univ _, h2 j⟩
    · intro i _; rfl
  · intro p
    exact ⟨∑ i : Fin d, alpha (p i), hab p⟩
  · intro hsurj z ⟨x, hx⟩
    rcases hsurj x with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    rw [hab p, hp, hx]

lemma part3b_core {C P Q : Type} [AddCommGroup P] (d N : Nat)
    (q : P → Q) (Gamma : P → Prop)
    (hq_surj : ∀ y : Q, ∃ x : P, q x = y)
    (hq_ker : ∀ x y : P, q x = q y ↔ Gamma (x - y))
    (hGamma : ∀ γ : P, Gamma γ → N • γ = 0)
    (hN_surj : ∀ z : P, ∃ x : P, N • x = z) :
    ∃ chi : Q → P,
      (∀ x : P, chi (q x) = N • x) ∧
      (∀ chi' : Q → P, (∀ x : P, chi' (q x) = N • x) → chi' = chi) ∧
      (∀ x1 x2 : P, chi (q (x1 + x2)) = chi (q x1) + chi (q x2)) ∧
      (∀ z : P, ∃ y : Q, chi y = z) ∧
      (∀ psi : (Fin d → C) → Q,
        IsSymmetricMap d psi →
        (∀ y : Q, ∃ p : Fin d → C, psi p = y) →
        IsSymmetricMap d (fun p => chi (psi p)) ∧
        (∀ z : P, ∃ p : Fin d → C, chi (psi p) = z)) := by
  let chi : Q → P := fun y => N • Classical.choose (hq_surj y)
  have hchi_q : ∀ x : P, chi (q x) = N • x := by
    intro x
    dsimp only [chi]
    have hq_eq : q (Classical.choose (hq_surj (q x))) = q x :=
      Classical.choose_spec (hq_surj (q x))
    have hgam : Gamma (Classical.choose (hq_surj (q x)) - x) := (hq_ker _ _).mp hq_eq
    have hzero : N • (Classical.choose (hq_surj (q x)) - x) = 0 := hGamma _ hgam
    rw [my_nsmul_sub] at hzero
    have h1 := congrArg (fun t => t + N • x) hzero
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
    exact h1
  have hchi_surj : ∀ z : P, ∃ y : Q, chi y = z := by
    intro z
    rcases hN_surj z with ⟨x, hx⟩
    exact ⟨q x, by rw [hchi_q, hx]⟩
  refine ⟨chi, hchi_q, ?_, ?_, hchi_surj, ?_⟩
  · intro chi' hchi'
    funext y
    rcases hq_surj y with ⟨x, rfl⟩
    rw [hchi', hchi_q]
  · intro x1 x2
    rw [hchi_q, hchi_q, hchi_q, my_nsmul_add]
  · intro psi hsym hpsi_surj
    constructor
    · intro π πInv h1 h2 p
      dsimp only
      rw [hsym π πInv h1 h2 p]
    · intro z
      rcases hchi_surj z with ⟨y, hy⟩
      rcases hpsi_surj y with ⟨p, hp⟩
      exact ⟨p, by rw [hp, hy]⟩

end OMA.P_mo_228553

theorem OMA.solution : type_of% @OMA.S_mo_228553.main :=
  ⟨fun sigma push pull hdata => OMA.P_mo_228553.part1_core sigma push pull hdata,
   fun half T hhalf hT => OMA.P_mo_228553.part2_core half T hhalf hT,
   fun alpha sigma d hsig => OMA.P_mo_228553.part3a_core alpha sigma d hsig,
   fun d N q Gamma hq_surj hq_ker hGamma hN_surj =>
     OMA.P_mo_228553.part3b_core d N q Gamma hq_surj hq_ker hGamma hN_surj⟩
