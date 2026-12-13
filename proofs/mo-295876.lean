import OMAStatements.S_mo_295876

namespace OMA.S_mo_295876

private lemma add_zero_r {A : Type} (R : RingData A) (a : A) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma neg_add_r {A : Type} (R : RingData A) (a : A) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private lemma add_left_cancel_r {A : Type} (R : RingData A) {a b c : A}
    (h : R.add a b = R.add a c) : b = c := by
  calc b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add (R.neg a) a) b := by rw [neg_add_r]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.add (R.neg a) (R.add a c) := by rw [h]
    _ = R.add (R.add (R.neg a) a) c := (R.add_assoc _ _ _).symm
    _ = R.add R.zero c := by rw [neg_add_r]
    _ = c := R.zero_add c

private lemma neg_zero_r {A : Type} (R : RingData A) : R.neg R.zero = R.zero := by
  apply add_left_cancel_r R (a := R.zero)
  rw [R.add_neg, R.zero_add]

private lemma add_four_swap {A : Type} (R : RingData A) (a b c d : A) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private lemma neg_add_distrib {A : Type} (R : RingData A) (a b : A) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply add_left_cancel_r R (a := R.add a b)
  rw [R.add_neg, add_four_swap, R.add_neg, R.add_neg, R.zero_add]

private lemma mul_zero_r {A : Type} (R : RingData A) (a : A) : R.mul a R.zero = R.zero := by
  apply add_left_cancel_r R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, add_zero_r]

private lemma zero_mul_r {A : Type} (R : RingData A) (a : A) : R.mul R.zero a = R.zero := by
  apply add_left_cancel_r R (a := R.mul R.zero a)
  rw [← R.right_distrib, R.zero_add, add_zero_r]

private lemma finSum_zero {A : Type} (R : RingData A) :
    ∀ {n : Nat}, finSum R (fun _ : Fin n => R.zero) = R.zero
  | 0 => rfl
  | n + 1 => by
    unfold finSum
    rw [R.zero_add]
    exact finSum_zero R (n := n)

private lemma finSum_add {A : Type} (R : RingData A) :
    ∀ {n : Nat} (f g : Fin n → A),
      R.add (finSum R f) (finSum R g) = finSum R (fun i => R.add (f i) (g i))
  | 0, _, _ => R.zero_add R.zero
  | n + 1, f, g => by
    unfold finSum
    rw [add_four_swap, finSum_add R (n := n)]

private lemma finSum_neg {A : Type} (R : RingData A) :
    ∀ {n : Nat} (f : Fin n → A),
      R.neg (finSum R f) = finSum R (fun i => R.neg (f i))
  | 0, _ => neg_zero_r R
  | n + 1, f => by
    unfold finSum
    rw [neg_add_distrib, finSum_neg R (n := n)]

private lemma finSum_swap {A : Type} (R : RingData A) :
    ∀ {n m : Nat} (F : Fin n → Fin m → A),
      finSum R (fun i => finSum R (fun j => F i j)) =
      finSum R (fun j => finSum R (fun i => F i j))
  | 0, m, _ => by
    change R.zero = finSum R (fun _ : Fin m => R.zero)
    exact (finSum_zero R (n := m)).symm
  | n + 1, m, F => by
    change R.add (finSum R (fun j => F ⟨0, Nat.zero_lt_succ n⟩ j))
        (finSum R (fun i => finSum R (fun j => F i.succ j))) =
      finSum R (fun j => R.add (F ⟨0, Nat.zero_lt_succ n⟩ j) (finSum R (fun i => F i.succ j)))
    rw [finSum_swap R (n := n) (m := m), finSum_add R]

private lemma finSum_inComm {A : Type} (R : RingData A) :
    ∀ {n : Nat} (f : Fin n → A), (∀ i, InCommSubspace R (f i)) → InCommSubspace R (finSum R f)
  | 0, _, _ => InCommSubspace.zero
  | n + 1, f, hf => by
    unfold finSum
    exact InCommSubspace.add (hf ⟨0, Nat.zero_lt_succ n⟩)
      (finSum_inComm R (n := n) (fun i => f i.succ) (fun i => hf i.succ))

private lemma part1_trace_comm {A : Type} (R : RingData A) {n m : Nat}
    (U : Fin n → Fin m → A) (V : Fin m → Fin n → A) :
    CommEq R (matTrace R (matMul R U V)) (matTrace R (matMul R V U)) := by
  unfold CommEq matTrace matMul
  rw [finSum_swap R (fun j i => R.mul (V j i) (U i j))]
  rw [finSum_neg R]
  rw [finSum_add R]
  refine finSum_inComm R _ (fun i => ?_)
  rw [finSum_neg R, finSum_add R]
  exact finSum_inComm R _ (fun j => InCommSubspace.comm (U i j) (V j i))

private lemma part1_rankOne {A : Type} (R : RingData A) (a : A) :
    matTrace R (rankOneMat a) = a := by
  unfold matTrace rankOneMat finSum finSum
  exact add_zero_r R a

private lemma part2_maschke {K A : Type} (alg : AugAlg K A) :
    TrivialModSplitProj alg ↔ ∃ t : A, IsNormalizedIntegral alg t := by
  constructor
  · rintro ⟨s, hs_lin, hs_act, hs_sec⟩
    refine ⟨s alg.Kring.one, ?_, hs_sec alg.Kring.one⟩
    intro a
    calc alg.Aring.mul a (s alg.Kring.one)
        = s (alg.Kring.mul (alg.eps a) alg.Kring.one) := hs_act a alg.Kring.one
      _ = s (alg.eps a) := by rw [alg.Kring.mul_one]
      _ = alg.smul (alg.eps a) (s alg.Kring.one) := hs_lin (alg.eps a)
  · rintro ⟨t, ht_int, ht_eps⟩
    refine ⟨fun c => alg.smul c t, ?_, ?_, ?_⟩
    · intro c
      dsimp only
      rw [alg.smul_one]
    · intro a c
      calc alg.Aring.mul a (alg.smul c t)
          = alg.smul c (alg.Aring.mul a t) := alg.smul_mul_right c a t
        _ = alg.smul c (alg.smul (alg.eps a) t) := by rw [ht_int a]
        _ = alg.smul (alg.Kring.mul c (alg.eps a)) t := (alg.smul_smul c (alg.eps a) t).symm
        _ = alg.smul (alg.Kring.mul (alg.eps a) c) t := by rw [alg.Kring_comm]
    · intro c
      rw [alg.eps_smul, ht_eps, alg.Kring.mul_one]

private lemma listSum_add_map {A B : Type} (R : RingData A) (f g : B → A) :
    ∀ L : List B,
      R.add (listSum R (L.map f)) (listSum R (L.map g)) =
      listSum R (L.map fun p => R.add (f p) (g p))
  | [] => R.zero_add R.zero
  | x :: xs => by
    unfold List.map listSum
    rw [add_four_swap, listSum_add_map R f g xs]

private lemma listSum_neg_map {A B : Type} (R : RingData A) (f : B → A) :
    ∀ L : List B,
      R.neg (listSum R (L.map f)) = listSum R (L.map fun p => R.neg (f p))
  | [] => neg_zero_r R
  | x :: xs => by
    unfold List.map listSum
    rw [neg_add_distrib, listSum_neg_map R f xs]

private lemma mul_listSum_left {A B : Type} (R : RingData A) (x : A) (f : B → A) :
    ∀ L : List B,
      R.mul x (listSum R (L.map f)) = listSum R (L.map fun p => R.mul x (f p))
  | [] => mul_zero_r R x
  | y :: ys => by
    unfold List.map listSum
    rw [R.left_distrib, mul_listSum_left R x f ys]

private lemma mul_listSum_right {A B : Type} (R : RingData A) (x : A) (f : B → A) :
    ∀ L : List B,
      R.mul (listSum R (L.map f)) x = listSum R (L.map fun p => R.mul (f p) x)
  | [] => zero_mul_r R x
  | y :: ys => by
    unfold List.map listSum
    rw [R.right_distrib, mul_listSum_right R x f ys]

private lemma listSum_map_congr {A B : Type} (R : RingData A) {f g : B → A}
    (h : ∀ b, f b = g b) : ∀ L : List B, listSum R (L.map f) = listSum R (L.map g)
  | [] => rfl
  | x :: xs => by
    unfold List.map listSum
    rw [h x, listSum_map_congr R h xs]

private lemma listSum_inComm {A B : Type} (R : RingData A) (f : B → A)
    (hf : ∀ b, InCommSubspace R (f b)) :
    ∀ L : List B, InCommSubspace R (listSum R (L.map f))
  | [] => InCommSubspace.zero
  | x :: xs => InCommSubspace.add (hf x) (listSum_inComm R f hf xs)

private lemma listSum_inAdCoinv {K A B : Type} (H : HopfAlg K A) (f : B → A)
    (hf : ∀ b, InAdCoinv H (f b)) :
    ∀ L : List B, InAdCoinv H (listSum H.Aring (L.map f))
  | [] => InAdCoinv.zero
  | x :: xs => InAdCoinv.add (hf x) (listSum_inAdCoinv H f hf xs)

private lemma part3_ad_in_comm {K A : Type} (H : HopfAlg K A) (a x : A) :
    InCommSubspace H.Aring (H.Aring.add (hopfAd H a x) (H.Aring.neg (H.smul (H.eps a) x))) := by
  have heps : H.smul (H.eps a) x =
      listSum H.Aring ((H.delta a).map fun p => H.Aring.mul (H.Aring.mul x (H.S p.1)) p.2) := by
    calc H.smul (H.eps a) x
        = H.smul (H.eps a) (H.Aring.mul x H.Aring.one) := by rw [H.Aring.mul_one]
      _ = H.Aring.mul x (H.smul (H.eps a) H.Aring.one) := (H.smul_mul_right _ _ _).symm
      _ = H.Aring.mul x (listSum H.Aring ((H.delta a).map fun p => H.Aring.mul (H.S p.1) p.2)) := by
          rw [H.antipode_left]
      _ = listSum H.Aring ((H.delta a).map fun p => H.Aring.mul x (H.Aring.mul (H.S p.1) p.2)) :=
          mul_listSum_left H.Aring x _ _
      _ = listSum H.Aring ((H.delta a).map fun p => H.Aring.mul (H.Aring.mul x (H.S p.1)) p.2) :=
          listSum_map_congr H.Aring (fun p : A × A => (H.Aring.mul_assoc x (H.S p.1) p.2).symm) _
  unfold hopfAd
  rw [heps, listSum_neg_map, listSum_add_map]
  exact listSum_inComm H.Aring _ (fun p : A × A => InCommSubspace.comm p.2 (H.Aring.mul x (H.S p.1))) _

private lemma part3_comm_in_ad {K A : Type} (H : HopfAlg K A) (a x : A) :
    InAdCoinv H (H.Aring.add (H.Aring.mul a x) (H.Aring.neg (H.Aring.mul x a))) := by
  have h1 : listSum H.Aring ((H.delta a).map fun p => hopfAd H p.2 (H.Aring.mul x p.1)) =
      H.Aring.mul a x := by
    let F : A → A → A → A := fun u v w => H.Aring.mul w (H.Aring.mul (H.Aring.mul x u) (H.S v))
    have hF1 : ∀ u₁ u₂ v w, F (H.Aring.add u₁ u₂) v w = H.Aring.add (F u₁ v w) (F u₂ v w) := by
      intro u₁ u₂ v w
      dsimp only [F]
      rw [H.Aring.left_distrib, H.Aring.right_distrib, H.Aring.left_distrib]
    have hF2 : ∀ u v₁ v₂ w, F u (H.Aring.add v₁ v₂) w = H.Aring.add (F u v₁ w) (F u v₂ w) := by
      intro u v₁ v₂ w
      dsimp only [F]
      rw [H.S_add, H.Aring.left_distrib, H.Aring.left_distrib]
    have hF3 : ∀ u v w₁ w₂, F u v (H.Aring.add w₁ w₂) = H.Aring.add (F u v w₁) (F u v w₂) := by
      intro u v w₁ w₂
      dsimp only [F]
      rw [H.Aring.right_distrib]
    have hco := H.coassoc_trilin F hF1 hF2 hF3 a
    calc listSum H.Aring ((H.delta a).map fun p => hopfAd H p.2 (H.Aring.mul x p.1))
        = listSum H.Aring ((H.delta a).map fun p =>
            listSum H.Aring ((H.delta p.1).map fun q => F q.1 q.2 p.2)) := hco
      _ = listSum H.Aring ((H.delta a).map fun p =>
            H.Aring.mul (H.Aring.mul p.2 x)
              (listSum H.Aring ((H.delta p.1).map fun q => H.Aring.mul q.1 (H.S q.2)))) := by
          refine listSum_map_congr H.Aring (fun p => ?_) _
          rw [mul_listSum_left]
          refine listSum_map_congr H.Aring (fun q => ?_) _
          dsimp only [F]
          rw [← H.Aring.mul_assoc p.2 (H.Aring.mul x q.1) (H.S q.2),
              ← H.Aring.mul_assoc p.2 x q.1,
              H.Aring.mul_assoc (H.Aring.mul p.2 x) q.1 (H.S q.2)]
      _ = listSum H.Aring ((H.delta a).map fun p =>
            H.Aring.mul (H.Aring.mul p.2 x) (H.smul (H.eps p.1) H.Aring.one)) := by
          refine listSum_map_congr H.Aring (fun p => ?_) _
          rw [H.antipode_right]
      _ = listSum H.Aring ((H.delta a).map fun p =>
            H.Aring.mul (H.smul (H.eps p.1) p.2) x) := by
          refine listSum_map_congr H.Aring (fun p => ?_) _
          rw [H.smul_mul_right, H.Aring.mul_one, H.smul_mul_left]
      _ = H.Aring.mul (listSum H.Aring ((H.delta a).map fun p => H.smul (H.eps p.1) p.2)) x :=
          (mul_listSum_right H.Aring x _ _).symm
      _ = H.Aring.mul a x := by rw [H.counit_left]
  have h2 : listSum H.Aring ((H.delta a).map fun p => H.smul (H.eps p.2) (H.Aring.mul x p.1)) =
      H.Aring.mul x a := by
    calc listSum H.Aring ((H.delta a).map fun p => H.smul (H.eps p.2) (H.Aring.mul x p.1))
        = listSum H.Aring ((H.delta a).map fun p => H.Aring.mul x (H.smul (H.eps p.2) p.1)) :=
          listSum_map_congr H.Aring (fun p => (H.smul_mul_right _ _ _).symm) _
      _ = H.Aring.mul x (listSum H.Aring ((H.delta a).map fun p => H.smul (H.eps p.2) p.1)) :=
          (mul_listSum_left H.Aring x _ _).symm
      _ = H.Aring.mul x a := by rw [H.counit_right]
  have heq : H.Aring.add (H.Aring.mul a x) (H.Aring.neg (H.Aring.mul x a)) =
      listSum H.Aring ((H.delta a).map fun p =>
        H.Aring.add (hopfAd H p.2 (H.Aring.mul x p.1))
          (H.Aring.neg (H.smul (H.eps p.2) (H.Aring.mul x p.1)))) := by
    rw [← h1, ← h2, listSum_neg_map, listSum_add_map]
  rw [heq]
  exact listSum_inAdCoinv H _ (fun p : A × A => InAdCoinv.gen p.2 (H.Aring.mul x p.1)) _

private lemma part4_f3Z2_split : TrivialModSplitProj f3Z2Alg := by
  apply (part2_maschke f3Z2Alg).mpr
  refine ⟨⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩, ?_, rfl⟩
  rintro ⟨a0, a1⟩
  revert a0 a1
  decide

private lemma part4_f2Dual_not_split : ¬ TrivialModSplitProj f2DualAlg := by
  intro hsplit
  rcases (part2_maschke f2DualAlg).mp hsplit with ⟨⟨t0, t1⟩, ht_int, ht_eps⟩
  dsimp only [f2DualAlg, f2Ring] at ht_eps
  subst ht_eps
  have h := ht_int ⟨false, true⟩
  cases t1 <;> cases h

end OMA.S_mo_295876

theorem OMA.solution : type_of% @OMA.S_mo_295876.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A R
    exact ⟨fun U V => OMA.S_mo_295876.part1_trace_comm R U V,
      fun a => OMA.S_mo_295876.part1_rankOne R a⟩
  · intro K A alg
    exact OMA.S_mo_295876.part2_maschke alg
  · intro K A H
    exact ⟨fun a x => OMA.S_mo_295876.part3_ad_in_comm H a x,
      fun a x => OMA.S_mo_295876.part3_comm_in_ad H a x⟩
  · exact ⟨OMA.S_mo_295876.part4_f3Z2_split, OMA.S_mo_295876.part4_f2Dual_not_split⟩
