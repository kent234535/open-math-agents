import OMAStatements.S_mo_288054

/-!
# Proof for Problem mo-288054
-/

namespace OMA.P_mo_288054

open OMA.S_mo_288054

private lemma ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.neg_add_cancel A.zero
  rw [A.add_zero] at h
  exact h

private lemma signMul_zero (A : AbGroup) (k : Nat) : signMul A k A.zero = A.zero := by
  unfold signMul
  split
  · rfl
  · exact ab_neg_zero A

private lemma stasheffInner_eq_zero (A : AbGroup) (m : List A.carrier → A.carrier)
    (xs : List A.carrier) (r : Nat) :
    ∀ maxS : Nat,
      (∀ s : Nat, 1 ≤ s → s ≤ maxS →
        m (xs.take r ++ [m ((xs.drop r).take s)] ++ xs.drop (r + s)) = A.zero) →
      stasheffInner A m xs r maxS = A.zero
  | 0, _ => rfl
  | s + 1, h => by
      change A.add (stasheffInner A m xs r s)
        (signMul A (r * (s + 1) + (xs.length - r - (s + 1)))
          (m (xs.take r ++ [m ((xs.drop r).take (s + 1))] ++ xs.drop (r + (s + 1))))) = A.zero
      rw [stasheffInner_eq_zero A m xs r s (fun k hk1 hk2 => h k hk1 (Nat.le_succ_of_le hk2)),
          h (s + 1) (Nat.succ_pos s) (Nat.le_refl (s + 1)), signMul_zero, A.zero_add]

private lemma stasheffOuter_eq_zero (A : AbGroup) (m : List A.carrier → A.carrier)
    (xs : List A.carrier) :
    ∀ maxR : Nat,
      (∀ r s : Nat, r < maxR → 1 ≤ s → s ≤ xs.length - r →
        m (xs.take r ++ [m ((xs.drop r).take s)] ++ xs.drop (r + s)) = A.zero) →
      stasheffOuter A m xs maxR = A.zero
  | 0, _ => rfl
  | r + 1, h => by
      change A.add (stasheffOuter A m xs r) (stasheffInner A m xs r (xs.length - r)) = A.zero
      rw [stasheffOuter_eq_zero A m xs r (fun r' s hr' hs1 hs2 => h r' s (Nat.lt_succ_of_lt hr') hs1 hs2),
          stasheffInner_eq_zero A m xs r (xs.length - r) (fun s hs1 hs2 => h r s (Nat.lt_succ_self r) hs1 hs2),
          A.zero_add]

private lemma mem_middle {α : Type} (l1 l2 : List α) (x : α) : x ∈ l1 ++ [x] ++ l2 := by
  induction l1 with
  | nil => exact List.Mem.head l2
  | cons a t ih => exact List.Mem.tail a ih

private lemma dgOp_eq_zero_of_len (D : DgAlg) :
    ∀ zs : List D.G.A.carrier, 3 ≤ zs.length → dgOp D zs = D.G.A.zero
  | [], h => False.elim (by dsimp [List.length] at h; omega)
  | [_], h => False.elim (by dsimp [List.length] at h; omega)
  | [_, _], h => False.elim (by dsimp [List.length] at h; omega)
  | _ :: _ :: _ :: _, _ => rfl

private lemma dgOp_zero_arg (D : DgAlg) (xs : List D.G.A.carrier) (h : D.G.A.zero ∈ xs) :
    dgOp D xs = D.G.A.zero := by
  match xs with
  | [] => cases h
  | [x] =>
    cases h with
    | head => exact D.d_zero
    | tail _ h' => cases h'
  | [x, y] =>
    cases h with
    | head => exact D.mul_zero_left y
    | tail _ h' =>
      cases h' with
      | head => exact D.mul_zero_right x
      | tail _ h'' => cases h''
  | _ :: _ :: _ :: _ => rfl

private lemma dgOp_deg (D : DgAlg) :
    ∀ (ds : List Int) (xs : List D.G.A.carrier),
      HasDegrees D.G ds xs → D.G.inDeg (listSum ds + 2 - (xs.length : Int)) (dgOp D xs)
  | [], [], _ => D.G.zero_inDeg _
  | [d], [x], h => by
      have hd : listSum [d] + 2 - (([x] : List D.G.A.carrier).length : Int) = d + 1 := by
        change (d + 0) + 2 - 1 = d + 1
        omega
      rw [hd]
      exact D.d_deg d x h.1
  | [d1, d2], [x, y], h => by
      have hd : listSum [d1, d2] + 2 - (([x, y] : List D.G.A.carrier).length : Int) = d1 + d2 := by
        change (d1 + (d2 + 0)) + 2 - 2 = d1 + d2
        omega
      rw [hd]
      exact D.mul_deg d1 d2 x y h.1 h.2.1
  | _ :: _ :: _ :: _, _ :: _ :: _ :: _, _ => D.G.zero_inDeg _
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | [_], _ :: _ :: _, h => False.elim h.2
  | _ :: _ :: _, [_], h => False.elim h.2
  | [_, _], _ :: _ :: _ :: _, h => False.elim h.2.2
  | _ :: _ :: _ :: _, [_, _], h => False.elim h.2.2

private lemma dgOp_stasheff (D : DgAlg) (xs : List D.G.A.carrier) (hlen : 1 ≤ xs.length) :
    stasheffSum D.G.A (dgOp D) xs = D.G.A.zero := by
  match xs with
  | [] => exact False.elim (Nat.not_lt_zero 0 hlen)
  | [x] =>
    change D.G.A.add D.G.A.zero (D.G.A.add D.G.A.zero (D.d (D.d x))) = D.G.A.zero
    rw [D.d_sq x, D.G.A.zero_add, D.G.A.zero_add]
  | [x, y] =>
    change D.G.A.add
      (D.G.A.add D.G.A.zero
        (D.G.A.add (D.G.A.add D.G.A.zero (D.G.A.neg (D.mul (D.d x) y))) (D.d (D.mul x y))))
      (D.G.A.add D.G.A.zero (D.G.A.neg (D.mul x (D.d y)))) = D.G.A.zero
    rw [D.G.A.zero_add, D.G.A.zero_add, D.G.A.zero_add, D.leibniz x y]
    rw [← D.G.A.add_assoc, D.G.A.neg_add_cancel, D.G.A.zero_add,
        D.G.A.add_comm (D.mul x (D.d y)), D.G.A.neg_add_cancel]
  | [x, y, z] =>
    dsimp [stasheffSum, stasheffOuter, stasheffInner, signMul, dgOp, List.take, List.drop]
    rw [D.d_zero, D.G.A.zero_add, D.G.A.zero_add, D.G.A.zero_add,
        D.G.A.add_zero, D.G.A.zero_add, D.G.A.add_zero, D.mul_assoc x y z, D.G.A.neg_add_cancel]
  | a :: b :: c :: d :: rest =>
    apply stasheffOuter_eq_zero
    intro r s hr hs1 hs2
    have hys : 4 ≤ (a :: b :: c :: d :: rest).length := by
      change 4 ≤ rest.length + 1 + 1 + 1 + 1
      omega
    have hinner_len : (((a :: b :: c :: d :: rest).drop r).take s).length = s := by
      rw [List.length_take, List.length_drop]
      omega
    have houter_len :
        ((a :: b :: c :: d :: rest).take r ++
          [dgOp D (((a :: b :: c :: d :: rest).drop r).take s)] ++
          (a :: b :: c :: d :: rest).drop (r + s)).length =
        (a :: b :: c :: d :: rest).length + 1 - s := by
      rw [List.length_append, List.length_append, List.length_take, List.length_drop]
      change min r (a :: b :: c :: d :: rest).length + 1 +
          ((a :: b :: c :: d :: rest).length - (r + s)) =
        (a :: b :: c :: d :: rest).length + 1 - s
      omega
    cases Nat.lt_or_ge s 3 with
    | inl hlt =>
      apply dgOp_eq_zero_of_len D
      omega
    | inr hge =>
      have hinner0 : dgOp D (((a :: b :: c :: d :: rest).drop r).take s) = D.G.A.zero := by
        apply dgOp_eq_zero_of_len D
        omega
      rw [hinner0]
      exact dgOp_zero_arg D _ (mem_middle _ _ _)

private lemma hasDegrees_ge_or_zero (G : GradedAb) (a b : Int) (hbnd : IsBoundedIn G a b) :
    ∀ (ds : List Int) (xs : List G.A.carrier),
      HasDegrees G ds xs →
      G.A.zero ∈ xs ∨ (xs.length : Int) * a ≤ listSum ds
  | [], [], _ => Or.inr (by change (0 : Int) * a ≤ 0; rw [Int.zero_mul]; exact Int.le_refl 0)
  | d :: ds, x :: xs, ⟨hdx, hrest⟩ => by
      if hlt : d < a then
        left
        have hx0 : x = G.A.zero := hbnd d x (Or.inl hlt) hdx
        rw [hx0]
        exact List.Mem.head xs
      else
        cases hasDegrees_ge_or_zero G a b hbnd ds xs hrest with
        | inl hmem => exact Or.inl (List.Mem.tail x hmem)
        | inr hsum =>
          right
          change (((xs.length + 1 : Nat) : Int) * a) ≤ d + listSum ds
          have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
          rw [hcast, Int.add_mul, Int.one_mul]
          omega
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private lemma hasDegrees_le_or_zero (G : GradedAb) (a b : Int) (hbnd : IsBoundedIn G a b) :
    ∀ (ds : List Int) (xs : List G.A.carrier),
      HasDegrees G ds xs →
      G.A.zero ∈ xs ∨ listSum ds ≤ (xs.length : Int) * b
  | [], [], _ => Or.inr (by change 0 ≤ (0 : Int) * b; rw [Int.zero_mul]; exact Int.le_refl 0)
  | d :: ds, x :: xs, ⟨hdx, hrest⟩ => by
      if hlt : b < d then
        left
        have hx0 : x = G.A.zero := hbnd d x (Or.inr hlt) hdx
        rw [hx0]
        exact List.Mem.head xs
      else
        cases hasDegrees_le_or_zero G a b hbnd ds xs hrest with
        | inl hmem => exact Or.inl (List.Mem.tail x hmem)
        | inr hsum =>
          right
          change d + listSum ds ≤ (((xs.length + 1 : Nat) : Int) * b)
          have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
          rw [hcast, Int.add_mul, Int.one_mul]
          omega
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private lemma prodFst_eq_zero_of_mem :
    ∀ (xs : List (Int × Int)) (p : Int × Int), p ∈ xs → p.1 = 0 → prodFst xs = 0
  | [], _, h, _ => False.elim (by cases h)
  | x :: xs, p, h, hp1 => by
      cases h with
      | head =>
        change x.1 * prodFst xs = 0
        rw [hp1, Int.zero_mul]
      | tail _ h' =>
        change x.1 * prodFst xs = 0
        rw [prodFst_eq_zero_of_mem xs p h' hp1, Int.mul_zero]

private lemma infMassey_all_deg1_or_zero :
    ∀ (ds : List Int) (xs : List (Int × Int)),
      HasDegrees deg12Graded ds xs →
      prodFst xs = 0 ∨ listSum ds = (xs.length : Int)
  | [], [], _ => Or.inr rfl
  | d :: ds, x :: xs, ⟨hdx, hrest⟩ => by
      rcases hdx with ⟨hd1, _⟩ | ⟨_, hx1⟩ | ⟨hx1, _⟩
      · cases infMassey_all_deg1_or_zero ds xs hrest with
        | inl h0 =>
          left
          change x.1 * prodFst xs = 0
          rw [h0, Int.mul_zero]
        | inr hsum =>
          right
          change d + listSum ds = ((xs.length + 1 : Nat) : Int)
          omega
      · left
        change x.1 * prodFst xs = 0
        rw [hx1, Int.zero_mul]
      · left
        change x.1 * prodFst xs = 0
        rw [hx1, Int.zero_mul]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private def infMassey_alg : AInfAlg deg12Graded where
  m := infMasseyOp
  m_zero_arg := fun xs hmem => by
    unfold infMasseyOp
    split
    · rfl
    · have h0 : prodFst xs = 0 := prodFst_eq_zero_of_mem xs (0, 0) hmem rfl
      rw [h0]
      rfl
  m_deg := fun ds xs hdeg => by
    unfold infMasseyOp
    split
    · exact deg12Graded.zero_inDeg _
    · cases infMassey_all_deg1_or_zero ds xs hdeg with
      | inl h0 =>
        rw [h0]
        exact deg12Graded.zero_inDeg _
      | inr hsum =>
        right; left
        refine ⟨?_, rfl⟩
        have hsum' : listSum ds = (xs.length : Int) := hsum
        rw [hsum']
        omega
  stasheff := fun xs _ => by
    apply stasheffOuter_eq_zero
    intro r s _ _ _
    let inner : deg12Graded.A.carrier := infMasseyOp ((xs.drop r).take s)
    have hinner1 : inner.1 = 0 := by
      change (infMasseyOp ((xs.drop r).take s)).1 = 0
      unfold infMasseyOp
      split <;> rfl
    change infMasseyOp (xs.take r ++ [inner] ++ xs.drop (r + s)) = (0, 0)
    unfold infMasseyOp
    split
    · rfl
    · have hmem : inner ∈ xs.take r ++ [inner] ++ xs.drop (r + s) := mem_middle _ _ _
      have h0 : prodFst (xs.take r ++ [inner] ++ xs.drop (r + s)) = 0 :=
        prodFst_eq_zero_of_mem _ inner hmem hinner1
      rw [h0]

private lemma prodFst_replicate_one :
    ∀ n : Nat, prodFst (List.replicate n ((1 : Int), (0 : Int))) = 1
  | 0 => rfl
  | n + 1 => by
      change (1 : Int) * prodFst (List.replicate n (1, 0)) = 1
      rw [prodFst_replicate_one n, Int.one_mul]

private lemma hasDegrees_replicate_e1 :
    ∀ n : Nat, HasDegrees deg12Graded (List.replicate n 1) (List.replicate n ((1 : Int), (0 : Int)))
  | 0 => trivial
  | n + 1 => ⟨Or.inl ⟨rfl, rfl⟩, hasDegrees_replicate_e1 n⟩

end OMA.P_mo_288054

theorem OMA.solution : type_of% @OMA.S_mo_288054.main := by
  open OMA.S_mo_288054 OMA.P_mo_288054 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D
    refine ⟨dgOp_deg D, dgOp_stasheff D, ?_⟩
    intro a b hbnd
    let B : AInfAlg D.G :=
      { m := dgOp D
        m_zero_arg := dgOp_zero_arg D
        m_deg := dgOp_deg D
        stasheff := dgOp_stasheff D }
    have hcut : IsAFinCutoff B 2 := by
      intro ds xs _ hlen
      exact dgOp_eq_zero_of_len D xs hlen
    exact ⟨B, rfl, hcut, ⟨⟨a, b, hbnd⟩, ⟨2, hcut⟩⟩⟩
  · intro G B a b ha hbnd
    have hvan : ∀ (ds : List Int) (xs : List G.A.carrier),
        HasDegrees G ds xs → b < (xs.length : Int) * (a - 1) + 2 → B.m xs = G.A.zero := by
      intro ds xs hdeg hgt
      cases hasDegrees_ge_or_zero G a b hbnd ds xs hdeg with
      | inl hmem => exact B.m_zero_arg xs hmem
      | inr hsum =>
        have hout_gt : b < listSum ds + 2 - (xs.length : Int) := by
          have hmul : (xs.length : Int) * (a - 1) = (xs.length : Int) * a - (xs.length : Int) := by
            rw [Int.mul_sub, Int.mul_one]
          omega
        exact hbnd _ (B.m xs) (Or.inr hout_gt) (B.m_deg ds xs hdeg)
    refine ⟨hvan, ⟨⟨a, b, hbnd⟩, ?_⟩⟩
    refine ⟨Int.toNat (b - 2) + 1, ?_⟩
    intro ds xs hdeg hlen
    apply hvan ds xs hdeg
    have ha1 : (1 : Int) ≤ a - 1 := by omega
    have hle : (xs.length : Int) * 1 ≤ (xs.length : Int) * (a - 1) :=
      Int.mul_le_mul_of_nonneg_left ha1 (by omega)
    omega
  · intro G B a b hb hbnd
    have hvan : ∀ (ds : List Int) (xs : List G.A.carrier),
        HasDegrees G ds xs → 2 - (xs.length : Int) * (1 - b) < a → B.m xs = G.A.zero := by
      intro ds xs hdeg hlt
      cases hasDegrees_le_or_zero G a b hbnd ds xs hdeg with
      | inl hmem => exact B.m_zero_arg xs hmem
      | inr hsum =>
        have hout_lt : listSum ds + 2 - (xs.length : Int) < a := by
          have hmul : (xs.length : Int) * (1 - b) = (xs.length : Int) - (xs.length : Int) * b := by
            rw [Int.mul_sub, Int.mul_one]
          omega
        exact hbnd _ (B.m xs) (Or.inl hout_lt) (B.m_deg ds xs hdeg)
    refine ⟨hvan, ⟨⟨a, b, hbnd⟩, ?_⟩⟩
    refine ⟨Int.toNat (2 - a) + 1, ?_⟩
    intro ds xs hdeg hlen
    apply hvan ds xs hdeg
    have hb1 : (1 : Int) ≤ 1 - b := by omega
    have hle : (xs.length : Int) * 1 ≤ (xs.length : Int) * (1 - b) :=
      Int.mul_le_mul_of_nonneg_left hb1 (by omega)
    omega
  · refine ⟨infMassey_alg, rfl, fun _ => rfl, ?_, ?_⟩
    · intro d p hd hp
      rcases hp with ⟨h1, hp2⟩ | ⟨h2, hp1⟩ | ⟨hp1, hp2⟩
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact Prod.ext hp1 hp2
    · rintro ⟨_, N, hcut⟩
      have hlen_gt : N < (List.replicate (N + 2) ((1 : Int), (0 : Int))).length := by
        rw [List.length_replicate]
        omega
      have h0 := hcut (List.replicate (N + 2) 1) (List.replicate (N + 2) ((1 : Int), (0 : Int)))
        (hasDegrees_replicate_e1 (N + 2)) hlen_gt
      change infMasseyOp (List.replicate (N + 2) ((1 : Int), (0 : Int))) = (0, 0) at h0
      unfold infMasseyOp at h0
      have hlen : ¬ (List.replicate (N + 2) ((1 : Int), (0 : Int))).length < 2 := by
        rw [List.length_replicate]
        omega
      rw [if_neg hlen, prodFst_replicate_one (N + 2)] at h0
      have h10 : (1 : Int) = 0 := congrArg Prod.snd h0
      omega
