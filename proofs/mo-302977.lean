import OMAStatements.S_mo_302977

namespace OMA.P_mo_302977

open OMA.S_mo_302977

/-! ### 1. Pairing, Sequence Coding, and `uncodeSeq (codeSeq l) = l` -/

private theorem pair_succ_zero (a : Nat) : pair (a + 1) 0 = pair 0 a + 1 := by
  unfold pair
  have h1 : (a + 1 + 0) * (a + 1 + 0 + 1) = a * (a + 1) + 2 * (a + 1) := by
    have : (a + 1) * (a + 2) = a * (a + 1) + 2 * (a + 1) := by
      rw [Nat.mul_comm (a + 1) (a + 2), Nat.add_mul]
    simpa only [Nat.add_zero] using this
  rw [h1, Nat.add_zero, Nat.zero_add, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
  omega

private theorem pair_succ_right (a b : Nat) : pair a (b + 1) = pair (a + 1) b + 1 := by
  unfold pair
  have h1 : a + (b + 1) = a + 1 + b := by omega
  rw [h1]
  omega

private theorem unpair_pair_aux : ∀ (s a b : Nat), a + b = s → unpair (pair a b) = (a, b)
  | 0, 0, 0, _ => rfl
  | 0, _ + 1, _, h => by omega
  | 0, 0, _ + 1, h => by omega
  | s + 1, a, 0, h => by
      cases a with
      | zero => omega
      | succ a' =>
        rw [pair_succ_zero]
        unfold unpair
        rw [unpair_pair_aux s 0 a' (by omega)]
  | s + 1, a, b + 1, h => by
      rw [pair_succ_right]
      unfold unpair
      rw [unpair_pair_aux (s + 1) (a + 1) b (by omega)]
termination_by s a b _ => (s, b)

private theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) :=
  unpair_pair_aux (a + b) a b rfl

private theorem pair_le_snd (a b : Nat) : b ≤ pair a b := by
  unfold pair; omega

private theorem uncodeSeqAux_codeSeq : ∀ (l : List Nat) (fuel : Nat),
    codeSeq l ≤ fuel → uncodeSeqAux fuel (codeSeq l) = l
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | x :: xs, 0, h => by
      dsimp only [codeSeq] at h; omega
  | x :: xs, fuel + 1, h => by
      dsimp only [codeSeq] at h ⊢
      unfold uncodeSeqAux
      rw [unpair_pair]
      have hle : codeSeq xs ≤ fuel := by
        have h1 : codeSeq xs ≤ pair x (codeSeq xs) := pair_le_snd x (codeSeq xs)
        omega
      dsimp only
      rw [uncodeSeqAux_codeSeq xs fuel hle]

private theorem uncodeSeq_codeSeq (l : List Nat) : uncodeSeq (codeSeq l) = l :=
  uncodeSeqAux_codeSeq l (codeSeq l) (Nat.le_refl _)

private theorem length_le_codeSeq : ∀ (l : List Nat), l.length ≤ codeSeq l
  | [] => Nat.le_refl 0
  | x :: xs => by
      dsimp only [List.length, codeSeq]
      have ih := length_le_codeSeq xs
      have hle := pair_le_snd x (codeSeq xs)
      omega

/-! ### 2. Part 1: $\kappa$-Suslin Sets, Closed-Projection Equivalence, and Well-Ordered Sets -/

private theorem suslin_iff_closedProd (κ : Type) (A : Real → Prop) :
    IsKappaSuslin κ A ↔ ∃ F : Real → (Nat → κ) → Prop,
      IsClosedProd κ F ∧ ∀ x, A x ↔ ∃ f, F x f := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨fun x f => IsBranch T x f, ?_, hT⟩
    intro x f hcl n
    rcases hcl n with ⟨y, g, heq, hyg⟩
    have hfun : (fun i : Fin n => (y i.val, g i.val)) = (fun i : Fin n => (x i.val, f i.val)) := by
      funext i
      exact Prod.ext (heq i).1 (heq i).2
    rw [← hfun]
    exact hyg n
  · rintro ⟨F, hF, hA⟩
    let T : Tree κ := {
      mem := fun n s => ∃ (y : Real) (g : Nat → κ),
        (∀ i : Fin n, (s i).1 = y i.val ∧ (s i).2 = g i.val) ∧ F y g
      prefix_closed := fun n s ⟨y, g, heq, hyg⟩ =>
        ⟨y, g, fun i => heq (Fin.castSucc i), hyg⟩
    }
    refine ⟨T, fun x => (hA x).trans ⟨?_, ?_⟩⟩
    · rintro ⟨f, hfx⟩
      exact ⟨f, fun n => ⟨x, f, fun _ => ⟨rfl, rfl⟩, hfx⟩⟩
    · rintro ⟨f, hbr⟩
      refine ⟨f, hF x f (fun n => ?_)⟩
      rcases hbr n with ⟨y, g, heq, hyg⟩
      exact ⟨y, g, fun i => ⟨(heq i).1.symm, (heq i).2.symm⟩, hyg⟩

private theorem suslin_map_retract (κ μ : Type) (ι : κ → μ) (ρ : μ → κ)
    (hρι : ∀ a, ρ (ι a) = a) (A : Real → Prop) (hA : IsKappaSuslin κ A) :
    IsKappaSuslin μ A := by
  rcases hA with ⟨T, hT⟩
  let T' : Tree μ := {
    mem := fun n s =>
      (∀ i : Fin n, ι (ρ (s i).2) = (s i).2) ∧
      T.mem n (fun i => ((s i).1, ρ (s i).2))
    prefix_closed := fun n s ⟨himg, hmem⟩ =>
      ⟨fun i => himg (Fin.castSucc i), T.prefix_closed n (fun i => ((s i).1, ρ (s i).2)) hmem⟩
  }
  refine ⟨T', fun x => (hT x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun k => ι (f k), fun n => ⟨fun i => by rw [hρι], ?_⟩⟩
    have heq : (fun i : Fin n => (x i.val, ρ (ι (f i.val)))) = (fun i : Fin n => (x i.val, f i.val)) := by
      funext i; exact Prod.ext rfl (hρι (f i.val))
    rw [heq]; exact hf n
  · rintro ⟨g, hg⟩
    exact ⟨fun k => ρ (g k), fun n => (hg n).2⟩

private theorem suslin_inter_union (κ1 κ2 : Type) (A B : Real → Prop)
    (hA : IsKappaSuslin κ1 A) (hB : IsKappaSuslin κ2 B) :
    IsKappaSuslin (κ1 × κ2) (fun x => A x ∧ B x) ∧
    IsKappaSuslin (Sum κ1 κ2) (fun x => A x ∨ B x) := by
  rcases hA with ⟨T1, hT1⟩
  rcases hB with ⟨T2, hT2⟩
  constructor
  · let Ti : Tree (κ1 × κ2) := {
      mem := fun n s =>
        T1.mem n (fun i => ((s i).1, (s i).2.1)) ∧
        T2.mem n (fun i => ((s i).1, (s i).2.2))
      prefix_closed := fun n s ⟨h1, h2⟩ =>
        ⟨T1.prefix_closed n (fun i => ((s i).1, (s i).2.1)) h1,
         T2.prefix_closed n (fun i => ((s i).1, (s i).2.2)) h2⟩
    }
    refine ⟨Ti, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨hxA, hxB⟩
      rcases (hT1 x).mp hxA with ⟨f1, hf1⟩
      rcases (hT2 x).mp hxB with ⟨f2, hf2⟩
      exact ⟨fun k => (f1 k, f2 k), fun n => ⟨hf1 n, hf2 n⟩⟩
    · rintro ⟨f, hf⟩
      exact ⟨(hT1 x).mpr ⟨fun k => (f k).1, fun n => (hf n).1⟩,
             (hT2 x).mpr ⟨fun k => (f k).2, fun n => (hf n).2⟩⟩
  · let Tu : Tree (Sum κ1 κ2) := {
      mem := fun n s =>
        (∃ t : Fin n → Nat × κ1, (∀ i, s i = ((t i).1, Sum.inl (t i).2)) ∧ T1.mem n t) ∨
        (∃ t : Fin n → Nat × κ2, (∀ i, s i = ((t i).1, Sum.inr (t i).2)) ∧ T2.mem n t)
      prefix_closed := fun n s hs => by
        rcases hs with ⟨t, ht, hmem⟩ | ⟨t, ht, hmem⟩
        · exact Or.inl ⟨fun i => t (Fin.castSucc i), fun i => ht (Fin.castSucc i), T1.prefix_closed n t hmem⟩
        · exact Or.inr ⟨fun i => t (Fin.castSucc i), fun i => ht (Fin.castSucc i), T2.prefix_closed n t hmem⟩
    }
    refine ⟨Tu, fun x => ⟨?_, ?_⟩⟩
    · rintro (hxA | hxB)
      · rcases (hT1 x).mp hxA with ⟨f1, hf1⟩
        exact ⟨fun k => Sum.inl (f1 k), fun n => Or.inl ⟨fun i => (x i.val, f1 i.val), fun _ => rfl, hf1 n⟩⟩
      · rcases (hT2 x).mp hxB with ⟨f2, hf2⟩
        exact ⟨fun k => Sum.inr (f2 k), fun n => Or.inr ⟨fun i => (x i.val, f2 i.val), fun _ => rfl, hf2 n⟩⟩
    · rintro ⟨f, hf⟩
      cases h0 : f 0 with
      | inl a0 =>
        left
        refine (hT1 x).mpr ⟨fun k => match f k with | Sum.inl a => a | Sum.inr _ => a0, fun n => ?_⟩
        rcases hf (n + 1) with ⟨t, ht, hmem⟩ | ⟨t, ht, _⟩
        · have hpre := T1.prefix_closed n t hmem
          have heq : (fun i : Fin n => (x i.val, match f i.val with | Sum.inl a => a | Sum.inr _ => a0)) =
              (fun i : Fin n => t (Fin.castSucc i)) := by
            funext i
            have hi := ht (Fin.castSucc i)
            have h1 : x i.val = (t (Fin.castSucc i)).1 := congrArg Prod.fst hi
            have h2 : f i.val = Sum.inl (t (Fin.castSucc i)).2 := congrArg Prod.snd hi
            rw [h2]; exact Prod.ext h1 rfl
          rw [heq]; exact hpre
        · have hi0 := congrArg Prod.snd (ht ⟨0, Nat.zero_lt_succ n⟩)
          dsimp only at hi0
          rw [h0] at hi0
          exact nomatch hi0
      | inr b0 =>
        right
        refine (hT2 x).mpr ⟨fun k => match f k with | Sum.inr b => b | Sum.inl _ => b0, fun n => ?_⟩
        rcases hf (n + 1) with ⟨t, ht, _⟩ | ⟨t, ht, hmem⟩
        · have hi0 := congrArg Prod.snd (ht ⟨0, Nat.zero_lt_succ n⟩)
          dsimp only at hi0
          rw [h0] at hi0
          exact nomatch hi0
        · have hpre := T2.prefix_closed n t hmem
          have heq : (fun i : Fin n => (x i.val, match f i.val with | Sum.inr b => b | Sum.inl _ => b0)) =
              (fun i : Fin n => t (Fin.castSucc i)) := by
            funext i
            have hi := ht (Fin.castSucc i)
            have h1 : x i.val = (t (Fin.castSucc i)).1 := congrArg Prod.fst hi
            have h2 : f i.val = Sum.inr (t (Fin.castSucc i)).2 := congrArg Prod.snd hi
            rw [h2]; exact Prod.ext h1 rfl
          rw [heq]; exact hpre

private theorem wellOrdered_isKappaSuslin (κ : Type) (A : Real → Prop)
    (hwo : IsWellOrderedIndexed κ A) : IsKappaSuslin κ A := by
  rcases hwo with ⟨enum, henum⟩
  let T : Tree κ := {
    mem := fun n s => ∃ α : κ, ∀ i : Fin n, (s i).1 = enum α i.val ∧ (s i).2 = α
    prefix_closed := fun n s ⟨α, hα⟩ => ⟨α, fun i => hα (Fin.castSucc i)⟩
  }
  refine ⟨T, fun x => (henum x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨α, rfl⟩
    exact ⟨fun _ => α, fun _ => ⟨α, fun _ => ⟨rfl, rfl⟩⟩⟩
  · rintro ⟨f, hf⟩
    refine ⟨f 0, funext fun k => ?_⟩
    rcases hf (k + 1) with ⟨α, hα⟩
    have h0 : f 0 = α := (hα ⟨0, Nat.zero_lt_succ k⟩).2
    have hk : x k = enum α k := (hα ⟨k, Nat.lt_succ_self k⟩).1
    rw [h0, ← hk]

private theorem surj_all_suslin (κ : Type)
    (hsurj : ∃ enum : κ → Real, ∀ x : Real, ∃ α : κ, enum α = x)
    (A : Real → Prop) : IsKappaSuslin κ A := by
  rcases hsurj with ⟨enum, henum⟩
  let T : Tree κ := {
    mem := fun n s => ∃ α : κ, A (enum α) ∧ ∀ i : Fin n, (s i).1 = enum α i.val ∧ (s i).2 = α
    prefix_closed := fun n s ⟨α, hAα, hα⟩ => ⟨α, hAα, fun i => hα (Fin.castSucc i)⟩
  }
  refine ⟨T, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    rcases henum x with ⟨α, rfl⟩
    exact ⟨fun _ => α, fun _ => ⟨α, hx, fun _ => ⟨rfl, rfl⟩⟩⟩
  · rintro ⟨f, hf⟩
    rcases hf 1 with ⟨α0, hAα0, hα0⟩
    have hf0 : f 0 = α0 := (hα0 ⟨0, Nat.zero_lt_succ 0⟩).2
    have hxeq : enum α0 = x := by
      funext k
      rcases hf (k + 1) with ⟨αk, _, hαk⟩
      have h0 : f 0 = αk := (hαk ⟨0, Nat.zero_lt_succ k⟩).2
      have hk : x k = enum αk k := (hαk ⟨k, Nat.lt_succ_self k⟩).1
      rw [← hf0, h0, ← hk]
    rw [← hxeq]; exact hAα0

/-! ### 3. Part 2: Projective Hierarchy, Universal $\mathbf{\Sigma}^1_2$ Set, and Inconsistency of $(\ast)$ with AC -/

private theorem sigma11_imp_sigma12 (A : Real → Prop) (hA : IsSigma11 A) : IsSigma12 A := by
  rcases hA with ⟨T2, hT2⟩
  let T3 : DecTree3 := {
    mem := fun n s =>
      match n with
      | 0 => true
      | k + 1 =>
          let m := (s ⟨0, Nat.zero_lt_succ k⟩).2.2
          if hle : m ≤ k + 1 then
            !(T2.mem m (fun i => ((s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩).1,
                                  (s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩).2.1)))
          else
            true
    prefix_closed := fun n s hs => by
      cases n with
      | zero => rfl
      | succ k =>
        dsimp only at hs ⊢
        have h0 : (s (Fin.castSucc ⟨0, Nat.zero_lt_succ k⟩)).2.2 = (s ⟨0, Nat.zero_lt_succ (k + 1)⟩).2.2 := rfl
        by_cases hle1 : (s (Fin.castSucc ⟨0, Nat.zero_lt_succ k⟩)).2.2 ≤ k + 1
        · have hle2 : (s ⟨0, Nat.zero_lt_succ (k + 1)⟩).2.2 ≤ k + 2 := Nat.le_succ_of_le (h0 ▸ hle1)
          rw [dif_pos hle1]
          rw [dif_pos hle2] at hs
          exact hs
        · rw [dif_neg hle1]
  }
  refine ⟨T3, fun x => (hT2 x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rintro ⟨z, hz⟩
    have hstep := hz (z 0 + 1)
    dsimp only [T3] at hstep
    rw [dif_pos (Nat.le_succ (z 0))] at hstep
    have htrue := hy (z 0)
    rw [htrue] at hstep
    exact Bool.noConfusion hstep
  · rintro ⟨y, hny⟩
    refine ⟨y, fun m => ?_⟩
    cases hval : T2.mem m (fun i => (x i.val, y i.val)) with
    | true => rfl
    | false =>
      exfalso
      apply hny
      refine ⟨fun _ => m, fun n => ?_⟩
      cases n with
      | zero => rfl
      | succ k =>
        dsimp only [T3]
        by_cases hle : m ≤ k + 1
        · rw [dif_pos hle, hval]; rfl
        · rw [dif_neg hle]

private theorem pi11_imp_sigma12 (A : Real → Prop) (hA : IsPi11 A) : IsSigma12 A := by
  rcases hA with ⟨B, ⟨T2, hT2⟩, hAB⟩
  let T3 : DecTree3 := {
    mem := fun n s => T2.mem n (fun i => ((s i).1, (s i).2.2))
    prefix_closed := fun n s hs => T2.prefix_closed n (fun i => ((s i).1, (s i).2.2)) hs
  }
  refine ⟨T3, fun x => (hAB x).trans ⟨?_, ?_⟩⟩
  · intro hnotB
    refine ⟨fun _ => 0, ?_⟩
    rintro ⟨z, hz⟩
    exact hnotB ((hT2 x).mpr ⟨z, hz⟩)
  · rintro ⟨_, hnz⟩ hxB
    rcases (hT2 x).mp hxB with ⟨z, hz⟩
    exact hnz ⟨z, hz⟩

private def decodeTriple (m : Nat) : Nat × Nat × Nat :=
  let p := unpair m
  let q := unpair p.2
  (p.1, q.1, q.2)

private theorem decodeTriple_encode (a b c : Nat) :
    decodeTriple (pair a (pair b c)) = (a, b, c) := by
  dsimp only [decodeTriple]
  rw [unpair_pair]
  dsimp only
  rw [unpair_pair]

private def realOfDecTree3 (T : DecTree3) : Real :=
  fun m =>
    let l := uncodeSeq m
    if T.mem l.length (fun i => decodeTriple (l.get i)) = true then 0 else 1

private theorem decTree3OfReal_realOfDecTree3 (T : DecTree3) (n : Nat)
    (s : Fin n → Nat × Nat × Nat) :
    (decTree3OfReal (realOfDecTree3 T)).mem n s = T.mem n s := by
  have hprefix : ∀ (k : Nat) (hk : k ≤ n),
      realOfDecTree3 T (codePrefix3 k (fun i : Fin k => s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)) =
      if T.mem k (fun i : Fin k => s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) = true then 0 else 1 := by
    intro k hk
    unfold realOfDecTree3 codePrefix3
    rw [uncodeSeq_codeSeq]
    let l := (List.finRange k).map (fun i : Fin k =>
      pair (s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).1
        (pair (s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).2.1
              (s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).2.2))
    have hlen : l.length = k := by simp [l]
    have hval : T.mem l.length (fun i => decodeTriple (l.get i)) =
        T.mem k (fun i : Fin k => s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) := by
      have hheq : ∀ (m : Nat) (hm : m = k)
          (f : Fin m → Nat × Nat × Nat) (g : Fin k → Nat × Nat × Nat),
          (∀ i : Fin m, f i = g ⟨i.val, hm ▸ i.isLt⟩) → T.mem m f = T.mem k g := by
        intro m hm f g hfg
        subst hm
        congr 1
        funext i
        exact hfg i
      apply hheq l.length hlen
      intro i
      dsimp only [l]
      rw [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
      exact decodeTriple_encode _ _ _
    dsimp only
    rw [hval]
  have hdown : ∀ (m : Nat) (hm : m ≤ n),
      T.mem m (fun i => s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) = true →
      ∀ (k : Nat) (hkm : k ≤ m),
        T.mem k (fun i => s ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans hkm hm)⟩) = true := by
    intro m
    induction m with
    | zero =>
      intro hm h0 k hkm
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
      subst hk0
      exact h0
    | succ m ih =>
      intro hm hsucc k hkm
      cases Nat.eq_or_lt_of_le hkm with
      | inl heq =>
        subst heq
        exact hsucc
      | inr hlt =>
        have hkm' : k ≤ m := Nat.le_of_lt_succ hlt
        have hpre := T.prefix_closed m (fun i => s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) hsucc
        exact ih (Nat.le_of_succ_le hm) hpre k hkm'
  cases hT : T.mem n s with
  | true =>
    dsimp only [decTree3OfReal]
    rw [List.all_eq_true]
    intro k _
    have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    rw [hprefix k.val hk]
    have hsub : T.mem k.val (fun i => s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) = true :=
      hdown n (Nat.le_refl n) hT k.val hk
    rw [if_pos hsub]; rfl
  | false =>
    cases hD : (decTree3OfReal (realOfDecTree3 T)).mem n s with
    | false => rfl
    | true =>
      exfalso
      dsimp only [decTree3OfReal] at hD
      rw [List.all_eq_true] at hD
      have hlast := hD ⟨n, Nat.lt_succ_self n⟩ (List.mem_finRange ⟨n, Nat.lt_succ_self n⟩)
      rw [hprefix n (Nat.le_refl n)] at hlast
      have hsn : (fun i : Fin n => s ⟨i.val, i.isLt⟩) = s := by
        funext i; rfl
      rw [hsn, hT] at hlast
      exact Bool.noConfusion hlast

private theorem univSigma12_universal (A : Real → Prop) (hA : IsSigma12 A) :
    ∃ c : Real, ∀ x : Real, A x ↔ univSigma12 c x := by
  rcases hA with ⟨T, hT⟩
  refine ⟨realOfDecTree3 T, fun x => (hT x).trans ?_⟩
  unfold univSigma12
  have hbr : ∀ y z, IsDecBranch3 T x y z ↔ IsDecBranch3 (decTree3OfReal (realOfDecTree3 T)) x y z := by
    intro y z
    constructor
    · intro h n; rw [decTree3OfReal_realOfDecTree3]; exact h n
    · intro h n; rw [← decTree3OfReal_realOfDecTree3]; exact h n
  constructor
  · rintro ⟨y, hny⟩
    exact ⟨y, fun ⟨z, hz⟩ => hny ⟨z, (hbr y z).mpr hz⟩⟩
  · rintro ⟨y, hny⟩
    exact ⟨y, fun ⟨z, hz⟩ => hny ⟨z, (hbr y z).mp hz⟩⟩

private theorem diagPi12_not_sigma12 : ¬ IsSigma12 diagPi12 := by
  intro h
  rcases univSigma12_universal diagPi12 h with ⟨c, hc⟩
  have hcc := hc c
  unfold diagPi12 at hcc
  have hnot : ¬ univSigma12 c c := fun hu => (hcc.mpr hu) hu
  exact hnot (hcc.mp hnot)

private theorem theoryStar_refutes_surj (κ : Type) (hstar : TheoryStar κ) :
    ¬ ∃ enum : κ → Real, ∀ x : Real, ∃ α : κ, enum α = x :=
  fun hsurj => diagPi12_not_sigma12 (hstar diagPi12 (surj_all_suslin κ hsurj diagPi12))

private theorem theoryStar_refutes_wo (κ : Type) (hstar : TheoryStar κ)
    (A : Real → Prop) (hnot : ¬ IsSigma12 A) : ¬ IsWellOrderedIndexed κ A :=
  fun hwo => hnot (hstar A (wellOrdered_isKappaSuslin κ A hwo))

/-! ### 4. Part 3: Well-Foundedness of `WOrdLt` and Shoenfield Tree Representation -/

private inductive WOrdSub : WOrd → WOrd → Prop where
  | succ (a : WOrd) : WOrdSub a (WOrd.succ a)
  | lim (f : Nat → WOrd) (n : Nat) : WOrdSub (f n) (WOrd.lim f)

private theorem acc_WOrdSub : ∀ a : WOrd, Acc WOrdSub a
  | WOrd.zero => Acc.intro _ (fun _ h => nomatch h)
  | WOrd.succ a => Acc.intro _ (fun _ h => by cases h; exact acc_WOrdSub a)
  | WOrd.lim f => Acc.intro _ (fun _ h => by cases h with | lim _ n => exact acc_WOrdSub (f n))

private theorem acc_WOrdLt_step : ∀ {x y : WOrd}, WOrdLt x y →
    (∀ z, WOrdSub z y → Acc WOrdLt z) → Acc WOrdLt x := by
  intro x y hxy
  induction hxy with
  | step_succ u => intro hy; exact hy u (WOrdSub.succ u)
  | step_lim f n => intro hy; exact hy (f n) (WOrdSub.lim f n)
  | trans h1 _ _ ih2 => intro hy; exact (ih2 hy).inv h1

private theorem acc_WOrdLt_of_sub {b : WOrd} (hb : Acc WOrdSub b) : Acc WOrdLt b := by
  induction hb with
  | intro b _ ih =>
    exact Acc.intro b (fun a hab => acc_WOrdLt_step hab ih)

private theorem wf_WOrdLt : WellFounded WOrdLt :=
  WellFounded.intro (fun a => acc_WOrdLt_of_sub (acc_WOrdSub a))

private def rankOfAcc (T : DecTree3) (x y : Real) :
    ∀ (u : List Nat), Acc (treeStep T x y) u → WOrd :=
  fun u hacc =>
    Acc.rec (motive := fun _ _ => WOrd)
      (fun u _ ih =>
        WOrd.lim (fun a =>
          if h : T.mem (u.length + 1) (fun i =>
              (x i.val, y i.val, (u ++ [a]).get ⟨i.val, by rw [List.length_append, List.length_singleton]; exact i.isLt⟩)) = true then
            WOrd.succ (ih (u ++ [a]) ⟨a, rfl, h⟩)
          else
            WOrd.zero))
      hacc

private theorem rankOfAcc_lt (T : DecTree3) (x y : Real)
    (u : List Nat) (hacc : Acc (treeStep T x y) u) (a : Nat)
    (h : T.mem (u.length + 1) (fun i =>
      (x i.val, y i.val, (u ++ [a]).get ⟨i.val, by rw [List.length_append, List.length_singleton]; exact i.isLt⟩)) = true) :
    WOrdLt (rankOfAcc T x y (u ++ [a]) (hacc.inv ⟨a, rfl, h⟩)) (rankOfAcc T x y u hacc) := by
  cases hacc with
  | intro _ hsub =>
    have hstep : rankOfAcc T x y u (Acc.intro u hsub) =
        WOrd.lim (fun a' =>
          if h' : T.mem (u.length + 1) (fun i =>
              (x i.val, y i.val, (u ++ [a']).get ⟨i.val, by rw [List.length_append, List.length_singleton]; exact i.isLt⟩)) = true then
            WOrd.succ (rankOfAcc T x y (u ++ [a']) (hsub (u ++ [a']) ⟨a', rfl, h'⟩))
          else
            WOrd.zero) := rfl
    rw [hstep]
    have hlim := WOrdLt.step_lim
      (fun a' =>
        if h' : T.mem (u.length + 1) (fun i =>
            (x i.val, y i.val, (u ++ [a']).get ⟨i.val, by rw [List.length_append, List.length_singleton]; exact i.isLt⟩)) = true then
          WOrd.succ (rankOfAcc T x y (u ++ [a']) (hsub (u ++ [a']) ⟨a', rfl, h'⟩))
        else
          WOrd.zero) a
    rw [dif_pos h] at hlim
    exact WOrdLt.trans (WOrdLt.step_succ _) hlim

private theorem wf_treeStep_no_branch (T : DecTree3) (x y : Real)
    (hwf : WellFounded (treeStep T x y)) : ¬ ∃ z : Real, IsDecBranch3 T x y z := by
  rintro ⟨z, hz⟩
  have haux : ∀ u : List Nat, Acc (treeStep T x y) u →
      ∀ n : Nat, u = (List.finRange n).map (fun i : Fin n => z i.val) → False := by
    intro u hacc
    induction hacc with
    | intro u _ ih =>
      intro n hu
      let v := (List.finRange (n + 1)).map (fun i : Fin (n + 1) => z i.val)
      have hv_eq : v = u ++ [z n] := by
        rw [hu]
        apply List.ext_getElem
        · simp [v]
        · intro k h1 h2
          by_cases hk : k < n
          · rw [List.getElem_append_left (by simp [hk])]
            simp [v]
          · have hkn : k = n := by simp [v] at h1; omega
            subst hkn
            rw [List.getElem_append_right (by simp)]
            simp [v]
      have hlen : u.length = n := by rw [hu]; simp
      have hstep : treeStep T x y v u := by
        refine ⟨z n, hv_eq, ?_⟩
        have hmem := hz (n + 1)
        have htr : ∀ (m : Nat) (hm : m = n + 1)
            (f : Fin m → Nat × Nat × Nat) (g : Fin (n + 1) → Nat × Nat × Nat),
            (∀ i : Fin m, f i = g ⟨i.val, hm ▸ i.isLt⟩) → T.mem m f = T.mem (n + 1) g := by
          intro m hm f g hfg; subst hm; congr 1; funext i; exact hfg i
        rw [htr (u.length + 1) (by omega) _ (fun i : Fin (n + 1) => (x i.val, y i.val, z i.val))]
        · exact hmem
        · intro i
          have hget : (u ++ [z n]).get ⟨i.val, by rw [List.length_append, List.length_singleton]; exact i.isLt⟩ = z i.val := by
            rw [List.get_eq_getElem]
            have hltv : i.val < v.length := by rw [hv_eq, List.length_append, List.length_singleton]; exact i.isLt
            have heq_elem : (u ++ [z n])[i.val]'(by rw [List.length_append, List.length_singleton]; exact i.isLt) = v[i.val]'hltv := by
              have htrans : ∀ (l1 l2 : List Nat) (h12 : l1 = l2) (k : Nat) (hk1 : k < l1.length) (hk2 : k < l2.length),
                  l1[k]'hk1 = l2[k]'hk2 := by
                intro l1 l2 h12; subst h12; intro _ _ _; rfl
              exact htrans (u ++ [z n]) v hv_eq.symm i.val _ hltv
            rw [heq_elem]
            simp [v]
          exact Prod.ext rfl (Prod.ext rfl hget)
      exact ih v hstep (n + 1) rfl
  exact haux [] (hwf.apply []) 0 rfl

private theorem shoenfieldTree_correct (T : DecTree3) (x : Real) :
    (treeProj (shoenfieldTree T) x ↔ ∃ y : Real, WellFounded (treeStep T x y)) ∧
    (treeProj (shoenfieldTree T) x → ∃ y : Real, ¬ ∃ z : Real, IsDecBranch3 T x y z) := by
  have hiff : treeProj (shoenfieldTree T) x ↔ ∃ y : Real, WellFounded (treeStep T x y) := by
    constructor
    · rintro ⟨f, hf⟩
      let y : Real := fun k => (f k).1
      refine ⟨y, WellFounded.intro fun u => ?_⟩
      have hgen : ∀ w : WOrd, ∀ u : List Nat, (f (codeSeq u)).2 = w → Acc (treeStep T x y) u := by
        intro w
        refine WellFounded.induction
          (C := fun w => ∀ u : List Nat, (f (codeSeq u)).2 = w → Acc (treeStep T x y) u)
          wf_WOrdLt w ?_
        intro w ih u hu
        refine Acc.intro u fun v hvu => ?_
        rcases hvu with ⟨a, rfl, hmem⟩
        let N := Nat.max (codeSeq u) (codeSeq (u ++ [a])) + 1
        have hi : codeSeq u < N := Nat.lt_succ_of_le (Nat.le_max_left _ _)
        have hj : codeSeq (u ++ [a]) < N := Nat.lt_succ_of_le (Nat.le_max_right _ _)
        have hlen_le : (uncodeSeq (codeSeq (u ++ [a]))).length ≤ N := by
          rw [uncodeSeq_codeSeq]
          exact Nat.le_trans (length_le_codeSeq (u ++ [a])) (Nat.le_of_lt hj)
        have hbrN := hf N ⟨codeSeq u, hi⟩ ⟨codeSeq (u ++ [a]), hj⟩ a
          (by rw [uncodeSeq_codeSeq, uncodeSeq_codeSeq]) hlen_le
        have hmem' : T.mem (uncodeSeq (codeSeq (u ++ [a]))).length
            (fun k => (x k.val, y k.val, (uncodeSeq (codeSeq (u ++ [a]))).get k)) = true := by
          have htr : ∀ (l1 l2 : List Nat), l1 = l2 →
              T.mem l1.length (fun k => (x k.val, y k.val, l1.get k)) =
              T.mem l2.length (fun k => (x k.val, y k.val, l2.get k)) := by
            intro l1 l2 h; subst h; rfl
          rw [htr (uncodeSeq (codeSeq (u ++ [a]))) (u ++ [a]) (uncodeSeq_codeSeq _)]
          have htr2 : ∀ (m : Nat) (hm : m = u.length + 1)
              (f1 : Fin m → Nat × Nat × Nat) (f2 : Fin (u.length + 1) → Nat × Nat × Nat),
              (∀ k : Fin m, f1 k = f2 ⟨k.val, hm ▸ k.isLt⟩) → T.mem m f1 = T.mem (u.length + 1) f2 := by
            intro m hm f1 f2 hfg; subst hm; congr 1; funext k; exact hfg k
          rw [htr2 (u ++ [a]).length (by simp) (fun k => (x k.val, y k.val, (u ++ [a]).get k)) (fun i => (x i.val, y i.val, (u ++ [a]).get ⟨i.val, by rw [List.length_append, List.length_singleton]; exact i.isLt⟩)) (fun _ => rfl)]
          exact hmem
        have hltW : WOrdLt (f (codeSeq (u ++ [a]))).2 w := by
          rw [← hu]
          exact hbrN hmem'
        exact ih (f (codeSeq (u ++ [a]))).2 hltW (u ++ [a]) rfl
      exact hgen (f (codeSeq u)).2 u rfl
    · rintro ⟨y, hwf⟩
      let rk : List Nat → WOrd := fun u => rankOfAcc T x y u (hwf.apply u)
      refine ⟨fun n => (y n, rk (uncodeSeq n)), fun n i j a heq hlt hmem => ?_⟩
      dsimp only
      have hmem' : T.mem ((uncodeSeq i.val).length + 1) (fun k =>
          (x k.val, y k.val, (uncodeSeq i.val ++ [a]).get
            ⟨k.val, by rw [List.length_append, List.length_singleton]; exact k.isLt⟩)) = true := by
        have htr : ∀ (l1 l2 : List Nat), l1 = l2 →
            T.mem l1.length (fun k => (x k.val, y k.val, l1.get k)) =
            T.mem l2.length (fun k => (x k.val, y k.val, l2.get k)) := by
          intro l1 l2 h; subst h; rfl
        rw [htr (uncodeSeq j.val) (uncodeSeq i.val ++ [a]) heq] at hmem
        have htr2 : ∀ (m : Nat) (hm : m = (uncodeSeq i.val).length + 1)
            (f1 : Fin m → Nat × Nat × Nat) (f2 : Fin ((uncodeSeq i.val).length + 1) → Nat × Nat × Nat),
            (∀ k : Fin m, f1 k = f2 ⟨k.val, hm ▸ k.isLt⟩) → T.mem m f1 = T.mem ((uncodeSeq i.val).length + 1) f2 := by
          intro m hm f1 f2 hfg; subst hm; congr 1; funext k; exact hfg k
        rw [← htr2 (uncodeSeq i.val ++ [a]).length (by simp) (fun k => (x k.val, y k.val, (uncodeSeq i.val ++ [a]).get k)) (fun k => (x k.val, y k.val, (uncodeSeq i.val ++ [a]).get ⟨k.val, by rw [List.length_append, List.length_singleton]; exact k.isLt⟩)) (fun _ => rfl)]
        exact hmem
      have hlt' := rankOfAcc_lt T x y (uncodeSeq i.val) (hwf.apply (uncodeSeq i.val)) a hmem'
      have hreq : rk (uncodeSeq j.val) =
          rankOfAcc T x y (uncodeSeq i.val ++ [a]) ((hwf.apply (uncodeSeq i.val)).inv ⟨a, rfl, hmem'⟩) := by
        dsimp only [rk]
        rw [heq]
      rw [hreq]
      exact hlt'
  exact ⟨hiff, fun h => by
    rcases hiff.mp h with ⟨y, hwf⟩
    exact ⟨y, wf_treeStep_no_branch T x y hwf⟩⟩

/-! ### 5. Part 4: Sharpness Across Cardinals -/

private theorem decTree2_isSigma12 (T : DecTree2) :
    IsSigma12 (fun x => ∃ y : Real, IsDecBranch2 T x y) :=
  sigma11_imp_sigma12 _ ⟨T, fun _ => Iff.rfl⟩

private theorem not_theoryStar_real : ¬ TheoryStar Real :=
  fun hstar => theoryStar_refutes_surj Real hstar ⟨fun x => x, fun x => ⟨x, rfl⟩⟩

end OMA.P_mo_302977

theorem OMA.solution : type_of% @OMA.S_mo_302977.main :=
  ⟨⟨OMA.P_mo_302977.suslin_iff_closedProd,
    OMA.P_mo_302977.suslin_map_retract,
    OMA.P_mo_302977.suslin_inter_union,
    OMA.P_mo_302977.wellOrdered_isKappaSuslin,
    OMA.P_mo_302977.surj_all_suslin⟩,
   ⟨OMA.P_mo_302977.sigma11_imp_sigma12,
    OMA.P_mo_302977.pi11_imp_sigma12,
    OMA.P_mo_302977.univSigma12_universal,
    OMA.P_mo_302977.diagPi12_not_sigma12,
    OMA.P_mo_302977.theoryStar_refutes_surj,
    OMA.P_mo_302977.theoryStar_refutes_wo⟩,
   ⟨OMA.P_mo_302977.wf_WOrdLt,
    OMA.P_mo_302977.shoenfieldTree_correct⟩,
   ⟨OMA.P_mo_302977.decTree2_isSigma12,
    OMA.P_mo_302977.not_theoryStar_real⟩⟩
