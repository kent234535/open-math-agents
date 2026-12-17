import OMAStatements.S_mo_370412

open OMA.S_mo_370412

private lemma inFragment_mono {ctx : List Ty} {a : Ty} {n m : Nat}
    (t : Term ctx a) (ht : InFragment n t) (hnm : n ≤ m) : InFragment m t := by
  induction t with
  | var _ => trivial
  | zero => trivial
  | succ _ ih => exact ih ht
  | lam _ ih => exact ih ht
  | app _ _ ihf ihx => exact ⟨ihf ht.1, ihx ht.2⟩
  | recT _ _ _ _ ihz ihs ihk =>
    exact ⟨Nat.le_trans ht.1 hnm, ihz ht.2.1, ihs ht.2.2.1, ihk ht.2.2.2⟩

private lemma part1 :
    (∀ {ctx : List Ty} {a : Ty} {n m : Nat} (t : Term ctx a),
      InFragment n t → n ≤ m → InFragment m t) ∧
    (∀ {ctx : List Ty} {a b : Ty} (body : Term (a :: ctx) b) (arg : Term ctx a) (env : Env ctx),
      eval (.app (.lam body) arg) env = eval body (.cons (eval arg env) env)) ∧
    (∀ {ctx : List Ty} (σ : Ty) (z : Term ctx σ) (s : Term ctx (.arr .nat (.arr σ σ)))
      (k : Term ctx .nat) (env : Env ctx),
      eval (.recT σ z s .zero) env = eval z env ∧
      eval (.recT σ z s (.succ k)) env = eval s env (eval k env) (eval (.recT σ z s k) env)) := by
  refine ⟨fun t ht hnm => inFragment_mono t ht hnm, ?_, ?_⟩
  · intro _ _ _ _ _ _
    rfl
  · intro _ _ _ _ _ _
    exact ⟨rfl, rfl⟩

private def termAdd : Term [] (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam (.recT .nat (.var (.vs .vz)) (.lam (.lam (.succ (.var .vz)))) (.var .vz)))

private def termMul : Term [] (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam (.recT .nat .zero
    (.lam (.lam (.app (.app (.lam (.lam (.recT .nat (.var (.vs .vz))
      (.lam (.lam (.succ (.var .vz)))) (.var .vz)))) (.var .vz)) (.var (.vs (.vs (.vs .vz)))))))
    (.var .vz)))

private def termPow : Term [] (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam (.recT .nat (.succ .zero)
    (.lam (.lam (.app (.app (.lam (.lam (.recT .nat .zero
      (.lam (.lam (.app (.app (.lam (.lam (.recT .nat (.var (.vs .vz))
        (.lam (.lam (.succ (.var .vz)))) (.var .vz)))) (.var .vz)) (.var (.vs (.vs (.vs .vz)))))))
      (.var .vz)))) (.var .vz)) (.var (.vs (.vs (.vs .vz)))))))
    (.var .vz)))

private lemma eval_termAdd (x y : Nat) : eval termAdd .nil x y = x + y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    change eval termAdd .nil x y + 1 = x + (y + 1)
    rw [ih]
    rfl

private lemma eval_termMul (x y : Nat) : eval termMul .nil x y = x * y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    change eval termAdd .nil (eval termMul .nil x y) x = x * (y + 1)
    rw [eval_termAdd, ih]
    rfl

private lemma eval_termPow (x y : Nat) : eval termPow .nil x y = x ^ y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    change eval termMul .nil (eval termPow .nil x y) x = x ^ (y + 1)
    rw [eval_termMul, ih]
    rfl

private lemma part2 :
    (∃ tAdd : Term [] (.arr .nat (.arr .nat .nat)),
      InFragment 0 tAdd ∧ ∀ x y : Nat, eval tAdd .nil x y = x + y) ∧
    (∃ tMul : Term [] (.arr .nat (.arr .nat .nat)),
      InFragment 0 tMul ∧ ∀ x y : Nat, eval tMul .nil x y = x * y) ∧
    (∃ tPow : Term [] (.arr .nat (.arr .nat .nat)),
      InFragment 0 tPow ∧ ∀ x y : Nat, eval tPow .nil x y = x ^ y) := by
  refine ⟨⟨termAdd, ?_, eval_termAdd⟩, ⟨termMul, ?_, eval_termMul⟩, ⟨termPow, ?_, eval_termPow⟩⟩
  · exact ⟨Nat.le_refl 0, trivial, trivial, trivial⟩
  · exact ⟨Nat.le_refl 0, trivial, ⟨⟨⟨Nat.le_refl 0, trivial, trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩
  · exact ⟨Nat.le_refl 0, trivial,
      ⟨⟨⟨Nat.le_refl 0, trivial,
        ⟨⟨⟨Nat.le_refl 0, trivial, trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩

private def termAck : Term [] (.arr .nat (.arr .nat .nat)) :=
  .lam (.recT (.arr .nat .nat)
    (.lam (.succ (.var .vz)))
    (.lam (.lam (.lam (.recT .nat
      (.app (.var (.vs .vz)) (.succ .zero))
      (.lam (.lam (.app (.var (.vs (.vs (.vs .vz)))) (.var .vz))))
      (.var .vz)))))
    (.var .vz))

private def termAckDiag : Term [] (.arr .nat .nat) :=
  .lam (.app (.app (.lam (.recT (.arr .nat .nat)
    (.lam (.succ (.var .vz)))
    (.lam (.lam (.lam (.recT .nat
      (.app (.var (.vs .vz)) (.succ .zero))
      (.lam (.lam (.app (.var (.vs (.vs (.vs .vz)))) (.var .vz))))
      (.var .vz)))))
    (.var .vz))) (.var .vz)) (.var .vz))

private lemma termAck_inFragment : InFragment 1 termAck := by
  refine ⟨Nat.le_refl 1, trivial, ?_, trivial⟩
  exact ⟨Nat.zero_le 1, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

private lemma termAckDiag_inFragment : InFragment 1 termAckDiag :=
  ⟨⟨termAck_inFragment, trivial⟩, trivial⟩

private lemma eval_termAck (m n : Nat) : eval termAck .nil m n = ack m n := by
  induction m generalizing n with
  | zero =>
    rw [ack.eq_1]
    rfl
  | succ m ih =>
    induction n with
    | zero =>
      rw [ack.eq_2]
      exact ih 1
    | succ n ihn =>
      rw [ack.eq_3]
      change eval termAck .nil m (eval termAck .nil (m + 1) n) = ack m (ack (m + 1) n)
      rw [ihn, ih]

private lemma eval_termAckDiag (n : Nat) : eval termAckDiag .nil n = ack n n :=
  eval_termAck n n

private lemma part3 :
    (∃ tAck : Term [] (.arr .nat (.arr .nat .nat)),
      InFragment 1 tAck ∧ ∀ m n : Nat, eval tAck .nil m n = ack m n) ∧
    (∃ tDiag : Term [] (.arr .nat .nat),
      InFragment 1 tDiag ∧ ∀ n : Nat, eval tDiag .nil n = ack n n) :=
  ⟨⟨termAck, termAck_inFragment, eval_termAck⟩,
   ⟨termAckDiag, termAckDiag_inFragment, eval_termAckDiag⟩⟩

private lemma ack_gt_right (m n : Nat) : n < ack m n := by
  induction m generalizing n with
  | zero =>
    rw [ack.eq_1]
    exact Nat.lt_succ_self n
  | succ m ih =>
    induction n with
    | zero =>
      unfold ack
      exact Nat.lt_trans (Nat.zero_lt_succ 0) (ih 1)
    | succ n ihn =>
      unfold ack
      exact Nat.lt_of_le_of_lt ihn (ih (ack (m + 1) n))

private lemma ack_lt_succ_right (m n : Nat) : ack m n < ack m (n + 1) := by
  cases m with
  | zero =>
    rw [ack.eq_1, ack.eq_1]
    exact Nat.lt_succ_self (n + 1)
  | succ m =>
    rw [ack.eq_3]
    exact ack_gt_right m (ack (m + 1) n)

private lemma ack_mono_right {m n1 n2 : Nat} (h : n1 ≤ n2) : ack m n1 ≤ ack m n2 := by
  induction n2 with
  | zero =>
    have h0 : n1 = 0 := by omega
    subst h0
    exact Nat.le_refl _
  | succ n2 ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq =>
      subst heq
      exact Nat.le_refl _
    | inr hlt =>
      exact Nat.le_trans (ih (Nat.lt_succ_iff.mp hlt)) (Nat.le_of_lt (ack_lt_succ_right m n2))

private lemma ack_le_succ_left (m n : Nat) : ack m (n + 1) ≤ ack (m + 1) n := by
  induction n with
  | zero =>
    rw [ack.eq_2]
    exact Nat.le_refl _
  | succ n ih =>
    have hstep : ack (m + 1) (n + 1) = ack m (ack (m + 1) n) := ack.eq_3 m n
    rw [hstep]
    have hlt : n + 1 < ack (m + 1) n := Nat.lt_of_lt_of_le (ack_gt_right m (n + 1)) ih
    exact ack_mono_right (Nat.succ_le_of_lt hlt)

private lemma ack_mono_left {m1 m2 n : Nat} (h : m1 ≤ m2) : ack m1 n ≤ ack m2 n := by
  induction m2 with
  | zero =>
    have h0 : m1 = 0 := by omega
    subst h0
    exact Nat.le_refl _
  | succ m2 ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq =>
      subst heq
      exact Nat.le_refl _
    | inr hlt =>
      have h1 := ih (Nat.lt_succ_iff.mp hlt)
      have h2 := Nat.le_trans (Nat.le_of_lt (ack_lt_succ_right m2 n)) (ack_le_succ_left m2 n)
      exact Nat.le_trans h1 h2

private lemma ack_one (n : Nat) : ack 1 n = n + 2 := by
  induction n with
  | zero =>
    rw [ack.eq_2, ack.eq_1]
  | succ n ih =>
    rw [ack.eq_3, ack.eq_1, ih]

private lemma ack_two (n : Nat) : ack 2 n = 2 * n + 3 := by
  induction n with
  | zero =>
    rw [ack.eq_2, ack_one]
  | succ n ih =>
    rw [ack.eq_3, ack_one, ih]
    omega

private lemma ack_comp_le (m n : Nat) : ack m (ack m n) ≤ ack (m + 2) n := by
  cases n with
  | zero =>
    rw [ack.eq_2, ack.eq_3, ack.eq_2]
    exact ack_mono_right (Nat.le_of_lt (ack_lt_succ_right m 0))
  | succ n =>
    have h1 : ack m (ack m (n + 1)) ≤ ack m (ack (m + 1) n) :=
      ack_mono_right (ack_le_succ_left m n)
    have h2 : ack m (ack (m + 1) n) = ack (m + 1) (n + 1) := (ack.eq_3 m n).symm
    rw [h2] at h1
    exact Nat.le_trans h1 (ack_mono_left (Nat.le_succ (m + 1)))

private lemma ack_comp_two {a b : Nat} (n : Nat) :
    ack a (ack b n) ≤ ack (max a b + 2) n := by
  have h1 : ack a (ack b n) ≤ ack (max a b) (ack (max a b) n) :=
    Nat.le_trans (ack_mono_left (Nat.le_max_left a b))
      (ack_mono_right (ack_mono_left (Nat.le_max_right a b)))
  exact Nat.le_trans h1 (ack_comp_le (max a b) n)

private lemma mul_le_ack (m : Nat) : ∃ c : Nat, ∀ u : Nat, m * u ≤ ack c u := by
  induction m with
  | zero =>
    exact ⟨0, fun u => by rw [Nat.zero_mul]; exact Nat.zero_le _⟩
  | succ m ih =>
    rcases ih with ⟨c, hc⟩
    refine ⟨max c 2 + 2, fun u => ?_⟩
    have h1 : (m + 1) * u = m * u + u := Nat.succ_mul m u
    have h2 : m * u + u ≤ ack c u + u := Nat.add_le_add_right (hc u) u
    have h3 : u ≤ ack c u := Nat.le_of_lt (ack_gt_right c u)
    have h4 : ack c u + u ≤ 2 * ack c u + 3 := by omega
    have h5 : 2 * ack c u + 3 = ack 2 (ack c u) := (ack_two (ack c u)).symm
    have h6 : ack 2 (ack c u) ≤ ack (max c 2 + 2) u := by
      have hm : max 2 c = max c 2 := Nat.max_comm 2 c
      rw [← hm]
      exact ack_comp_two u
    omega

private lemma fin_exists_bound {m : Nat} {P : Fin m → Nat → Prop}
    (hmono : ∀ j a b, a ≤ b → P j a → P j b)
    (hex : ∀ j : Fin m, ∃ b, P j b) : ∃ B : Nat, ∀ j : Fin m, P j B := by
  induction m with
  | zero => exact ⟨0, fun j => Fin.elim0 j⟩
  | succ m ih =>
    rcases hex ⟨0, Nat.zero_lt_succ m⟩ with ⟨b0, hb0⟩
    have htail : ∀ j : Fin m, ∃ b, P ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ b :=
      fun j => hex ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have hmono' : ∀ (j : Fin m) a b, a ≤ b → P ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ a →
        P ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ b :=
      fun j a b hab h => hmono ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ a b hab h
    rcases ih hmono' htail with ⟨Brest, hBrest⟩
    refine ⟨max b0 Brest, fun j => ?_⟩
    cases hj : j.val with
    | zero =>
      have hj0 : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj
      subst hj0
      exact hmono _ b0 (max b0 Brest) (Nat.le_max_left b0 Brest) hb0
    | succ j' =>
      have hjLt : j' < m := by have := j.isLt; omega
      have hjEq : j = ⟨j' + 1, Nat.succ_lt_succ hjLt⟩ := Fin.ext hj
      subst hjEq
      exact hmono _ Brest (max b0 Brest) (Nat.le_max_right b0 Brest) (hBrest ⟨j', hjLt⟩)

private lemma coord_le_sumTuple : ∀ {k : Nat} (v : Fin k → Nat) (i : Fin k), v i ≤ sumTuple v
  | 0, _, i => Fin.elim0 i
  | k + 1, v, i => by
    cases hi : i.val with
    | zero =>
      have hi0 : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hi
      subst hi0
      unfold sumTuple
      exact Nat.le_add_right _ _
    | succ i' =>
      have hiLt : i' < k := by have := i.isLt; omega
      have hiEq : i = ⟨i' + 1, Nat.succ_lt_succ hiLt⟩ := Fin.ext hi
      subst hiEq
      unfold sumTuple
      have htail := coord_le_sumTuple (tailTuple v) ⟨i', hiLt⟩
      exact Nat.le_trans htail (Nat.le_add_left _ _)

private lemma sumTuple_le_mul :
    ∀ {m : Nat} (w : Fin m → Nat) (M : Nat), (∀ j : Fin m, w j ≤ M) → sumTuple w ≤ m * M
  | 0, _, _, _ => by unfold sumTuple; rw [Nat.zero_mul]; exact Nat.le_refl 0
  | m + 1, w, M, hM => by
    unfold sumTuple
    have h0 := hM ⟨0, Nat.zero_lt_succ m⟩
    have ht := sumTuple_le_mul (tailTuple w) M (fun j => hM ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    have hmul : (m + 1) * M = M + m * M := by rw [Nat.succ_mul, Nat.add_comm]
    omega

private lemma sumTuple_consTuple {k : Nat} (x : Nat) (v : Fin k → Nat) :
    sumTuple (consTuple x v) = x + sumTuple v := by
  change consTuple x v ⟨0, Nat.zero_lt_succ k⟩ + sumTuple (tailTuple (consTuple x v)) = x + sumTuple v
  have htail : tailTuple (consTuple x v) = v := by
    funext i
    rfl
  rw [htail]
  rfl

private lemma primRec_majorized (k : Nat) (h : (Fin k → Nat) → Nat) (hh : PrimRec k h) :
    ∃ m : Nat, ∀ v : Fin k → Nat, h v < ack m (sumTuple v) := by
  induction hh with
  | zero =>
    refine ⟨0, fun v => ?_⟩
    dsimp only
    unfold sumTuple
    rw [ack.eq_1]
    exact Nat.zero_lt_succ 0
  | succ =>
    refine ⟨1, fun v => ?_⟩
    dsimp only
    rw [ack_one]
    unfold sumTuple
    have h0 : sumTuple (tailTuple v) = 0 := rfl
    rw [h0, Nat.add_zero]
    omega
  | proj k i =>
    exact ⟨0, fun v => Nat.lt_of_le_of_lt (coord_le_sumTuple v i) (ack_gt_right 0 (sumTuple v))⟩
  | @comp k m g fs _ _ ihg ihfs =>
    rcases ihg with ⟨a, ha⟩
    have hmono : ∀ (j : Fin m) (b1 b2 : Nat), b1 ≤ b2 →
        (∀ v : Fin k → Nat, fs j v < ack b1 (sumTuple v)) →
        (∀ v : Fin k → Nat, fs j v < ack b2 (sumTuple v)) := by
      intro j b1 b2 hb hlt v
      exact Nat.lt_of_lt_of_le (hlt v) (ack_mono_left hb)
    rcases fin_exists_bound hmono ihfs with ⟨B, hB⟩
    rcases mul_le_ack m with ⟨c, hc⟩
    let c1 := max c B + 2
    let c2 := max a c1 + 2
    refine ⟨c2, fun v => ?_⟩
    have hsum : sumTuple (fun j => fs j v) ≤ m * ack B (sumTuple v) :=
      sumTuple_le_mul (fun j => fs j v) (ack B (sumTuple v)) (fun j => Nat.le_of_lt (hB j v))
    have h1 : g (fun j => fs j v) < ack a (sumTuple (fun j => fs j v)) := ha _
    have h2 : ack a (sumTuple (fun j => fs j v)) ≤ ack a (ack c (ack B (sumTuple v))) :=
      ack_mono_right (Nat.le_trans hsum (hc (ack B (sumTuple v))))
    have h3 : ack a (ack c (ack B (sumTuple v))) ≤ ack a (ack c1 (sumTuple v)) :=
      ack_mono_right (ack_comp_two (sumTuple v))
    have h4 : ack a (ack c1 (sumTuple v)) ≤ ack c2 (sumTuple v) := ack_comp_two (sumTuple v)
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))
  | @prec k f g _ _ ihf ihg =>
    rcases ihf with ⟨a, ha⟩
    rcases ihg with ⟨b, hb⟩
    let d := max b 2
    let c := max a (d + 2)
    refine ⟨c + 1, fun v => ?_⟩
    unfold sumTuple
    have hmain : ∀ (y : Nat) (u : Fin k → Nat),
        primRecAux f g u y < ack (c + 1) (y + sumTuple u) := by
      intro y u
      induction y with
      | zero =>
        unfold primRecAux
        rw [Nat.zero_add]
        exact Nat.lt_of_lt_of_le (ha u) (ack_mono_left (by omega))
      | succ y ihy =>
        unfold primRecAux
        have hstep := hb (consTuple y (consTuple (primRecAux f g u y) u))
        rw [sumTuple_consTuple, sumTuple_consTuple] at hstep
        let U := ack (c + 1) (y + sumTuple u)
        have hU1 : y + sumTuple u < U := ack_gt_right (c + 1) (y + sumTuple u)
        have hsumLt : y + (primRecAux f g u y + sumTuple u) < ack 2 U := by
          rw [ack_two]
          omega
        have h1 : ack b (y + (primRecAux f g u y + sumTuple u)) ≤ ack b (ack 2 U) :=
          ack_mono_right (Nat.le_of_lt hsumLt)
        have h2 : ack b (ack 2 U) ≤ ack (d + 2) U := ack_comp_two U
        have h3 : ack (d + 2) U ≤ ack c U := ack_mono_left (Nat.le_max_right a (d + 2))
        have h4 : ack c U = ack (c + 1) (y + sumTuple u + 1) := (ack.eq_3 c (y + sumTuple u)).symm
        have hidx : y + 1 + sumTuple u = y + sumTuple u + 1 := by omega
        rw [hidx, ← h4]
        exact Nat.lt_of_lt_of_le hstep (Nat.le_trans h1 (Nat.le_trans h2 h3))
    exact hmain (v ⟨0, Nat.zero_lt_succ k⟩) (tailTuple v)

private lemma part4 :
    (∀ (k : Nat) (h : (Fin k → Nat) → Nat),
      PrimRec k h → ∃ m : Nat, ∀ v : Fin k → Nat, h v < ack m (sumTuple v)) ∧
    (∃ tDiag : Term [] (.arr .nat .nat),
      InFragment 1 tDiag ∧
      ¬ PrimRec 1 (fun v => eval tDiag .nil (v ⟨0, Nat.zero_lt_succ 0⟩))) := by
  refine ⟨primRec_majorized, ⟨termAckDiag, termAckDiag_inFragment, ?_⟩⟩
  intro hpr
  rcases primRec_majorized 1 _ hpr with ⟨m, hm⟩
  have hcontr := hm (fun _ => m)
  rw [eval_termAckDiag] at hcontr
  have hsum : sumTuple (fun _ : Fin 1 => m) = m := by
    unfold sumTuple
    have h0 : sumTuple (tailTuple (fun _ : Fin 1 => m)) = 0 := rfl
    rw [h0, Nat.add_zero]
  rw [hsum] at hcontr
  exact Nat.lt_irrefl (ack m m) hcontr

theorem OMA.solution : type_of% @OMA.S_mo_370412.main :=
  ⟨part1, part2, part3, part4⟩
