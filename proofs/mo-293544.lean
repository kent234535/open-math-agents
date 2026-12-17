import OMAStatements.S_mo_293544

namespace OMA.P_mo_293544

open OMA.S_mo_293544

/-! ### 1. Finite sums (`finSum`) and vector algebra -/

private theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSum
    rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

private theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSum
    rw [ih]
    rfl

private theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSum
    dsimp only
    rw [ih]
    omega

private theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSum
    dsimp only
    rw [ih]
    omega

private theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero =>
    unfold finSum
    rw [Int.mul_zero]
  | succ n ih =>
    unfold finSum
    rw [ih, Int.mul_add]

private theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero =>
    unfold finSum
    rw [Int.zero_mul]
  | succ n ih =>
    unfold finSum
    rw [ih, Int.add_mul]

private theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    exact (finSum_zero n).symm
  | succ m ih =>
    change finSum (fun j => f ⟨0, Nat.zero_lt_succ m⟩ j) +
      finSum (fun i : Fin m => finSum (fun j => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j)) =
      finSum (fun j => finSum (fun i => f i j))
    rw [ih, ← finSum_add]
    exact finSum_congr (fun _ => rfl)

private theorem finSum_delta_val {n : Nat} (k : Fin n) (c : Int) :
    finSum (fun j : Fin n => if j.val = k.val then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    unfold finSum
    dsimp only
    cases hk : k.val with
    | zero =>
      have htail :
          finSum (fun i : Fin n => if i.val + 1 = 0 then c else 0) = 0 := by
        rw [finSum_congr (g := fun _ : Fin n => (0 : Int)) (fun i => by simp)]
        exact finSum_zero n
      rw [if_pos rfl, htail, Int.add_zero]
    | succ k' =>
      have hk' : k' < n := by omega
      have hhead : (if (0 : Nat) = k' + 1 then c else 0) = 0 := by simp
      rw [hhead, Int.zero_add]
      have htail :
          finSum (fun i : Fin n => if i.val + 1 = k' + 1 then c else 0) =
            finSum (fun i : Fin n => if i.val = k' then c else 0) := by
        apply finSum_congr
        intro i
        by_cases hi : i.val = k'
        · have hi' : i.val + 1 = k' + 1 := by omega
          rw [if_pos hi', if_pos hi]
        · have hi' : i.val + 1 ≠ k' + 1 := by omega
          rw [if_neg hi', if_neg hi]
      rw [htail]
      exact ih ⟨k', hk'⟩

private theorem finSum_delta_val_symm {n : Nat} (k : Fin n) (c : Int) :
    finSum (fun j : Fin n => if k.val = j.val then c else 0) = c := by
  have h : finSum (fun j : Fin n => if k.val = j.val then c else 0) =
      finSum (fun j : Fin n => if j.val = k.val then c else 0) := by
    apply finSum_congr
    intro j
    by_cases hij : k.val = j.val
    · rw [if_pos hij, if_pos hij.symm]
    · have hij' : j.val ≠ k.val := fun heq => hij heq.symm
      rw [if_neg hij, if_neg hij']
  rw [h]
  exact finSum_delta_val k c

private def stdBasis {n : Nat} (k : Fin n) : Fin n → Int :=
  fun i => if i.val = k.val then 1 else 0

private theorem finSum_mul_stdBasis {n : Nat} (f : Fin n → Int) (k : Fin n) :
    finSum (fun i => f i * stdBasis k i) = f k := by
  have h : finSum (fun i => f i * stdBasis k i) =
      finSum (fun i : Fin n => if i.val = k.val then f k else 0) := by
    apply finSum_congr
    intro i
    unfold stdBasis
    by_cases hi : i.val = k.val
    · have hik : i = k := Fin.ext hi
      rw [if_pos hi, if_pos hi, hik, Int.mul_one]
    · rw [if_neg hi, if_neg hi, Int.mul_zero]
  rw [h]
  exact finSum_delta_val k (f k)

/-! ### 2. Coordinate deletion and underdetermined integer linear systems -/

private def dropIdx {m : Nat} (k : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if i.val < k.val then
    ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩
  else
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private theorem dropIdx_ne {m : Nat} (k : Fin (m + 1)) (i : Fin m) :
    (dropIdx k i).val ≠ k.val := by
  unfold dropIdx
  split <;> dsimp only <;> omega

private theorem finSum_split_at :
    ∀ {m : Nat} (k : Fin (m + 1)) (f : Fin (m + 1) → Int),
      finSum f = f k + finSum (fun i : Fin m => f (dropIdx k i)) := by
  intro m
  induction m with
  | zero =>
    intro k f
    have hk : k = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    rw [hk]
    rfl
  | succ m ih =>
    intro k f
    cases hk : k.val with
    | zero =>
      have hk0 : k = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := Fin.ext hk
      rw [hk0]
      change f ⟨0, Nat.zero_lt_succ (m + 1)⟩ +
        finSum (fun i : Fin (m + 1) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        f ⟨0, Nat.zero_lt_succ (m + 1)⟩ +
        finSum (fun i : Fin (m + 1) => f (dropIdx ⟨0, Nat.zero_lt_succ (m + 1)⟩ i))
      congr 1
    | succ k' =>
      have hk' : k' < m + 1 := by omega
      have hkEq : k = ⟨k' + 1, Nat.succ_lt_succ hk'⟩ := Fin.ext hk
      rw [hkEq]
      unfold finSum
      rw [ih ⟨k', hk'⟩ (fun i : Fin (m + 1) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
      have h0 : dropIdx ⟨k' + 1, Nat.succ_lt_succ hk'⟩ ⟨0, Nat.zero_lt_succ m⟩ =
          ⟨0, Nat.zero_lt_succ (m + 1)⟩ := by
        apply Fin.ext
        unfold dropIdx
        simp
      have htail :
          finSum (fun i : Fin m =>
            f ⟨(dropIdx ⟨k', hk'⟩ i).val + 1, Nat.succ_lt_succ (dropIdx ⟨k', hk'⟩ i).isLt⟩) =
          finSum (fun i : Fin m =>
            f (dropIdx ⟨k' + 1, Nat.succ_lt_succ hk'⟩ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
        apply finSum_congr
        intro i
        congr 1
        apply Fin.ext
        unfold dropIdx
        by_cases hlt : i.val < k'
        · have hlt' : i.val + 1 < k' + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ (i.val + 1 < k' + 1) := by omega
          simp [hlt, hlt']
      dsimp only
      rw [h0, htail]
      omega

private theorem fin_exists_ne_zero :
    ∀ {m : Nat} (v : Fin m → Int), (∃ i : Fin m, v i ≠ 0) ∨ (∀ i : Fin m, v i = 0) := by
  intro m
  induction m with
  | zero =>
    intro v
    exact Or.inr (fun i => Fin.elim0 i)
  | succ m ih =>
    intro v
    by_cases h0 : v ⟨0, Nat.zero_lt_succ m⟩ = 0
    · rcases ih (fun i : Fin m => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) with ⟨i, hi⟩ | hall
      · exact Or.inl ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩
      · right
        intro i
        cases hi : i.val with
        | zero =>
          have : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
          rw [this]
          exact h0
        | succ i' =>
          have hi' : i' < m := by omega
          have : i = ⟨i' + 1, Nat.succ_lt_succ hi'⟩ := Fin.ext hi
          rw [this]
          exact hall ⟨i', hi'⟩
    · exact Or.inl ⟨⟨0, Nat.zero_lt_succ m⟩, h0⟩

private theorem exists_ortho_nonzero :
    ∀ (r m : Nat) (V : Fin r → Fin m → Int),
      r < m →
      ∃ w : Fin m → Int, (∃ i : Fin m, w i ≠ 0) ∧
        ∀ j : Fin r, finSum (fun i => w i * V j i) = 0 := by
  intro r
  induction r with
  | zero =>
    intro m V hlt
    cases m with
    | zero => omega
    | succ m' =>
      refine ⟨stdBasis ⟨0, Nat.zero_lt_succ m'⟩, ⟨⟨0, Nat.zero_lt_succ m'⟩, ?_⟩, fun j => Fin.elim0 j⟩
      unfold stdBasis
      simp
  | succ r ih =>
    intro m V hlt
    cases m with
    | zero => omega
    | succ m' =>
      let v0 : Fin (m' + 1) → Int := V ⟨0, Nat.zero_lt_succ r⟩
      rcases fin_exists_ne_zero v0 with ⟨k, hk⟩ | hall0
      · let a : Int := v0 k
        have ha : a ≠ 0 := hk
        let V' : Fin r → Fin m' → Int := fun j i =>
          a * V ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (dropIdx k i) -
          V ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ k * v0 (dropIdx k i)
        rcases ih m' V' (by omega) with ⟨w', ⟨i0, hi0⟩, horth'⟩
        let wk : Int := -finSum (fun i : Fin m' => v0 (dropIdx k i) * w' i)
        let w : Fin (m' + 1) → Int := fun x =>
          if x.val = k.val then wk
          else if hx : x.val < k.val then a * w' ⟨x.val, by omega⟩
          else a * w' ⟨x.val - 1, by omega⟩
        have hw_k : w k = wk := by
          show (if k.val = k.val then wk else _) = wk
          simp
        have hw_drop : ∀ i : Fin m', w (dropIdx k i) = a * w' i := by
          intro i
          have hne : (dropIdx k i).val ≠ k.val := dropIdx_ne k i
          show (if (dropIdx k i).val = k.val then wk else _) = a * w' i
          rw [if_neg hne]
          unfold dropIdx
          by_cases hlti : i.val < k.val
          · simp [hlti]
          · have hgt : ¬ (i.val + 1 < k.val) := by omega
            simp [hlti, hgt]
        refine ⟨w, ⟨dropIdx k i0, ?_⟩, ?_⟩
        · rw [hw_drop i0]
          exact Int.mul_ne_zero ha hi0
        · intro j
          cases hj : j.val with
          | zero =>
            have hj0 : j = ⟨0, Nat.zero_lt_succ r⟩ := Fin.ext hj
            rw [hj0, finSum_split_at k, hw_k]
            have htail :
                finSum (fun i : Fin m' => w (dropIdx k i) * V ⟨0, Nat.zero_lt_succ r⟩ (dropIdx k i)) =
                  a * finSum (fun i : Fin m' => v0 (dropIdx k i) * w' i) := by
              rw [← finSum_mul_left]
              apply finSum_congr
              intro i
              rw [hw_drop i]
              show a * w' i * v0 (dropIdx k i) = a * (v0 (dropIdx k i) * w' i)
              rw [Int.mul_assoc, Int.mul_comm (w' i)]
            rw [htail]
            show wk * a + a * finSum (fun i : Fin m' => v0 (dropIdx k i) * w' i) = 0
            dsimp only [wk]
            rw [Int.neg_mul, Int.mul_comm _ a]
            omega
          | succ j' =>
            have hj' : j' < r := by omega
            have hjEq : j = ⟨j' + 1, Nat.succ_lt_succ hj'⟩ := Fin.ext hj
            rw [hjEq, finSum_split_at k, hw_k]
            have h1 :
                wk * V ⟨j' + 1, Nat.succ_lt_succ hj'⟩ k =
                  -finSum (fun i : Fin m' =>
                    w' i * (V ⟨j' + 1, Nat.succ_lt_succ hj'⟩ k * v0 (dropIdx k i))) := by
              dsimp only [wk]
              rw [Int.neg_mul, ← finSum_mul_right]
              congr 1
              apply finSum_congr
              intro i
              rw [Int.mul_comm (v0 (dropIdx k i)) (w' i), Int.mul_assoc, Int.mul_comm (v0 (dropIdx k i))]
            have h2 :
                finSum (fun i : Fin m' =>
                  w (dropIdx k i) * V ⟨j' + 1, Nat.succ_lt_succ hj'⟩ (dropIdx k i)) =
                finSum (fun i : Fin m' =>
                  w' i * (a * V ⟨j' + 1, Nat.succ_lt_succ hj'⟩ (dropIdx k i))) := by
              apply finSum_congr
              intro i
              rw [hw_drop i]
              ac_rfl
            rw [h1, h2]
            have h3 :
                -finSum (fun i : Fin m' =>
                  w' i * (V ⟨j' + 1, Nat.succ_lt_succ hj'⟩ k * v0 (dropIdx k i))) +
                finSum (fun i : Fin m' =>
                  w' i * (a * V ⟨j' + 1, Nat.succ_lt_succ hj'⟩ (dropIdx k i))) =
                finSum (fun i : Fin m' => w' i * V' ⟨j', hj'⟩ i) := by
              have hsub := finSum_sub
                (fun i : Fin m' => w' i * (a * V ⟨j' + 1, Nat.succ_lt_succ hj'⟩ (dropIdx k i)))
                (fun i : Fin m' => w' i * (V ⟨j' + 1, Nat.succ_lt_succ hj'⟩ k * v0 (dropIdx k i)))
              have hcongr :
                  finSum (fun i : Fin m' =>
                    w' i * (a * V ⟨j' + 1, Nat.succ_lt_succ hj'⟩ (dropIdx k i)) -
                    w' i * (V ⟨j' + 1, Nat.succ_lt_succ hj'⟩ k * v0 (dropIdx k i))) =
                  finSum (fun i : Fin m' => w' i * V' ⟨j', hj'⟩ i) := by
                apply finSum_congr
                intro i
                dsimp only [V']
                rw [← Int.mul_sub]
              rw [← hcongr, hsub]
              omega
            rw [h3]
            exact horth' ⟨j', hj'⟩
      · let V' : Fin r → Fin (m' + 1) → Int := fun j => V ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        rcases ih (m' + 1) V' (by omega) with ⟨w, hne, horth⟩
        refine ⟨w, hne, ?_⟩
        intro j
        cases hj : j.val with
        | zero =>
          have hj0 : j = ⟨0, Nat.zero_lt_succ r⟩ := Fin.ext hj
          rw [hj0]
          rw [finSum_congr (fun i => by show w i * v0 i = 0; rw [hall0 i, Int.mul_zero])]
          exact finSum_zero (m' + 1)
        | succ j' =>
          have hj' : j' < r := by omega
          have hjEq : j = ⟨j' + 1, Nat.succ_lt_succ hj'⟩ := Fin.ext hj
          rw [hjEq]
          exact horth ⟨j', hj'⟩

/-! ### 3. Part 1 & Part 2: Fulton diagram, lattice injectivity, rank-jump, and 2x2 determinant -/

private theorem fulton_global_gen (D : FultonSpecDiagram) :
    ((∀ y : D.Spec, ∃ x : D.Total, D.resS x = y) →
      ∀ y : D.Spec, ∃ z : D.Gen, D.sp z = y) ∧
    ((∀ y : D.Spec, ∃ x : D.Total, D.resS x = y) →
      (∀ z1 z2 : D.Gen, D.sp z1 = D.sp z2 → z1 = z2) →
      (∀ z1 z2 : D.Gen, D.sp z1 = D.sp z2 → z1 = z2) ∧
      (∀ y : D.Spec, ∃ z : D.Gen, D.sp z = y)) := by
  have hsurj : (∀ y : D.Spec, ∃ x : D.Total, D.resS x = y) →
      ∀ y : D.Spec, ∃ z : D.Gen, D.sp z = y := by
    intro h y
    rcases h y with ⟨x, hx⟩
    exact ⟨D.resEta x, by rw [D.comm, hx]⟩
  exact ⟨hsurj, fun hs hi => ⟨hi, hsurj hs⟩⟩

private theorem matApply_sub {m r : Nat} (M : Fin m → Fin r → Int) (u v : Fin r → Int) :
    matApply M (fun j => u j - v j) = fun i => matApply M u i - matApply M v i := by
  funext i
  unfold matApply
  rw [← finSum_sub]
  apply finSum_congr
  intro j
  exact Int.mul_sub (M i j) (u j) (v j)

private theorem formEval_zero_left {n : Nat} (Q : SymForm n) (v : Fin n → Int) :
    formEval Q (fun _ => 0) v = 0 := by
  unfold formEval
  rw [finSum_congr (fun i => Int.zero_mul _)]
  exact finSum_zero n

private theorem form_preserving_inj (r m : Nat) (Q1 : SymForm r) (Q2 : SymForm m)
    (M : Fin m → Fin r → Int) (hnd : IsNonDegenerate Q1) (hpres : PreservesForm Q1 Q2 M) :
    ∀ u v : Fin r → Int, matApply M u = matApply M v → u = v := by
  intro u v huv
  have hdiff0 : matApply M (fun j => u j - v j) = fun _ => 0 := by
    rw [matApply_sub, huv]
    funext i
    exact Int.sub_self (matApply M v i)
  have hrad : ∀ w : Fin r → Int, formEval Q1 (fun j => u j - v j) w = 0 := by
    intro w
    rw [← hpres, hdiff0, formEval_zero_left]
  have hzero := hnd (fun j => u j - v j) hrad
  funext j
  have hj := congrFun hzero j
  omega

private theorem no_surj_of_lt (r m : Nat) (M : Fin m → Fin r → Int) (hlt : r < m) :
    ¬ ∀ y : Fin m → Int, ∃ u : Fin r → Int, matApply M u = y := by
  intro hsurj
  rcases exists_ortho_nonzero r m (fun j i => M i j) hlt with ⟨w, ⟨k, hk⟩, horth⟩
  rcases hsurj (stdBasis k) with ⟨u, hu⟩
  have h1 : finSum (fun i => w i * matApply M u i) = w k := by
    rw [hu]
    exact finSum_mul_stdBasis w k
  have h2 : finSum (fun i => w i * matApply M u i) = 0 := by
    unfold matApply
    have hpull :
        finSum (fun i => w i * finSum (fun j => M i j * u j)) =
          finSum (fun i => finSum (fun j => w i * M i j * u j)) := by
      apply finSum_congr
      intro i
      rw [← finSum_mul_left]
      apply finSum_congr
      intro j
      rw [Int.mul_assoc]
    rw [hpull, finSum_swap]
    have hzero :
        finSum (fun j => finSum (fun i => w i * M i j * u j)) =
          finSum (fun _ : Fin r => (0 : Int)) := by
      apply finSum_congr
      intro j
      rw [finSum_mul_right, horth j, Int.zero_mul]
    rw [hzero]
    exact finSum_zero r
  rw [h2] at h1
  exact hk h1.symm

private theorem le_of_matApply_inj {r m : Nat} (M : Fin m → Fin r → Int)
    (hinj : ∀ u v : Fin r → Int, matApply M u = matApply M v → u = v) : r ≤ m := by
  by_cases hle : r ≤ m
  · exact hle
  · exfalso
    have hlt : m < r := by omega
    rcases exists_ortho_nonzero m r M hlt with ⟨w, ⟨k, hk⟩, horth⟩
    have hw0 : matApply M w = matApply M (fun _ => 0) := by
      funext i
      unfold matApply
      have hL : finSum (fun j => M i j * w j) = 0 := by
        rw [finSum_congr (fun j => Int.mul_comm (M i j) (w j))]
        exact horth i
      have hR : finSum (fun j => M i j * (0 : Int)) = 0 := by
        rw [finSum_congr (fun j => Int.mul_zero (M i j))]
        exact finSum_zero r
      rw [hL, hR]
    have hzero := hinj w (fun _ => 0) hw0
    have hwk := congrFun hzero k
    exact hk hwk

private theorem finSum_two (f : Fin 2 → Int) :
    finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + 0) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩
  omega

private theorem formEval_two (Q : SymForm 2) (u v : Fin 2 → Int) :
    formEval Q u v =
      u ⟨0, by decide⟩ * (Q.gram ⟨0, by decide⟩ ⟨0, by decide⟩ * v ⟨0, by decide⟩ +
        Q.gram ⟨0, by decide⟩ ⟨1, by decide⟩ * v ⟨1, by decide⟩) +
      u ⟨1, by decide⟩ * (Q.gram ⟨1, by decide⟩ ⟨0, by decide⟩ * v ⟨0, by decide⟩ +
        Q.gram ⟨1, by decide⟩ ⟨1, by decide⟩ * v ⟨1, by decide⟩) := by
  unfold formEval
  rw [finSum_two]
  rw [finSum_two, finSum_two]

private theorem det2_congruence (Q1 Q2 : SymForm 2) (M : Fin 2 → Fin 2 → Int)
    (hpres : PreservesForm Q1 Q2 M) :
    det2 Q1.gram = det2 M * det2 M * det2 Q2.gram := by
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  have h00 := hpres (stdBasis i0) (stdBasis i0)
  have h01 := hpres (stdBasis i0) (stdBasis i1)
  have h11 := hpres (stdBasis i1) (stdBasis i1)
  have hq1sym : Q1.gram i1 i0 = Q1.gram i0 i1 := Q1.symm i1 i0
  have hq2sym : Q2.gram i1 i0 = Q2.gram i0 i1 := Q2.symm i1 i0
  have hMe0 : matApply M (stdBasis i0) i0 = M i0 i0 ∧ matApply M (stdBasis i0) i1 = M i1 i0 := by
    constructor <;> (unfold matApply; rw [finSum_two]; unfold stdBasis; simp [i0, i1])
  have hMe1 : matApply M (stdBasis i1) i0 = M i0 i1 ∧ matApply M (stdBasis i1) i1 = M i1 i1 := by
    constructor <;> (unfold matApply; rw [finSum_two]; unfold stdBasis; simp [i0, i1])
  rw [formEval_two, formEval_two, hMe0.1, hMe0.2] at h00
  rw [formEval_two, formEval_two, hMe0.1, hMe0.2, hMe1.1, hMe1.2] at h01
  rw [formEval_two, formEval_two, hMe1.1, hMe1.2] at h11
  have h01' : ((0 : Nat) = 1) = False := by decide
  have h10' : ((1 : Nat) = 0) = False := by decide
  simp only [stdBasis, i0, i1, h01', h10', if_true, if_false,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add] at h00 h01 h11
  unfold det2
  change Q1.gram i0 i0 * Q1.gram i1 i1 - Q1.gram i0 i1 * Q1.gram i1 i0 =
    (M i0 i0 * M i1 i1 - M i0 i1 * M i1 i0) * (M i0 i0 * M i1 i1 - M i0 i1 * M i1 i0) *
      (Q2.gram i0 i0 * Q2.gram i1 i1 - Q2.gram i0 i1 * Q2.gram i1 i0)
  rw [hq1sym, hq2sym]
  rw [← h00, ← h01, ← h11, hq2sym]
  let a := M i0 i0
  let b := M i0 i1
  let c := M i1 i0
  let d := M i1 i1
  let p := Q2.gram i0 i0
  let q := Q2.gram i0 i1
  let s := Q2.gram i1 i1
  have hpoly :
      (a * (p * a + q * c) + c * (q * a + s * c)) *
        (b * (p * b + q * d) + d * (q * b + s * d)) -
      (a * (p * b + q * d) + c * (q * b + s * d)) *
        (a * (p * b + q * d) + c * (q * b + s * d)) =
      (a * d - b * c) * (a * d - b * c) * (p * s - q * q) := by
    have hL1 : a * (p * a + q * c) + c * (q * a + s * c) = p * (a * a) + 2 * q * (a * c) + s * (c * c) := by
      simp only [Int.mul_add, Int.mul_assoc]
      have h1 : a * (p * a) = p * (a * a) := by rw [← Int.mul_assoc, Int.mul_comm a p, Int.mul_assoc]
      have h2 : c * (s * c) = s * (c * c) := by rw [← Int.mul_assoc, Int.mul_comm c s, Int.mul_assoc]
      have h3 : a * (q * c) = q * (a * c) := by rw [← Int.mul_assoc, Int.mul_comm a q, Int.mul_assoc]
      have h4 : c * (q * a) = q * (a * c) := by
        rw [← Int.mul_assoc, Int.mul_comm c q, Int.mul_assoc, Int.mul_comm c a]
      rw [h1, h2, h3, h4]
      omega
    have hL2 : b * (p * b + q * d) + d * (q * b + s * d) = p * (b * b) + 2 * q * (b * d) + s * (d * d) := by
      simp only [Int.mul_add, Int.mul_assoc]
      have h1 : b * (p * b) = p * (b * b) := by rw [← Int.mul_assoc, Int.mul_comm b p, Int.mul_assoc]
      have h2 : d * (s * d) = s * (d * d) := by rw [← Int.mul_assoc, Int.mul_comm d s, Int.mul_assoc]
      have h3 : b * (q * d) = q * (b * d) := by rw [← Int.mul_assoc, Int.mul_comm b q, Int.mul_assoc]
      have h4 : d * (q * b) = q * (b * d) := by
        rw [← Int.mul_assoc, Int.mul_comm d q, Int.mul_assoc, Int.mul_comm d b]
      rw [h1, h2, h3, h4]
      omega
    have hL3 : a * (p * b + q * d) + c * (q * b + s * d) =
        p * (a * b) + q * (a * d + b * c) + s * (c * d) := by
      simp only [Int.mul_add]
      have h1 : a * (p * b) = p * (a * b) := by rw [← Int.mul_assoc, Int.mul_comm a p, Int.mul_assoc]
      have h2 : a * (q * d) = q * (a * d) := by rw [← Int.mul_assoc, Int.mul_comm a q, Int.mul_assoc]
      have h3 : c * (q * b) = q * (b * c) := by
        rw [← Int.mul_assoc, Int.mul_comm c q, Int.mul_assoc, Int.mul_comm c b]
      have h4 : c * (s * d) = s * (c * d) := by rw [← Int.mul_assoc, Int.mul_comm c s, Int.mul_assoc]
      rw [h1, h2, h3, h4]
      omega
    rw [hL1, hL2, hL3]
    -- Lagrange identity for symmetric bilinear forms on 2D:
    -- (p A + 2 q B + s C)(p D + 2 q E + s F) - (p G + q H + s I)^2
    -- where A=a^2, D=b^2, G=ab => A D - G^2 = 0; C=c^2, F=d^2, I=cd => C F - I^2 = 0;
    -- A F + C D - 2 G I = (ad - bc)^2; 4 B E - H^2 = -(ad - bc)^2;
    -- 2(A E + B D - G H) = 0; 2(B F + C E - H I) = 0.
    have hc_pp : p * (a * a) * (p * (b * b)) = p * (a * b) * (p * (a * b)) := by
      ac_rfl
    have hc_ss : s * (c * c) * (s * (d * d)) = s * (c * d) * (s * (c * d)) := by
      ac_rfl
    have hc_pq : p * (a * a) * (2 * q * (b * d)) + 2 * q * (a * c) * (p * (b * b)) =
        p * (a * b) * (q * (a * d + b * c)) + q * (a * d + b * c) * (p * (a * b)) := by
      have t1 : p * (a * a) * (2 * q * (b * d)) = 2 * (p * q * a * b * a * d) := by ac_rfl
      have t2 : 2 * q * (a * c) * (p * (b * b)) = 2 * (p * q * a * b * b * c) := by ac_rfl
      have t3 : p * (a * b) * (q * (a * d + b * c)) =
          p * q * a * b * a * d + p * q * a * b * b * c := by
        rw [Int.mul_add, Int.mul_add]
        congr 1 <;> ac_rfl
      have t4 : q * (a * d + b * c) * (p * (a * b)) =
          p * q * a * b * a * d + p * q * a * b * b * c := by
        rw [Int.mul_comm, t3]
      rw [t1, t2, t3, t4]
      omega
    have hc_qs : 2 * q * (a * c) * (s * (d * d)) + s * (c * c) * (2 * q * (b * d)) =
        q * (a * d + b * c) * (s * (c * d)) + s * (c * d) * (q * (a * d + b * c)) := by
      have t1 : 2 * q * (a * c) * (s * (d * d)) = 2 * (q * s * c * d * a * d) := by ac_rfl
      have t2 : s * (c * c) * (2 * q * (b * d)) = 2 * (q * s * c * d * b * c) := by ac_rfl
      have t3 : q * (a * d + b * c) * (s * (c * d)) =
          q * s * c * d * a * d + q * s * c * d * b * c := by
        rw [Int.mul_add, Int.add_mul]
        congr 1 <;> ac_rfl
      have t4 : s * (c * d) * (q * (a * d + b * c)) =
          q * s * c * d * a * d + q * s * c * d * b * c := by
        rw [Int.mul_comm, t3]
      rw [t1, t2, t3, t4]
      omega
    have hc_ps : p * (a * a) * (s * (d * d)) + s * (c * c) * (p * (b * b)) -
        (p * (a * b) * (s * (c * d)) + s * (c * d) * (p * (a * b))) =
        (a * d - b * c) * (a * d - b * c) * (p * s) := by
      have t1 : p * (a * a) * (s * (d * d)) = (a * d) * (a * d) * (p * s) := by ac_rfl
      have t2 : s * (c * c) * (p * (b * b)) = (b * c) * (b * c) * (p * s) := by ac_rfl
      have t3 : p * (a * b) * (s * (c * d)) = (a * d) * (b * c) * (p * s) := by ac_rfl
      have t4 : s * (c * d) * (p * (a * b)) = (a * d) * (b * c) * (p * s) := by ac_rfl
      rw [t1, t2, t3, t4]
      simp only [Int.sub_mul, Int.mul_sub]
      have hcomm : (b * c) * (a * d) * (p * s) = (a * d) * (b * c) * (p * s) := by ac_rfl
      rw [hcomm]
      omega
    have hc_qq : 2 * q * (a * c) * (2 * q * (b * d)) -
        q * (a * d + b * c) * (q * (a * d + b * c)) =
        -((a * d - b * c) * (a * d - b * c) * (q * q)) := by
      have t1 : 2 * q * (a * c) * (2 * q * (b * d)) = 4 * ((a * d) * (b * c) * (q * q)) := by
        have : (2 : Int) * 2 = 4 := rfl
        calc
          2 * q * (a * c) * (2 * q * (b * d)) = (2 * 2) * ((a * d) * (b * c) * (q * q)) := by ac_rfl
          _ = 4 * ((a * d) * (b * c) * (q * q)) := by rw [this]
      have t2 : q * (a * d + b * c) * (q * (a * d + b * c)) =
          (a * d + b * c) * (a * d + b * c) * (q * q) := by ac_rfl
      rw [t1, t2]
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have hcomm : (b * c) * (a * d) * (q * q) = (a * d) * (b * c) * (q * q) := by ac_rfl
      rw [hcomm]
      omega
    have hexpL :
        (p * (a * a) + 2 * q * (a * c) + s * (c * c)) *
          (p * (b * b) + 2 * q * (b * d) + s * (d * d)) =
        p * (a * a) * (p * (b * b)) + s * (c * c) * (s * (d * d)) +
        (p * (a * a) * (2 * q * (b * d)) + 2 * q * (a * c) * (p * (b * b))) +
        (2 * q * (a * c) * (s * (d * d)) + s * (c * c) * (2 * q * (b * d))) +
        (p * (a * a) * (s * (d * d)) + s * (c * c) * (p * (b * b))) +
        2 * q * (a * c) * (2 * q * (b * d)) := by
      simp only [Int.add_mul, Int.mul_add]
      omega
    have hexpR :
        (p * (a * b) + q * (a * d + b * c) + s * (c * d)) *
          (p * (a * b) + q * (a * d + b * c) + s * (c * d)) =
        p * (a * b) * (p * (a * b)) + s * (c * d) * (s * (c * d)) +
        (p * (a * b) * (q * (a * d + b * c)) + q * (a * d + b * c) * (p * (a * b))) +
        (q * (a * d + b * c) * (s * (c * d)) + s * (c * d) * (q * (a * d + b * c))) +
        (p * (a * b) * (s * (c * d)) + s * (c * d) * (p * (a * b))) +
        q * (a * d + b * c) * (q * (a * d + b * c)) := by
      simp only [Int.add_mul, Int.mul_add]
      omega
    rw [hexpL, hexpR, Int.mul_sub]
    omega
  exact hpoly

private theorem int_mul_eq_one_iff {a b : Int} (h : a * b = 1) : a = 1 ∨ a = -1 := by
  have hab : a.natAbs * b.natAbs = 1 := by
    have h1 := congrArg Int.natAbs h
    rw [Int.natAbs_mul] at h1
    exact h1
  have ha1 : a.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hab
  cases a with
  | ofNat n =>
    change n = 1 at ha1
    left
    rw [ha1]
    rfl
  | negSucc n =>
    simp only [Int.natAbs_negSucc] at ha1
    right
    have hn : n = 0 := by omega
    rw [hn]
    rfl

private theorem surj2_iff_det2_unit (M : Fin 2 → Fin 2 → Int) :
    (∀ y : Fin 2 → Int, ∃ u : Fin 2 → Int, matApply M u = y) ↔
      (det2 M = 1 ∨ det2 M = -1) := by
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  constructor
  · intro hsurj
    rcases hsurj (stdBasis i0) with ⟨u0, hu0⟩
    rcases hsurj (stdBasis i1) with ⟨u1, hu1⟩
    have h00 : M i0 i0 * u0 i0 + M i0 i1 * u0 i1 = 1 := by
      have h := congrFun hu0 i0
      unfold matApply at h
      rw [finSum_two] at h
      simpa [stdBasis, i0, i1] using h
    have h10 : M i1 i0 * u0 i0 + M i1 i1 * u0 i1 = 0 := by
      have h := congrFun hu0 i1
      unfold matApply at h
      rw [finSum_two] at h
      simpa [stdBasis, i0, i1] using h
    have h01 : M i0 i0 * u1 i0 + M i0 i1 * u1 i1 = 0 := by
      have h := congrFun hu1 i0
      unfold matApply at h
      rw [finSum_two] at h
      simpa [stdBasis, i0, i1] using h
    have h11 : M i1 i0 * u1 i0 + M i1 i1 * u1 i1 = 1 := by
      have h := congrFun hu1 i1
      unfold matApply at h
      rw [finSum_two] at h
      simpa [stdBasis, i0, i1] using h
    have hprod : det2 M * (u0 i0 * u1 i1 - u1 i0 * u0 i1) = 1 := by
      unfold det2
      change (M i0 i0 * M i1 i1 - M i0 i1 * M i1 i0) * (u0 i0 * u1 i1 - u1 i0 * u0 i1) = 1
      have hident :
          (M i0 i0 * M i1 i1 - M i0 i1 * M i1 i0) * (u0 i0 * u1 i1 - u1 i0 * u0 i1) =
          (M i0 i0 * u0 i0 + M i0 i1 * u0 i1) * (M i1 i0 * u1 i0 + M i1 i1 * u1 i1) -
          (M i0 i0 * u1 i0 + M i0 i1 * u1 i1) * (M i1 i0 * u0 i0 + M i1 i1 * u0 i1) := by
        simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
        have t1 : M i0 i0 * u0 i0 * (M i1 i0 * u1 i0) = M i0 i0 * u1 i0 * (M i1 i0 * u0 i0) := by ac_rfl
        have t2 : M i0 i1 * u0 i1 * (M i1 i1 * u1 i1) = M i0 i1 * u1 i1 * (M i1 i1 * u0 i1) := by ac_rfl
        have t3 : M i0 i0 * M i1 i1 * (u0 i0 * u1 i1) = M i0 i0 * u0 i0 * (M i1 i1 * u1 i1) := by ac_rfl
        have t4 : M i0 i1 * M i1 i0 * (u1 i0 * u0 i1) = M i0 i1 * u0 i1 * (M i1 i0 * u1 i0) := by ac_rfl
        have t5 : M i0 i0 * M i1 i1 * (u1 i0 * u0 i1) = M i0 i0 * u1 i0 * (M i1 i1 * u0 i1) := by ac_rfl
        have t6 : M i0 i1 * M i1 i0 * (u0 i0 * u1 i1) = M i0 i1 * u1 i1 * (M i1 i0 * u0 i0) := by ac_rfl
        rw [t1, t2, t3, t4, t5, t6]
        omega
      rw [hident, h00, h11, h01, h10]
      decide
    exact int_mul_eq_one_iff hprod
  · intro hdet y
    let s : Int := det2 M
    have hs2 : s * s = 1 := by
      rcases hdet with h | h <;> simp [s, h]
    let u : Fin 2 → Int := fun idx =>
      if idx.val = 0 then s * (M i1 i1 * y i0 - M i0 i1 * y i1)
      else s * (-M i1 i0 * y i0 + M i0 i0 * y i1)
    refine ⟨u, ?_⟩
    funext idx
    unfold matApply
    rw [finSum_two]
    cases hidx : idx.val with
    | zero =>
      have hidx0 : idx = i0 := Fin.ext hidx
      rw [hidx0]
      show M i0 i0 * (s * (M i1 i1 * y i0 - M i0 i1 * y i1)) +
        M i0 i1 * (s * (-M i1 i0 * y i0 + M i0 i0 * y i1)) = y i0
      have hsimp :
          M i0 i0 * (s * (M i1 i1 * y i0 - M i0 i1 * y i1)) +
          M i0 i1 * (s * (-M i1 i0 * y i0 + M i0 i0 * y i1)) =
          s * (M i0 i0 * M i1 i1 - M i0 i1 * M i1 i0) * y i0 := by
        simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_neg]
        have t1 : M i0 i0 * (s * (M i1 i1 * y i0)) = s * (M i0 i0 * M i1 i1) * y i0 := by ac_rfl
        have t2 : M i0 i0 * (s * (M i0 i1 * y i1)) = M i0 i1 * (s * (M i0 i0 * y i1)) := by ac_rfl
        have t3 : M i0 i1 * (s * (M i1 i0 * y i0)) = s * (M i0 i1 * M i1 i0) * y i0 := by ac_rfl
        rw [t1, t2, t3]
        omega
      rw [hsimp]
      change s * s * y i0 = y i0
      rw [hs2, Int.one_mul]
    | succ k =>
      have hiLt : idx.val < 2 := idx.isLt
      have hidx1_val : idx.val = 1 := by omega
      have hidx1 : idx = i1 := Fin.ext hidx1_val
      rw [hidx1]
      show M i1 i0 * (s * (M i1 i1 * y i0 - M i0 i1 * y i1)) +
        M i1 i1 * (s * (-M i1 i0 * y i0 + M i0 i0 * y i1)) = y i1
      have hsimp :
          M i1 i0 * (s * (M i1 i1 * y i0 - M i0 i1 * y i1)) +
          M i1 i1 * (s * (-M i1 i0 * y i0 + M i0 i0 * y i1)) =
          s * (M i0 i0 * M i1 i1 - M i0 i1 * M i1 i0) * y i1 := by
        simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_neg]
        have t1 : M i1 i0 * (s * (M i1 i1 * y i0)) = M i1 i1 * (s * (M i1 i0 * y i0)) := by ac_rfl
        have t2 : M i1 i0 * (s * (M i0 i1 * y i1)) = s * (M i0 i1 * M i1 i0) * y i1 := by ac_rfl
        have t3 : M i1 i1 * (s * (M i0 i0 * y i1)) = s * (M i0 i0 * M i1 i1) * y i1 := by ac_rfl
        rw [t1, t2, t3]
        omega
      rw [hsimp]
      change s * s * y i1 = y i1
      rw [hs2, Int.one_mul]

/-! ### 4. Part 3: Palindromic polynomial parity obstruction and K3 family corollary -/

private def polyNeg (p : List Int) : List Int :=
  p.map (fun c => -c)

private theorem polyNeg_length (p : List Int) : (polyNeg p).length = p.length := by
  unfold polyNeg
  exact List.length_map _

private theorem polyAdd_append {p1 p2 q1 q2 : List Int} (h : p1.length = q1.length) :
    polyAdd (p1 ++ p2) (q1 ++ q2) = polyAdd p1 q1 ++ polyAdd p2 q2 := by
  induction p1 generalizing q1 with
  | nil =>
    cases q1 with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a ps ih =>
    cases q1 with
    | nil => simp at h
    | cons b qs =>
      simp only [List.length_cons] at h
      simp only [List.cons_append, polyAdd]
      rw [ih (by omega)]

private theorem polyAdd_reverse {p q : List Int} (h : p.length = q.length) :
    (polyAdd p q).reverse = polyAdd p.reverse q.reverse := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a ps ih =>
    cases q with
    | nil => simp at h
    | cons b qs =>
      simp only [List.length_cons] at h
      have hlen : ps.length = qs.length := by omega
      change ((a + b) :: polyAdd ps qs).reverse = polyAdd (a :: ps).reverse (b :: qs).reverse
      simp only [List.reverse_cons]
      rw [ih hlen]
      rw [polyAdd_append (by simp [hlen])]
      rfl

private theorem polyAdd_comm (p q : List Int) : polyAdd p q = polyAdd q p := by
  induction p generalizing q with
  | nil =>
    cases q <;> rfl
  | cons a ps ih =>
    cases q with
    | nil => rfl
    | cons b qs =>
      unfold polyAdd
      rw [Int.add_comm a b, ih qs]

private theorem polyAdd_assoc (p q r : List Int) :
    polyAdd (polyAdd p q) r = polyAdd p (polyAdd q r) := by
  induction p generalizing q r with
  | nil =>
    cases q <;> cases r <;> rfl
  | cons a ps ih =>
    cases q with
    | nil =>
      cases r <;> rfl
    | cons b qs =>
      cases r with
      | nil => rfl
      | cons c rs =>
        change (a + b + c) :: polyAdd (polyAdd ps qs) rs =
          (a + (b + c)) :: polyAdd ps (polyAdd qs rs)
        rw [Int.add_assoc, ih qs rs]

private theorem polyAdd_map_neg (p q : List Int) :
    polyAdd (polyNeg p) (polyNeg q) = polyNeg (polyAdd p q) := by
  induction p generalizing q with
  | nil =>
    cases q <;> rfl
  | cons a ps ih =>
    cases q with
    | nil => rfl
    | cons b qs =>
      unfold polyNeg polyAdd
      simp only [List.map_cons]
      rw [← Int.neg_add]
      exact congrArg ((- (a + b)) :: ·) (ih qs)

private theorem polyMul_length {p q : List Int} (hp : p ≠ []) (_hq : q ≠ []) :
    (polyMul p q).length + 1 = p.length + q.length := by
  induction p with
  | nil => contradiction
  | cons a ps ih =>
    cases ps with
    | nil =>
      unfold polyMul
      simp only [List.length_map, List.length_cons, List.length_nil]
      omega
    | cons a2 ps2 =>
      unfold polyMul
      have hrec := ih (List.cons_ne_nil a2 ps2)
      have hadd_len : ∀ (u v : List Int), u.length ≤ v.length → (polyAdd u v).length = v.length := by
        intro u
        induction u with
        | nil => intro v _; cases v <;> rfl
        | cons x xs ihu =>
          intro v hle
          cases v with
          | nil => simp at hle
          | cons y ys =>
            unfold polyAdd
            simp only [List.length_cons] at hle ⊢
            rw [ihu ys (by omega)]
      have hle : (q.map (fun b => a * b)).length ≤ (0 :: polyMul (a2 :: ps2) q).length := by
        simp only [List.length_map, List.length_cons] at hrec ⊢
        omega
      rw [hadd_len _ _ hle]
      simp only [List.length_cons] at hrec ⊢
      omega

private theorem polyMul_nonempty {p q : List Int} (hp : p ≠ []) (hq : q ≠ []) :
    polyMul p q ≠ [] := by
  intro hnil
  have hlen := polyMul_length hp hq
  rw [hnil] at hlen
  cases p with
  | nil => contradiction
  | cons _ _ =>
    cases q with
    | nil => contradiction
    | cons _ _ =>
      simp at hlen
      omega

private theorem polyPow_nonempty (p : List Int) (hp : p ≠ []) (n : Nat) :
    polyPow p n ≠ [] := by
  induction n with
  | zero => exact List.cons_ne_nil 1 []
  | succ n ih => exact polyMul_nonempty hp ih

private theorem polyMul_cons_nonempty (a : Int) {ps q : List Int} (hps : ps ≠ []) :
    polyMul (a :: ps) q = polyAdd (q.map (fun b => a * b)) (0 :: polyMul ps q) := by
  cases ps with
  | nil => contradiction
  | cons _ _ => rfl

private theorem polyMul_append_singleton {p q : List Int} (hp : p ≠ []) (hq : q ≠ []) (c : Int) :
    polyMul (p ++ [c]) q = polyAdd (polyMul p q ++ [0]) (List.replicate p.length 0 ++ q.map (fun b => c * b)) := by
  induction p with
  | nil => contradiction
  | cons a ps ih =>
    cases ps with
    | nil =>
      change polyAdd (q.map (fun b => a * b)) (0 :: q.map (fun b => c * b)) =
        polyAdd (q.map (fun b => a * b) ++ [0]) (0 :: q.map (fun b => c * b))
      have hpad : ∀ (u v : List Int), u.length + 1 = v.length →
          polyAdd u v = polyAdd (u ++ [0]) v := by
        intro u
        induction u with
        | nil =>
          intro v hv
          cases v with
          | nil => simp at hv
          | cons y ys =>
            cases ys with
            | nil =>
              change y :: [] = (0 + y) :: polyAdd [] []
              rw [Int.zero_add]
              rfl
            | cons _ _ => simp at hv
        | cons x xs ihu =>
          intro v hv
          cases v with
          | nil => simp at hv
          | cons y ys =>
            simp only [List.length_cons] at hv
            simp only [List.cons_append, polyAdd]
            rw [ihu ys (by omega)]
      exact hpad _ _ (by simp)
    | cons a2 ps2 =>
      have hps : a2 :: ps2 ≠ [] := List.cons_ne_nil a2 ps2
      have hps_app : a2 :: (ps2 ++ [c]) ≠ [] := List.cons_ne_nil a2 (ps2 ++ [c])
      change polyMul (a :: a2 :: (ps2 ++ [c])) q = _
      rw [polyMul_cons_nonempty a hps_app, polyMul_cons_nonempty a hps]
      have hrec := ih hps
      simp only [List.cons_append] at hrec
      rw [hrec]
      have h0 : 0 :: polyAdd (polyMul (a2 :: ps2) q ++ [0])
            (List.replicate (a2 :: ps2).length 0 ++ q.map (fun b => c * b)) =
          polyAdd (0 :: (polyMul (a2 :: ps2) q ++ [0]))
            (0 :: (List.replicate (a2 :: ps2).length 0 ++ q.map (fun b => c * b))) := rfl
      rw [h0, ← polyAdd_assoc]
      have hpad2 :
          polyAdd (q.map (fun b => a * b)) (0 :: (polyMul (a2 :: ps2) q ++ [0])) =
            polyAdd (q.map (fun b => a * b)) (0 :: polyMul (a2 :: ps2) q) ++ [0] := by
        have hlen1 := polyMul_length hps hq
        have haux : ∀ (u v : List Int), u.length ≤ v.length →
            polyAdd u (v ++ [0]) = polyAdd u v ++ [0] := by
          intro u
          induction u with
          | nil => intro v _; rfl
          | cons x xs ihu =>
            intro v hle
            cases v with
            | nil => simp at hle
            | cons y ys =>
              simp only [List.length_cons] at hle
              simp only [List.cons_append, polyAdd]
              rw [ihu ys (by omega)]
        have hle : (q.map (fun b => a * b)).length ≤ (0 :: polyMul (a2 :: ps2) q).length := by
          simp only [List.length_map, List.length_cons] at hlen1 ⊢
          omega
        exact haux (q.map (fun b => a * b)) (0 :: polyMul (a2 :: ps2) q) hle
      rw [hpad2]
      rfl

private theorem polyMul_reverse {p q : List Int} (hp : p ≠ []) (hq : q ≠ []) :
    (polyMul p q).reverse = polyMul p.reverse q.reverse := by
  induction p with
  | nil => contradiction
  | cons a ps ih =>
    cases ps with
    | nil =>
      unfold polyMul
      simp [List.map_reverse]
    | cons a2 ps2 =>
      have hps : a2 :: ps2 ≠ [] := List.cons_ne_nil a2 ps2
      have hps_rev : (a2 :: ps2).reverse ≠ [] := by
        intro h
        exact hps (List.reverse_eq_nil_iff.mp h)
      have hq_rev : q.reverse ≠ [] := by
        intro h
        exact hq (List.reverse_eq_nil_iff.mp h)
      rw [polyMul_cons_nonempty a hps, List.reverse_cons]
      rw [polyMul_append_singleton hps_rev hq_rev a]
      rw [← ih hps]
      have hlen_prod := polyMul_length hps hq
      have hpad_left :
          polyAdd (q.map (fun b => a * b)) (0 :: polyMul (a2 :: ps2) q) =
          polyAdd (q.map (fun b => a * b) ++ List.replicate (a2 :: ps2).length 0)
            (0 :: polyMul (a2 :: ps2) q) := by
        have haux : ∀ (u v : List Int) (k : Nat), u.length + k = v.length →
            polyAdd u v = polyAdd (u ++ List.replicate k 0) v := by
          intro u
          induction u with
          | nil =>
            intro v k hk
            induction k generalizing v with
            | zero =>
              cases v with
              | nil => rfl
              | cons _ _ => simp at hk
            | succ k ihk =>
              cases v with
              | nil => simp at hk
              | cons y ys =>
                simp only [List.length_nil, Nat.zero_add, List.length_cons] at hk
                simp only [List.nil_append, List.replicate_succ, polyAdd, Int.zero_add]
                exact congrArg (y :: ·) (ihk ys (by simp only [List.length_nil, Nat.zero_add]; omega))
          | cons x xs ihu =>
            intro v k hk
            cases v with
            | nil => simp at hk
            | cons y ys =>
              simp only [List.length_cons] at hk
              simp only [List.cons_append, polyAdd]
              rw [ihu ys k (by omega)]
        exact haux (q.map (fun b => a * b)) (0 :: polyMul (a2 :: ps2) q) (a2 :: ps2).length
          (by simp only [List.length_map, List.length_cons] at hlen_prod ⊢; omega)
      rw [hpad_left]
      have hlen_eq :
          (q.map (fun b => a * b) ++ List.replicate (a2 :: ps2).length 0).length =
            (0 :: polyMul (a2 :: ps2) q).length := by
        simp only [List.length_append, List.length_map, List.length_replicate, List.length_cons] at hlen_prod ⊢
        omega
      rw [polyAdd_reverse hlen_eq, polyAdd_comm]
      simp only [List.reverse_cons, List.reverse_append, List.reverse_replicate, List.map_reverse]
      have hrevlen : (ps2.reverse ++ [a2]).length = (a2 :: ps2).length := by simp
      rw [hrevlen]

private theorem polyMul_neg_left (p q : List Int) :
    polyMul (polyNeg p) q = polyNeg (polyMul p q) := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    cases ps with
    | nil =>
      unfold polyNeg polyMul
      simp only [List.map_cons, List.map_nil, List.map_map]
      apply List.map_congr_left
      intro b _
      exact Int.neg_mul a b
    | cons a2 ps2 =>
      unfold polyNeg
      simp only [List.map_cons]
      change polyAdd (q.map (fun b => -a * b)) (0 :: polyMul (polyNeg (a2 :: ps2)) q) =
        polyNeg (polyAdd (q.map (fun b => a * b)) (0 :: polyMul (a2 :: ps2) q))
      rw [ih]
      have h1 : q.map (fun b => -a * b) = polyNeg (q.map (fun b => a * b)) := by
        unfold polyNeg
        rw [List.map_map]
        apply List.map_congr_left
        intro b _
        exact Int.neg_mul a b
      have h2 : (0 : Int) :: polyNeg (polyMul (a2 :: ps2) q) =
          polyNeg (0 :: polyMul (a2 :: ps2) q) := by
        unfold polyNeg
        simp
      rw [h1, h2, polyAdd_map_neg]

private theorem polyMul_neg_right (p q : List Int) :
    polyMul p (polyNeg q) = polyNeg (polyMul p q) := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    cases ps with
    | nil =>
      unfold polyNeg polyMul
      simp only [List.map_map]
      apply List.map_congr_left
      intro b _
      exact Int.mul_neg a b
    | cons a2 ps2 =>
      unfold polyMul
      rw [ih]
      have h1 : (polyNeg q).map (fun b => a * b) = polyNeg (q.map (fun b => a * b)) := by
        unfold polyNeg
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro b _
        exact Int.mul_neg a b
      have h2 : (0 : Int) :: polyNeg (polyMul (a2 :: ps2) q) =
          polyNeg (0 :: polyMul (a2 :: ps2) q) := by
        unfold polyNeg
        simp
      rw [h1, h2, polyAdd_map_neg]

private theorem polyNeg_neg (p : List Int) : polyNeg (polyNeg p) = p := by
  unfold polyNeg
  rw [List.map_map]
  have h : ((fun c : Int => -c) ∘ (fun c : Int => -c)) = id := by
    funext c
    exact Int.neg_neg c
  rw [h, List.map_id]

private theorem polyPow_lin_reverse (a : Nat) :
    (polyPow [-1, 1] a).reverse =
      if a % 2 = 0 then polyPow [-1, 1] a else polyNeg (polyPow [-1, 1] a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    unfold polyPow
    have h1 : ([-1, 1] : List Int) ≠ [] := List.cons_ne_nil (-1) [1]
    have h2 : polyPow [-1, 1] a ≠ [] := polyPow_nonempty [-1, 1] h1 a
    rw [polyMul_reverse h1 h2, ih]
    have hrev : ([-1, 1] : List Int).reverse = polyNeg [-1, 1] := rfl
    rw [hrev]
    by_cases hpar : a % 2 = 0
    · have hpar' : ¬ ((a + 1) % 2 = 0) := by omega
      rw [if_pos hpar, if_neg hpar', polyMul_neg_left]
    · have hpar' : (a + 1) % 2 = 0 := by omega
      rw [if_neg hpar, if_pos hpar', polyMul_neg_left, polyMul_neg_right, polyNeg_neg]

private theorem polyMul_lin_eq (q : List Int) :
    polyMul [-1, 1] q = polyAdd (polyNeg q) (0 :: q) := by
  change polyAdd (q.map (fun b => (-1 : Int) * b)) (0 :: q.map (fun b => (1 : Int) * b)) =
    polyAdd (polyNeg q) (0 :: q)
  have h1 : q.map (fun b => (-1 : Int) * b) = polyNeg q := by
    unfold polyNeg
    apply List.map_congr_left
    intro b _
    omega
  have h2 : q.map (fun b => (1 : Int) * b) = q := by
    have h : (fun b : Int => (1 : Int) * b) = id := by
      funext b
      exact Int.one_mul b
    rw [h, List.map_id]
  rw [h1, h2]

private theorem polyAdd_zero_cons (p q : List Int) :
    polyAdd (0 :: p) (0 :: q) = 0 :: polyAdd p q := rfl

private theorem polyMul_add_left_eq_len {p1 p2 q : List Int} (h : p1.length = p2.length)
    (hp1 : p1 ≠ []) :
    polyMul (polyAdd p1 p2) q = polyAdd (polyMul p1 q) (polyMul p2 q) := by
  induction p1 generalizing p2 with
  | nil => contradiction
  | cons a1 ps1 ih =>
    cases p2 with
    | nil => simp at h
    | cons a2 ps2 =>
      simp only [List.length_cons] at h
      cases ps1 with
      | nil =>
        cases ps2 with
        | nil =>
          change q.map (fun b => (a1 + a2) * b) =
            polyAdd (q.map (fun b => a1 * b)) (q.map (fun b => a2 * b))
          clear ih hp1 h
          induction q with
          | nil => rfl
          | cons b qs ihq =>
            simp only [List.map_cons, polyAdd]
            rw [Int.add_mul, ihq]
        | cons _ _ => simp at h
      | cons a1' ps1' =>
        cases ps2 with
        | nil => simp at h
        | cons a2' ps2' =>
          have hps1 : a1' :: ps1' ≠ [] := List.cons_ne_nil a1' ps1'
          have hps2 : a2' :: ps2' ≠ [] := List.cons_ne_nil a2' ps2'
          have hadd_ne : polyAdd (a1' :: ps1') (a2' :: ps2') ≠ [] := List.cons_ne_nil _ _
          change polyMul ((a1 + a2) :: polyAdd (a1' :: ps1') (a2' :: ps2')) q =
            polyAdd (polyMul (a1 :: a1' :: ps1') q) (polyMul (a2 :: a2' :: ps2') q)
          rw [polyMul_cons_nonempty (a1 + a2) hadd_ne,
            polyMul_cons_nonempty a1 hps1, polyMul_cons_nonempty a2 hps2]
          rw [ih (by omega) hps1]
          have hmap : q.map (fun b => (a1 + a2) * b) =
              polyAdd (q.map (fun b => a1 * b)) (q.map (fun b => a2 * b)) := by
            clear ih hp1 h hps1 hps2 hadd_ne
            induction q with
            | nil => rfl
            | cons b qs ihq =>
              simp only [List.map_cons, polyAdd]
              rw [Int.add_mul, ihq]
          rw [hmap, ← polyAdd_zero_cons]
          rw [polyAdd_assoc, ← polyAdd_assoc (q.map (fun b => a2 * b)),
            polyAdd_comm (q.map (fun b => a2 * b)), polyAdd_assoc, ← polyAdd_assoc]


private theorem list_replicate_append (a b : Nat) (x : Int) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero =>
    simp [Nat.zero_add]
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, ih, Nat.succ_add, List.replicate_succ]

private theorem polyAdd_pad_zero_right (u v : List Int) (hv : u.length + 1 = v.length) :
    polyAdd u v = polyAdd (u ++ [0]) v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp at hv
    | cons y ys =>
      cases ys with
      | nil =>
        change y :: [] = (0 + y) :: polyAdd [] []
        rw [Int.zero_add]
        rfl
      | cons _ _ => simp at hv
  | cons x xs ihu =>
    cases v with
    | nil => simp at hv
    | cons y ys =>
      simp only [List.length_cons] at hv
      simp only [List.cons_append, polyAdd]
      rw [ihu ys (by omega)]

private theorem map_zero_mul (q : List Int) :
    q.map (fun x => (0 : Int) * x) = List.replicate q.length 0 := by
  induction q with
  | nil => rfl
  | cons y ys ihy =>
    rw [List.map_cons, Int.zero_mul, List.length_cons, List.replicate_succ]
    exact congrArg (0 :: ·) ihy

private theorem polyMul_lin_assoc' {p q : List Int} (hp : p ≠ []) (hq : q ≠ []) :
    polyMul (polyMul [-1, 1] p) q = polyMul [-1, 1] (polyMul p q) := by
  rw [polyMul_lin_eq p, polyMul_lin_eq (polyMul p q)]
  rw [polyAdd_pad_zero_right (polyNeg p) (0 :: p) (by simp [polyNeg_length])]
  have hlen : (polyNeg p ++ [0]).length = (0 :: p).length := by
    simp [polyNeg_length]
  have hne : polyNeg p ++ [0] ≠ [] := by
    intro h
    simp at h
  rw [polyMul_add_left_eq_len hlen hne]
  have hpneg : polyNeg p ≠ [] := by
    intro h
    have := polyNeg_length p
    rw [h] at this
    exact hp (List.length_eq_zero_iff.mp this.symm)
  have hL : polyMul (polyNeg p ++ [0]) q = polyNeg (polyMul p q) ++ [0] := by
    rw [polyMul_append_singleton hpneg hq 0, polyMul_neg_left, map_zero_mul, list_replicate_append]
    have hadd_zero : ∀ (u : List Int) (k : Nat), u.length = k → polyAdd u (List.replicate k 0) = u := by
      intro u
      induction u with
      | nil =>
        intro k hk
        cases k with
        | zero => rfl
        | succ _ => simp at hk
      | cons x xs ihu =>
        intro k hk
        cases k with
        | zero => simp at hk
        | succ k' =>
          simp only [List.length_cons] at hk
          simp only [List.replicate_succ, polyAdd, Int.add_zero]
          exact congrArg (x :: ·) (ihu k' (by omega))
    have hlen_u : (polyNeg (polyMul p q) ++ [0]).length = (polyNeg p).length + q.length := by
      simp only [List.length_append, polyNeg_length, List.length_singleton]
      exact polyMul_length hp hq
    exact hadd_zero _ _ hlen_u
  have hR : polyMul (0 :: p) q = 0 :: polyMul p q := by
    rw [polyMul_cons_nonempty 0 hp, map_zero_mul]
    have hadd_zero_l : ∀ (k : Nat) (v : List Int), k ≤ v.length → polyAdd (List.replicate k 0) v = v := by
      intro k
      induction k with
      | zero => intro v _; cases v <;> rfl
      | succ k ihk =>
        intro v hle
        cases v with
        | nil => simp at hle
        | cons y ys =>
          simp only [List.length_cons] at hle
          simp only [List.replicate_succ, polyAdd, Int.zero_add]
          exact congrArg (y :: ·) (ihk ys (by omega))
    have hle : q.length ≤ (0 :: polyMul p q).length := by
      have := polyMul_length hp hq
      simp only [List.length_cons]
      omega
    exact hadd_zero_l q.length (0 :: polyMul p q) hle
  rw [hL, hR]
  exact (polyAdd_pad_zero_right (polyNeg (polyMul p q)) (0 :: polyMul p q) (by simp [polyNeg_length])).symm

private theorem polyMul_lin_cancel {u v : List Int} (h : polyMul [-1, 1] u = polyMul [-1, 1] v) :
    u = v := by
  rw [polyMul_lin_eq, polyMul_lin_eq] at h
  have haux : ∀ (a b : Int) (u v : List Int),
      polyAdd (polyNeg u) (a :: u) = polyAdd (polyNeg v) (b :: v) → a = b → u = v := by
    intro a b u
    induction u generalizing a b with
    | nil =>
      intro v heq _
      cases v with
      | nil => rfl
      | cons y ys =>
        change a :: [] = (-y + b) :: polyAdd (polyNeg ys) (y :: ys) at heq
        injection heq with _ htail
        cases ys <;> simp [polyNeg, polyAdd] at htail
    | cons x xs ih =>
      intro v heq _
      cases v with
      | nil =>
        change (-x + a) :: polyAdd (polyNeg xs) (x :: xs) = b :: [] at heq
        injection heq with _ htail
        cases xs <;> simp [polyNeg, polyAdd] at htail
      | cons y ys =>
        change (-x + a) :: polyAdd (polyNeg xs) (x :: xs) =
          (-y + b) :: polyAdd (polyNeg ys) (y :: ys) at heq
        injection heq with hhead htail
        have hxy : x = y := by omega
        exact congrArg₂ List.cons hxy (ih x y ys htail hxy)
  exact haux 0 0 u v h rfl

private theorem polyMul_pow_lin_cancel :
    ∀ (a : Nat) {u v : List Int}, u ≠ [] → v ≠ [] →
      polyMul (polyPow [-1, 1] a) u = polyMul (polyPow [-1, 1] a) v → u = v := by
  intro a
  induction a with
  | zero =>
    intro u v _ _ h
    unfold polyPow polyMul at h
    have hid : (fun b : Int => (1 : Int) * b) = id := by
      funext b
      exact Int.one_mul b
    simp only [hid, List.map_id] at h
    exact h
  | succ a ih =>
    intro u v hu hv h
    unfold polyPow at h
    have hpow : polyPow [-1, 1] a ≠ [] := polyPow_nonempty [-1, 1] (List.cons_ne_nil (-1) [1]) a
    rw [polyMul_lin_assoc' hpow hu, polyMul_lin_assoc' hpow hv] at h
    exact ih hu hv (polyMul_lin_cancel h)

private theorem polyEval_one_append (p q : List Int) :
    polyEval (p ++ q) 1 = polyEval p 1 + polyEval q 1 := by
  induction p with
  | nil =>
    change polyEval q 1 = 0 + polyEval q 1
    omega
  | cons a ps ih =>
    simp only [List.cons_append, polyEval, Int.one_mul]
    rw [ih]
    omega

private theorem polyEval_one_reverse (p : List Int) :
    polyEval p.reverse 1 = polyEval p 1 := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [List.reverse_cons, polyEval_one_append, polyEval, Int.one_mul, Int.mul_zero, Int.add_zero]
    rw [ih]
    omega

private theorem polyEval_one_neg (p : List Int) :
    polyEval (polyNeg p) 1 = -polyEval p 1 := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    change -a + 1 * polyEval (polyNeg ps) 1 = -(a + 1 * polyEval ps 1)
    rw [ih]
    omega

private theorem palindromic_mult_one_even (a : Nat) (R : List Int)
    (hR : R ≠ []) (hR1 : polyEval R 1 ≠ 0)
    (hpal : (polyMul (polyPow [-1, 1] a) R).reverse = polyMul (polyPow [-1, 1] a) R) :
    a % 2 = 0 := by
  by_cases hpar : a % 2 = 0
  · exact hpar
  · exfalso
    have hpow_ne : polyPow [-1, 1] a ≠ [] :=
      polyPow_nonempty [-1, 1] (List.cons_ne_nil (-1) [1]) a
    rw [polyMul_reverse hpow_ne hR, polyPow_lin_reverse, if_neg hpar,
      polyMul_neg_left, ← polyMul_neg_right] at hpal
    have hRneg_ne : polyNeg R.reverse ≠ [] := by
      intro h
      have hlen := polyNeg_length R.reverse
      rw [h, List.length_nil, List.length_reverse] at hlen
      exact hR (List.length_eq_zero_iff.mp hlen.symm)
    have hEq : polyNeg R.reverse = R := polyMul_pow_lin_cancel a hRneg_ne hR hpal
    have hev := congrArg (fun p => polyEval p 1) hEq
    rw [polyEval_one_neg, polyEval_one_reverse] at hev
    omega

private theorem k3_parity_family_obstruction (S : Type) (r : Nat) (Q_gen : SymForm r)
    (m : S → Nat) (Q_s : ∀ s : S, SymForm (m s))
    (spMat : ∀ s : S, Fin (m s) → Fin r → Int)
    (hodd : r % 2 = 1) (hnd : IsNonDegenerate Q_gen)
    (heven : ∀ s : S, m s % 2 = 0)
    (hpres : ∀ s : S, PreservesForm Q_gen (Q_s s) (spMat s)) :
    ∀ s : S, r < m s ∧ ¬ ∀ y : Fin (m s) → Int, ∃ u : Fin r → Int, matApply (spMat s) u = y := by
  intro s
  have hinj := form_preserving_inj r (m s) Q_gen (Q_s s) (spMat s) hnd (hpres s)
  have hle : r ≤ m s := le_of_matApply_inj (spMat s) hinj
  have hne : r ≠ m s := by
    intro heq
    have := heven s
    omega
  have hlt : r < m s := by omega
  exact ⟨hlt, no_surj_of_lt r (m s) (spMat s) hlt⟩

/-! ### 5. Part 4: Explicit blowup lattices and equal-rank non-primitive obstruction -/

private theorem matApply_idMat {n : Nat} (u : Fin n → Int) :
    matApply (idMat n) u = u := by
  funext i
  unfold matApply idMat
  have h : finSum (fun j : Fin n => (if i.val = j.val then (1 : Int) else 0) * u j) =
      finSum (fun j : Fin n => if i.val = j.val then u i else 0) := by
    apply finSum_congr
    intro j
    by_cases hij : i.val = j.val
    · have heq : i = j := Fin.ext hij
      rw [if_pos hij, if_pos hij, Int.one_mul, heq]
    · rw [if_neg hij, if_neg hij, Int.zero_mul]
  rw [h]
  exact finSum_delta_val_symm i (u i)

private theorem blowup_realization (r : Nat) :
    IsNonDegenerate (blowupForm r) ∧
    PreservesForm (blowupForm r) (blowupForm r) (idMat (r + 1)) ∧
    (∀ u v : Fin (r + 1) → Int, matApply (idMat (r + 1)) u = matApply (idMat (r + 1)) v → u = v) ∧
    (∀ y : Fin (r + 1) → Int, ∃ u : Fin (r + 1) → Int, matApply (idMat (r + 1)) u = y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hrad
    funext k
    have hk := hrad (stdBasis k)
    unfold formEval at hk
    have hinner : ∀ i : Fin (r + 1),
        finSum (fun j : Fin (r + 1) => (blowupForm r).gram i j * stdBasis k j) =
          (blowupForm r).gram i k := by
      intro i
      exact finSum_mul_stdBasis (fun j => (blowupForm r).gram i j) k
    rw [finSum_congr (fun i => by rw [hinner i])] at hk
    have houter :
        finSum (fun i : Fin (r + 1) => u i * (blowupForm r).gram i k) =
          u k * (if k.val = 0 then (1 : Int) else -1) := by
      have h : finSum (fun i : Fin (r + 1) => u i * (blowupForm r).gram i k) =
          finSum (fun i : Fin (r + 1) =>
            if i.val = k.val then u k * (if k.val = 0 then (1 : Int) else -1) else 0) := by
        apply finSum_congr
        intro i
        unfold blowupForm
        dsimp only
        by_cases hik : i.val = k.val
        · have heq : i = k := Fin.ext hik
          rw [if_pos hik, if_pos hik, heq]
        · rw [if_neg hik, if_neg hik, Int.mul_zero]
      rw [h]
      exact finSum_delta_val k _
    rw [houter] at hk
    by_cases hk0 : k.val = 0
    · rw [if_pos hk0, Int.mul_one] at hk
      exact hk
    · rw [if_neg hk0] at hk
      omega
  · intro u v
    rw [matApply_idMat, matApply_idMat]
  · intro u v huv
    rw [matApply_idMat, matApply_idMat] at huv
    exact huv
  · intro y
    exact ⟨y, matApply_idMat y⟩

private theorem twiceId2_realization :
    PreservesForm hypForm4 hypForm twiceId2 ∧
    (∀ u v : Fin 2 → Int, matApply twiceId2 u = matApply twiceId2 v → u = v) ∧
    ¬ ∀ y : Fin 2 → Int, ∃ u : Fin 2 → Int, matApply twiceId2 u = y := by
  have happly : ∀ u : Fin 2 → Int,
      matApply twiceId2 u ⟨0, by decide⟩ = 2 * u ⟨0, by decide⟩ ∧
      matApply twiceId2 u ⟨1, by decide⟩ = 2 * u ⟨1, by decide⟩ := by
    intro u
    constructor <;> (unfold matApply twiceId2; rw [finSum_two]; simp)
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    rw [formEval_two, formEval_two, (happly u).1, (happly u).2, (happly v).1, (happly v).2]
    unfold hypForm hypForm4
    dsimp only
    have h01 : ((0 : Nat) = 1) = False := by decide
    have h10 : ((1 : Nat) = 0) = False := by decide
    simp only [h01, h10, if_true, if_false, Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero]
    have t1 : 2 * u ⟨0, by decide⟩ * (2 * v ⟨1, by decide⟩) =
        u ⟨0, by decide⟩ * (4 * v ⟨1, by decide⟩) := by
      have : (2 : Int) * 2 = 4 := rfl
      calc
        2 * u ⟨0, by decide⟩ * (2 * v ⟨1, by decide⟩) =
            (2 * 2) * (u ⟨0, by decide⟩ * v ⟨1, by decide⟩) := by ac_rfl
        _ = 4 * (u ⟨0, by decide⟩ * v ⟨1, by decide⟩) := by rw [this]
        _ = u ⟨0, by decide⟩ * (4 * v ⟨1, by decide⟩) := by ac_rfl
    have t2 : 2 * u ⟨1, by decide⟩ * (2 * v ⟨0, by decide⟩) =
        u ⟨1, by decide⟩ * (4 * v ⟨0, by decide⟩) := by
      have : (2 : Int) * 2 = 4 := rfl
      calc
        2 * u ⟨1, by decide⟩ * (2 * v ⟨0, by decide⟩) =
            (2 * 2) * (u ⟨1, by decide⟩ * v ⟨0, by decide⟩) := by ac_rfl
        _ = 4 * (u ⟨1, by decide⟩ * v ⟨0, by decide⟩) := by rw [this]
        _ = u ⟨1, by decide⟩ * (4 * v ⟨0, by decide⟩) := by ac_rfl
    rw [t1, t2]
  · intro u v huv
    funext i
    have h0 := congrFun huv ⟨0, by decide⟩
    have h1 := congrFun huv ⟨1, by decide⟩
    rw [(happly u).1, (happly v).1] at h0
    rw [(happly u).2, (happly v).2] at h1
    have hiLt : i.val < 2 := i.isLt
    cases hi : i.val with
    | zero =>
      have : i = ⟨0, by decide⟩ := Fin.ext hi
      rw [this]
      omega
    | succ k =>
      have hi1 : i.val = 1 := by omega
      have : i = ⟨1, by decide⟩ := Fin.ext hi1
      rw [this]
      omega
  · intro hsurj
    have hdet := (surj2_iff_det2_unit twiceId2).mp hsurj
    have h4 : det2 twiceId2 = 4 := by decide
    rw [h4] at hdet
    omega

end OMA.P_mo_293544

theorem OMA.solution : type_of% @OMA.S_mo_293544.main :=
  ⟨OMA.P_mo_293544.fulton_global_gen,
   ⟨OMA.P_mo_293544.form_preserving_inj,
    OMA.P_mo_293544.no_surj_of_lt,
    OMA.P_mo_293544.det2_congruence,
    OMA.P_mo_293544.surj2_iff_det2_unit⟩,
   ⟨OMA.P_mo_293544.palindromic_mult_one_even,
    OMA.P_mo_293544.k3_parity_family_obstruction⟩,
   ⟨OMA.P_mo_293544.blowup_realization,
    OMA.P_mo_293544.twiceId2_realization⟩⟩
