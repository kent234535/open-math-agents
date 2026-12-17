import OMAStatements.S_mo_331876

namespace OMA.S_mo_331876

/-! ### Section 1: Field, Vector, and Coordinate Subspace Helpers -/

private theorem f_add_zero (F : FieldData) (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_mul_zero (F : FieldData) (a : F.Carrier) : F.mul a F.zero = F.zero := by
  have h1 : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 : F.add (F.add (F.mul a F.zero) (F.mul a F.zero)) (F.neg (F.mul a F.zero)) =
      F.add (F.mul a F.zero) (F.neg (F.mul a F.zero)) := congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h1
  rw [F.add_assoc, F.add_neg, f_add_zero] at h2
  exact h2

private theorem f_mul_one (F : FieldData) (a : F.Carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_inv_mul (F : FieldData) (a : F.Carrier) (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv a ha]

private def stdBasis (F : FieldData) (n : Nat) (j : Fin n) : Fin n → F.Carrier :=
  fun t => if t = j then F.one else F.zero

private theorem finLinComb_eval (F : FieldData) {n : Nat} :
    ∀ {k : Nat} (c : Fin k → F.Carrier) (coords : Fin k → Fin n)
      (_hinj : ∀ i j, coords i = coords j → i = j) (t : Fin n),
      (∀ i, coords i = t → finLinComb F c (fun j => stdBasis F n (coords j)) t = c i) ∧
      ((∀ i, coords i ≠ t) → finLinComb F c (fun j => stdBasis F n (coords j)) t = F.zero)
  | 0, _, _, _, _ =>
    ⟨fun i => Fin.elim0 i, fun _ => rfl⟩
  | k + 1, c, coords, hinj, t => by
    have hinj' : ∀ i j : Fin k, coords i.castSucc = coords j.castSucc → i = j := by
      intro i j h
      have := hinj i.castSucc j.castSucc h
      exact Fin.ext (by simpa using congrArg Fin.val this)
    have ih := finLinComb_eval F (fun i : Fin k => c i.castSucc) (fun i : Fin k => coords i.castSucc) hinj' t
    constructor
    · intro i hi
      show F.add (finLinComb F (fun j : Fin k => c j.castSucc) (fun j : Fin k => stdBasis F n (coords j.castSucc)) t)
                 (F.mul (c ⟨k, Nat.lt_succ_self k⟩) (stdBasis F n (coords ⟨k, Nat.lt_succ_self k⟩) t)) = c i
      by_cases hlast : i.val = k
      · have hi' : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
        subst hi'
        have hnone : ∀ j : Fin k, coords j.castSucc ≠ t := by
          intro j hj
          have heq := hinj j.castSucc ⟨k, Nat.lt_succ_self k⟩ (hj.trans hi.symm)
          exact Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
        rw [ih.2 hnone, F.zero_add]
        unfold stdBasis
        rw [if_pos hi.symm, f_mul_one]
      · have hlt : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hlast
        have hcast : (⟨i.val, hlt⟩ : Fin k).castSucc = i := Fin.ext rfl
        have hne : t ≠ coords ⟨k, Nat.lt_succ_self k⟩ := by
          intro heq
          have := hinj i ⟨k, Nat.lt_succ_self k⟩ (hi.trans heq)
          exact hlast (congrArg Fin.val this)
        rw [ih.1 ⟨i.val, hlt⟩ (by rw [hcast]; exact hi)]
        unfold stdBasis
        rw [if_neg hne, f_mul_zero, f_add_zero, hcast]
    · intro hnone
      show F.add (finLinComb F (fun j : Fin k => c j.castSucc) (fun j : Fin k => stdBasis F n (coords j.castSucc)) t)
                 (F.mul (c ⟨k, Nat.lt_succ_self k⟩) (stdBasis F n (coords ⟨k, Nat.lt_succ_self k⟩) t)) = F.zero
      rw [ih.2 (fun j => hnone j.castSucc)]
      unfold stdBasis
      rw [if_neg (Ne.symm (hnone ⟨k, Nat.lt_succ_self k⟩)), f_mul_zero, F.zero_add]

private theorem finLinComb_mem (F : FieldData) {n : Nat} (W : Subspace F n) :
    ∀ {k : Nat} (c : Fin k → F.Carrier) (B : Fin k → (Fin n → F.Carrier)),
      (∀ i, W.mem (B i)) → W.mem (finLinComb F c B)
  | 0, _, _, _ => W.zero_mem
  | k + 1, c, B, hB =>
    W.add_mem (finLinComb_mem F W (fun i : Fin k => c i.castSucc) (fun i : Fin k => B i.castSucc)
                (fun i => hB i.castSucc))
              (W.smul_mem (c ⟨k, Nat.lt_succ_self k⟩) (hB ⟨k, Nat.lt_succ_self k⟩))

private def coordSubspace (F : FieldData) (n : Nat) (P : Fin n → Prop) : Subspace F n where
  mem v := ∀ t, ¬ P t → v t = F.zero
  zero_mem _ _ := rfl
  add_mem hu hv t ht := by
    show F.add _ _ = F.zero
    rw [hu t ht, hv t ht, F.zero_add]
  smul_mem c {_v} hv t ht := by
    show F.mul c _ = F.zero
    rw [hv t ht, f_mul_zero]

private theorem coordSubspace_has_basis (F : FieldData) {n k : Nat}
    (P : Fin n → Prop) (coords : Fin k → Fin n)
    (hinj : ∀ i j, coords i = coords j → i = j)
    (hcover : ∀ t, P t ↔ ∃ i, coords i = t) :
    ∃ B : Fin k → (Fin n → F.Carrier),
      (∀ c, finLinComb F c B = vecZero F n → ∀ i, c i = F.zero) ∧
      (∀ v, (coordSubspace F n P).mem v ↔ ∃ c, finLinComb F c B = v) := by
  refine ⟨fun i => stdBasis F n (coords i), ?_, ?_⟩
  · intro c hzero i
    have hev := (finLinComb_eval F c coords hinj (coords i)).1 i rfl
    have hz : finLinComb F c (fun j => stdBasis F n (coords j)) (coords i) = F.zero :=
      congrFun hzero (coords i)
    exact hev.symm.trans hz
  · intro v
    constructor
    · intro hv
      refine ⟨fun i => v (coords i), funext fun t => ?_⟩
      by_cases hP : ∃ i, coords i = t
      · rcases hP with ⟨i, hi⟩
        rw [(finLinComb_eval F (fun j => v (coords j)) coords hinj t).1 i hi, hi]
      · have hnone : ∀ i, coords i ≠ t := fun i hi => hP ⟨i, hi⟩
        rw [(finLinComb_eval F (fun j => v (coords j)) coords hinj t).2 hnone]
        exact (hv t (fun ht => hP ((hcover t).mp ht))).symm
    · rintro ⟨c, rfl⟩ t hnt
      have hnone : ∀ i, coords i ≠ t := fun i hi => hnt ((hcover t).mpr ⟨i, hi⟩)
      exact (finLinComb_eval F c coords hinj t).2 hnone

/-! ### Section 2: General Springer Flag & `hookN` Iteration Lemmas -/

private theorem flag_mono_le {F : FieldData} {n : Nat}
    {N : (Fin n → F.Carrier) → (Fin n → F.Carrier)}
    (fl : CompleteSpringerFlag F N) :
    ∀ {m1 m2 : Nat} (h12 : m1 ≤ m2) (h2 : m2 ≤ n) (v : Fin n → F.Carrier),
      (fl.space ⟨m1, Nat.lt_succ_of_le (Nat.le_trans h12 h2)⟩).mem v →
      (fl.space ⟨m2, Nat.lt_succ_of_le h2⟩).mem v
  | m1, 0, h12, _, v, hv => by
    have h0 : m1 = 0 := Nat.eq_zero_of_le_zero h12
    subst h0; exact hv
  | m1, m2 + 1, h12, h2, v, hv => by
    by_cases heq : m1 = m2 + 1
    · subst heq; exact hv
    · have hle : m1 ≤ m2 := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h12 heq)
      exact fl.mono m2 (Nat.lt_of_succ_le h2) v
        (flag_mono_le fl hle (Nat.le_of_succ_le h2) v hv)

private theorem flag_iterN_stable {F : FieldData} {n : Nat}
    {N : (Fin n → F.Carrier) → (Fin n → F.Carrier)}
    (fl : CompleteSpringerFlag F N) :
    ∀ (r m : Nat) (_hrm : r ≤ m) (hmn : m ≤ n) (v : Fin n → F.Carrier),
      (fl.space ⟨m, Nat.lt_succ_of_le hmn⟩).mem v →
      (fl.space ⟨m - r, Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le m r) hmn)⟩).mem (iterN N r v)
  | 0, _, _, _, _, hv => hv
  | r + 1, m, hrm, hmn, v, hv => by
    have ih := flag_iterN_stable fl r m (Nat.le_of_succ_le hrm) hmn v hv
    have hlt : m - (r + 1) < n := by omega
    have heq : m - (r + 1) + 1 = m - r := by omega
    have ih' : (fl.space ⟨m - (r + 1) + 1, Nat.succ_lt_succ hlt⟩).mem (iterN N r v) := by
      have hfin : (⟨m - r, Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le m r) hmn)⟩ : Fin (n + 1)) =
          ⟨m - (r + 1) + 1, Nat.succ_lt_succ hlt⟩ := Fin.ext heq.symm
      rw [← hfin]; exact ih
    exact fl.n_stable (m - (r + 1)) hlt (iterN N r v) ih'

private theorem iterN_add {α : Type} (N : α → α) :
    ∀ (s r : Nat) (v : α), iterN N s (iterN N r v) = iterN N (s + r) v
  | 0, _, _ => by simp [iterN]
  | s + 1, r, v => by
    rw [Nat.succ_add]
    show N (iterN N s (iterN N r v)) = N (iterN N (s + r) v)
    rw [iterN_add N s r v]

private theorem iterN_hookN_pos (F : FieldData) (a b : Nat) :
    ∀ (r : Nat), 1 ≤ r →
      ∀ (v : Fin (a + b) → F.Carrier) (t : Fin (a + b)),
        iterN (hookN F a b) r v t =
          if h : t.val + r < a then
            v ⟨t.val + r, Nat.lt_of_lt_of_le h (Nat.le_add_right a b)⟩
          else
            F.zero
  | 0, hr, _, _ => absurd hr (by omega)
  | 1, _, v, t => rfl
  | r + 2, _, v, t => by
    change (if h : t.val + 1 < a then iterN (hookN F a b) (r + 1) v ⟨t.val + 1, Nat.lt_of_lt_of_le h (Nat.le_add_right a b)⟩ else F.zero) = _
    by_cases h1 : t.val + 1 < a
    · rw [dif_pos h1, iterN_hookN_pos F a b (r + 1) (by omega) v ⟨t.val + 1, Nat.lt_of_lt_of_le h1 (Nat.le_add_right a b)⟩]
      by_cases h2 : t.val + (r + 2) < a
      · have h2' : (⟨t.val + 1, Nat.lt_of_lt_of_le h1 (Nat.le_add_right a b)⟩ : Fin (a + b)).val + (r + 1) < a := by
          dsimp only; omega
        rw [dif_pos h2', dif_pos h2]
        congr 1; apply Fin.ext; dsimp only; omega
      · have h2' : ¬ ((⟨t.val + 1, Nat.lt_of_lt_of_le h1 (Nat.le_add_right a b)⟩ : Fin (a + b)).val + (r + 1) < a) := by
          dsimp only; omega
        rw [dif_neg h2', dif_neg h2]
    · have h2 : ¬ (t.val + (r + 2) < a) := by omega
      rw [dif_neg h1, dif_neg h2]

/-! ### Section 3: `HookSYT` & `hookLastRow` Combinatorial Properties -/

private theorem hookSYT_mono {a b : Nat} (T : HookSYT a b) :
    ∀ {m1 m2 : Nat} (h12 : m1 ≤ m2) (h2 : m2 ≤ a + b),
      T.rowCount ⟨m1, Nat.lt_succ_of_le (Nat.le_trans h12 h2)⟩ ≤
      T.rowCount ⟨m2, Nat.lt_succ_of_le h2⟩
  | m1, 0, h12, _ => by
    have h0 : m1 = 0 := Nat.eq_zero_of_le_zero h12
    subst h0; exact Nat.le_refl _
  | m1, m2 + 1, h12, h2 => by
    by_cases heq : m1 = m2 + 1
    · subst heq; exact Nat.le_refl _
    · have hle : m1 ≤ m2 := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h12 heq)
      have ih := hookSYT_mono T hle (Nat.le_of_succ_le h2)
      rcases T.step m2 (Nat.lt_of_succ_le h2) with hs | hs <;> omega

private theorem hookSYT_le_a {a b : Nat} (T : HookSYT a b) (m : Nat) (hm : m ≤ a + b) :
    T.rowCount ⟨m, Nat.lt_succ_of_le hm⟩ ≤ a := by
  have h := hookSYT_mono T hm (Nat.le_refl (a + b))
  rw [T.top_val] at h
  exact h

private theorem hookSYT_le_m {a b : Nat} (T : HookSYT a b) :
    ∀ (m : Nat) (hm : m ≤ a + b), T.rowCount ⟨m, Nat.lt_succ_of_le hm⟩ ≤ m
  | 0, _ => by rw [T.zero_val]; exact Nat.le_refl 0
  | m + 1, hm => by
    have ih := hookSYT_le_m T m (Nat.le_of_succ_le hm)
    rcases T.step m (Nat.lt_of_succ_le hm) with hs | hs <;> omega

private theorem hookLastRowAux_spec {a b : Nat} (T : HookSYT a b) :
    ∀ (k : Nat) (hk : k ≤ a + b),
      T.rowCount ⟨k, Nat.lt_succ_of_le hk⟩ = a →
      ∃ hle : hookLastRowAux T k ≤ k,
        T.rowCount ⟨hookLastRowAux T k, Nat.lt_succ_of_le (Nat.le_trans hle hk)⟩ = a
  | 0, _, h0 => ⟨Nat.le_refl 0, h0⟩
  | k + 1, hk, hk1 => by
    by_cases hprev : T.rowCount ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ = a
    · rcases hookLastRowAux_spec T k (Nat.le_of_succ_le hk) hprev with ⟨hle, heq⟩
      simp only [hookLastRowAux, dif_pos hk, if_pos hprev]
      exact ⟨Nat.le_succ_of_le hle, heq⟩
    · simp only [hookLastRowAux, dif_pos hk, if_neg hprev]
      exact ⟨Nat.le_refl (k + 1), hk1⟩

private theorem hookLastRow_bounds {a b : Nat} (T : HookSYT a b) :
    ∃ hle : hookLastRow T ≤ a + b,
      a ≤ hookLastRow T ∧
      T.rowCount ⟨hookLastRow T, Nat.lt_succ_of_le hle⟩ = a := by
  rcases hookLastRowAux_spec T (a + b) (Nat.le_refl (a + b)) T.top_val with ⟨hle, heq⟩
  have hge : a ≤ hookLastRow T := by
    have h1 := hookSYT_le_m T (hookLastRow T) hle
    unfold hookLastRow at h1 ⊢
    omega
  exact ⟨hle, hge, heq⟩

/-! ### Section 4: Part 1 — Open Spaltenstein Stratum Lies in Closed Component -/

private theorem basis_in_hook_space {F : FieldData} {a b : Nat}
    (T : HookSYT a b) (fl : CompleteSpringerFlag F (hookN F a b))
    (hL : hookLastRow T ≤ a + b) (haL : a ≤ hookLastRow T)
    (v : Fin (a + b) → F.Carrier)
    (hv : (fl.space ⟨hookLastRow T, Nat.lt_succ_of_le hL⟩).mem v)
    (hv_top : ∀ ha : 1 ≤ a, v ⟨a - 1, by omega⟩ ≠ F.zero)
    (r : Nat) (hr1 : 1 ≤ r) (hra : r < a) (hsub : hookLastRow T - r ≤ a + b) :
    ∀ (s : Nat) (hs : s < a - r),
      (fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩).mem
        (stdBasis F (a + b) ⟨s, by omega⟩) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hs
    let W := fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩
    let d := a - 1 - s
    have hd1 : 1 ≤ d := by omega
    have hdr : r ≤ d := by omega
    have hdL : d ≤ hookLastRow T := by omega
    let w0 := iterN (hookN F a b) d v
    have hw0_in : W.mem w0 := by
      have h1 := flag_iterN_stable fl d (hookLastRow T) hdL hL v hv
      exact flag_mono_le fl (by omega : hookLastRow T - d ≤ hookLastRow T - r) hsub w0 h1
    let c : Fin s → F.Carrier := fun i => F.neg (w0 ⟨i.val, by omega⟩)
    let B : Fin s → (Fin (a + b) → F.Carrier) := fun i => stdBasis F (a + b) ⟨i.val, by omega⟩
    have hB_in : ∀ i : Fin s, W.mem (B i) := fun i => ih i.val i.isLt (Nat.lt_trans i.isLt hs)
    have hpref_in : W.mem (finLinComb F c B) := finLinComb_mem F W c B hB_in
    let topVal := v ⟨a - 1, by omega⟩
    have htop_ne : topVal ≠ F.zero := hv_top (by omega)
    have hcomb_in : W.mem (vecSmul F (F.inv topVal) (vecAdd F w0 (finLinComb F c B))) :=
      W.smul_mem (F.inv topVal) (W.add_mem hw0_in hpref_in)
    have heq : vecSmul F (F.inv topVal) (vecAdd F w0 (finLinComb F c B)) =
        stdBasis F (a + b) ⟨s, by omega⟩ := by
      funext t
      show F.mul (F.inv topVal) (F.add (w0 t) (finLinComb F c B t)) =
        if t = ⟨s, by omega⟩ then F.one else F.zero
      have hinj : ∀ i j : Fin s, (⟨i.val, by omega⟩ : Fin (a + b)) = ⟨j.val, by omega⟩ → i = j :=
        fun i j h => Fin.ext (by simpa using congrArg Fin.val h)
      by_cases hts : t.val < s
      · have hne : t ≠ ⟨s, by omega⟩ := fun h => Nat.ne_of_lt hts (congrArg Fin.val h)
        rw [if_neg hne]
        have hev := (finLinComb_eval F c (fun i : Fin s => (⟨i.val, by omega⟩ : Fin (a + b))) hinj t).1
          ⟨t.val, hts⟩ (Fin.ext rfl)
        rw [hev]
        show F.mul (F.inv topVal) (F.add (w0 t) (F.neg (w0 ⟨t.val, by omega⟩))) = F.zero
        have ht_eq : (⟨t.val, by omega⟩ : Fin (a + b)) = t := Fin.ext rfl
        rw [ht_eq, F.add_neg, f_mul_zero]
      · have hnone : ∀ i : Fin s, (⟨i.val, by omega⟩ : Fin (a + b)) ≠ t :=
          fun i hi => hts (by rw [← congrArg Fin.val hi]; exact i.isLt)
        rw [(finLinComb_eval F c (fun i : Fin s => (⟨i.val, by omega⟩ : Fin (a + b))) hinj t).2 hnone,
            f_add_zero]
        by_cases hteq : t.val = s
        · have ht' : t = ⟨s, by omega⟩ := Fin.ext hteq
          rw [if_pos ht']
          have hw0s : w0 t = topVal := by
            show iterN (hookN F a b) d v t = v ⟨a - 1, by omega⟩
            rw [iterN_hookN_pos F a b d hd1 v t, dif_pos (by omega)]
            congr 1; apply Fin.ext; dsimp only; omega
          rw [hw0s, f_inv_mul F topVal htop_ne]
        · have hne : t ≠ ⟨s, by omega⟩ := fun h => hteq (congrArg Fin.val h)
          rw [if_neg hne]
          have hw0gt : w0 t = F.zero := by
            show iterN (hookN F a b) d v t = F.zero
            rw [iterN_hookN_pos F a b d hd1 v t, dif_neg (by omega)]
          rw [hw0gt, f_mul_zero]
    rw [heq] at hcomb_in
    exact hcomb_in

private theorem part1_stratum_in_component (F : FieldData) (a b : Nat) (ha : 1 ≤ a)
    (T : HookSYT a b) (fl : CompleteSpringerFlag F (hookN F a b))
    (hstr : InHookStratum T fl) : InHookComponent T fl := by
  refine ⟨hstr.1, ?_⟩
  rcases hstr.2 with ⟨hL, v, hv, hvne⟩
  rcases hookLastRow_bounds T with ⟨_, haL, _⟩
  intro r hr1 hra hsub w ⟨x, hwx⟩
  have ha2 : 2 ≤ a := by omega
  have hv_top' : ∀ _ : 1 ≤ a, v ⟨a - 1, by omega⟩ ≠ F.zero := by
    intro _ hzero
    apply hvne
    funext t
    rw [iterN_hookN_pos F a b (a - 1) (by omega) v t]
    by_cases hlt : t.val + (a - 1) < a
    · rw [dif_pos hlt]
      have hidx : (⟨t.val + (a - 1), Nat.lt_of_lt_of_le hlt (Nat.le_add_right a b)⟩ : Fin (a + b)) =
          ⟨a - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]; exact hzero
    · rw [dif_neg hlt]; rfl
  let W := fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩
  let c : Fin (a - r) → F.Carrier := fun s => w ⟨s.val, by omega⟩
  let B : Fin (a - r) → (Fin (a + b) → F.Carrier) := fun s => stdBasis F (a + b) ⟨s.val, by omega⟩
  have hB_in : ∀ s : Fin (a - r), W.mem (B s) :=
    fun s => basis_in_hook_space T fl hL haL v hv hv_top' r hr1 hra hsub s.val s.isLt
  have hlin_in : W.mem (finLinComb F c B) := finLinComb_mem F W c B hB_in
  have hweq : finLinComb F c B = w := by
    funext t
    have hinj : ∀ i j : Fin (a - r), (⟨i.val, by omega⟩ : Fin (a + b)) = ⟨j.val, by omega⟩ → i = j :=
      fun i j h => Fin.ext (by simpa using congrArg Fin.val h)
    by_cases hlt : t.val < a - r
    · rw [(finLinComb_eval F c (fun s : Fin (a - r) => (⟨s.val, by omega⟩ : Fin (a + b))) hinj t).1
            ⟨t.val, hlt⟩ (Fin.ext rfl)]
    · have hnone : ∀ s : Fin (a - r), (⟨s.val, by omega⟩ : Fin (a + b)) ≠ t :=
        fun s hs => hlt (by rw [← congrArg Fin.val hs]; exact s.isLt)
      rw [(finLinComb_eval F c (fun s : Fin (a - r) => (⟨s.val, by omega⟩ : Fin (a + b))) hinj t).2 hnone]
      rw [← hwx, iterN_hookN_pos F a b r hr1 x t]
      rw [dif_neg (by omega)]
  rw [hweq] at hlin_in
  exact hlin_in

/-! ### Section 5: Part 2 — Exact Combinatorial Criterion for Hook Springer Fibers -/

private def hookCoords (a b p m : Nat) (hpa : p ≤ a) (_hpm : p ≤ m) (hmb : m ≤ p + b) :
    Fin m → Fin (a + b) :=
  fun i =>
    if h : i.val < p then
      ⟨i.val, by omega⟩
    else
      ⟨a + (i.val - p), by omega⟩

private theorem hookCoords_inj (a b p m : Nat) (hpa : p ≤ a) (hpm : p ≤ m) (hmb : m ≤ p + b) :
    ∀ i j : Fin m, hookCoords a b p m hpa hpm hmb i = hookCoords a b p m hpa hpm hmb j → i = j := by
  intro i j heq
  unfold hookCoords at heq
  by_cases hi : i.val < p <;> by_cases hj : j.val < p
  · rw [dif_pos hi, dif_pos hj] at heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · rw [dif_pos hi, dif_neg hj] at heq
    have := congrArg Fin.val heq; dsimp only at this; omega
  · rw [dif_neg hi, dif_pos hj] at heq
    have := congrArg Fin.val heq; dsimp only at this; omega
  · rw [dif_neg hi, dif_neg hj] at heq
    have := congrArg Fin.val heq; dsimp only at this
    exact Fin.ext (by omega)

private theorem hookCoords_cover (a b p m : Nat) (hpa : p ≤ a) (hpm : p ≤ m) (hmb : m ≤ p + b) :
    ∀ t : Fin (a + b),
      (t.val < p ∨ (a ≤ t.val ∧ t.val - a < m - p)) ↔
      ∃ i : Fin m, hookCoords a b p m hpa hpm hmb i = t := by
  intro t
  constructor
  · rintro (hlt | ⟨hge, hsub⟩)
    · refine ⟨⟨t.val, by omega⟩, ?_⟩
      unfold hookCoords
      rw [dif_pos hlt]
    · refine ⟨⟨p + (t.val - a), by omega⟩, ?_⟩
      unfold hookCoords
      rw [dif_neg (by dsimp only; omega)]
      exact Fin.ext (by dsimp only; omega)
  · rintro ⟨i, rfl⟩
    unfold hookCoords
    by_cases hi : i.val < p
    · rw [dif_pos hi]; exact Or.inl hi
    · rw [dif_neg hi]; exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩

private theorem part2_hook_criterion (F : FieldData) (a b : Nat) (ha : 1 ≤ a)
    (T1 T2 : HookSYT a b) :
    (∃ fl : CompleteSpringerFlag F (hookN F a b),
      InHookComponent T1 fl ∧ InHookComponent T2 fl) ↔
    HookInterCrit T1 T2 := by
  rcases hookLastRow_bounds T1 with ⟨hL1_le, hL1_ge, _⟩
  rcases hookLastRow_bounds T2 with ⟨hL2_le, hL2_ge, _⟩
  constructor
  · rintro ⟨fl, h1, h2⟩ r hr1 hra
    dsimp only
    intro hL
    let L := min (hookLastRow T1) (hookLastRow T2)
    let eTop := stdBasis F (a + b) ⟨a - 1, by omega⟩
    let w := iterN (hookN F a b) r eTop
    have hw_in : (fl.space ⟨L - r, Nat.lt_succ_of_le hL⟩).mem w := by
      by_cases hcmp : hookLastRow T1 ≤ hookLastRow T2
      · have hLeq : L = hookLastRow T1 := Nat.min_eq_left hcmp
        have hsub1 : hookLastRow T1 - r ≤ a + b := by omega
        have hmem := h1.2 r hr1 hra hsub1 w ⟨eTop, rfl⟩
        have hfin : (⟨hookLastRow T1 - r, Nat.lt_succ_of_le hsub1⟩ : Fin (a + b + 1)) =
            ⟨L - r, Nat.lt_succ_of_le hL⟩ := Fin.ext (by dsimp only; omega)
        rw [← hfin]; exact hmem
      · have hLeq : L = hookLastRow T2 := Nat.min_eq_right (Nat.le_of_not_le hcmp)
        have hsub2 : hookLastRow T2 - r ≤ a + b := by omega
        have hmem := h2.2 r hr1 hra hsub2 w ⟨eTop, rfl⟩
        have hfin : (⟨hookLastRow T2 - r, Nat.lt_succ_of_le hsub2⟩ : Fin (a + b + 1)) =
            ⟨L - r, Nat.lt_succ_of_le hL⟩ := Fin.ext (by dsimp only; omega)
        rw [← hfin]; exact hmem
    let u := min (T1.rowCount ⟨L - r, Nat.lt_succ_of_le hL⟩) (T2.rowCount ⟨L - r, Nat.lt_succ_of_le hL⟩)
    have hker : iterN (hookN F a b) u w = vecZero F (a + b) := by
      by_cases hcmp : T1.rowCount ⟨L - r, Nat.lt_succ_of_le hL⟩ ≤ T2.rowCount ⟨L - r, Nat.lt_succ_of_le hL⟩
      · have hueq : u = T1.rowCount ⟨L - r, Nat.lt_succ_of_le hL⟩ := Nat.min_eq_left hcmp
        rw [hueq]; exact h1.1 (L - r) hL w hw_in
      · have hueq : u = T2.rowCount ⟨L - r, Nat.lt_succ_of_le hL⟩ := Nat.min_eq_right (Nat.le_of_not_le hcmp)
        rw [hueq]; exact h2.1 (L - r) hL w hw_in
    rw [iterN_add] at hker
    by_cases hge : a ≤ r + u
    · exact hge
    · exfalso
      have hlt : u + r < a := by omega
      have hpos : 1 ≤ u + r := by omega
      let t0 : Fin (a + b) := ⟨a - 1 - (u + r), by omega⟩
      have hev : iterN (hookN F a b) (u + r) eTop t0 = F.zero := congrFun hker t0
      rw [iterN_hookN_pos F a b (u + r) hpos eTop t0, dif_pos (by dsimp only [t0]; omega)] at hev
      have hidx : (⟨t0.val + (u + r), Nat.lt_of_lt_of_le (by dsimp only [t0]; omega) (Nat.le_add_right a b)⟩ : Fin (a + b)) =
          ⟨a - 1, by omega⟩ := Fin.ext (by dsimp only [t0]; omega)
      unfold eTop stdBasis at hev
      rw [if_pos hidx] at hev
      exact F.zero_ne_one hev.symm
  · intro hcrit
    let p : Fin (a + b + 1) → Nat := fun m => min (T1.rowCount m) (T2.rowCount m)
    have hp_le_a : ∀ (m : Nat) (hm : m ≤ a + b), p ⟨m, Nat.lt_succ_of_le hm⟩ ≤ a :=
      fun m hm => Nat.le_trans (Nat.min_le_left _ _) (hookSYT_le_a T1 m hm)
    have hp_le_m : ∀ (m : Nat) (hm : m ≤ a + b), p ⟨m, Nat.lt_succ_of_le hm⟩ ≤ m :=
      fun m hm => Nat.le_trans (Nat.min_le_left _ _) (hookSYT_le_m T1 m hm)
    have hp_col : ∀ (m : Nat) (hm : m ≤ a + b), m ≤ p ⟨m, Nat.lt_succ_of_le hm⟩ + b := by
      intro m hm
      have h1 := T1.col_bound m hm
      have h2 := T2.col_bound m hm
      dsimp only [p]
      omega
    have hp_step : ∀ (m : Nat) (hm : m < a + b),
        p ⟨m, Nat.lt_succ_of_lt hm⟩ ≤ p ⟨m + 1, Nat.succ_lt_succ hm⟩ ∧
        p ⟨m + 1, Nat.succ_lt_succ hm⟩ ≤ p ⟨m, Nat.lt_succ_of_lt hm⟩ + 1 := by
      intro m hm
      rcases T1.step m hm with h1 | h1 <;> rcases T2.step m hm with h2 | h2 <;>
        (dsimp only [p]; omega)
    let sp : Fin (a + b + 1) → Subspace F (a + b) :=
      fun m => coordSubspace F (a + b) (fun t => t.val < p m ∨ (a ≤ t.val ∧ t.val - a < m.val - p m))
    let fl : CompleteSpringerFlag F (hookN F a b) :=
      { space := sp
        bot := fun v hv => by
          funext t
          apply hv t
          have hp0 : p ⟨0, Nat.zero_lt_succ (a + b)⟩ = 0 := by
            dsimp only [p]; rw [T1.zero_val, T2.zero_val]; rfl
          rw [hp0]
          intro h; rcases h with h1 | ⟨_, h2⟩
          · omega
          · dsimp only at h2; omega
        top := fun v t hnt => by
          exfalso; apply hnt
          have hptop : p ⟨a + b, Nat.lt_succ_self (a + b)⟩ = a := by
            dsimp only [p]; rw [T1.top_val, T2.top_val]; exact Nat.min_self a
          dsimp only
          rw [hptop]
          by_cases ht : t.val < a
          · exact Or.inl ht
          · exact Or.inr ⟨by omega, by omega⟩
        mono := fun m hm v hv t hnt => by
          apply hv t
          intro ht
          apply hnt
          have hs := hp_step m hm
          dsimp only at ht ⊢
          rcases ht with h1 | ⟨h2, h3⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨h2, by omega⟩
        n_stable := fun m hm v hv t hnt => by
          unfold hookN
          by_cases h1 : t.val + 1 < a
          · rw [dif_pos h1]
            apply hv ⟨t.val + 1, Nat.lt_of_lt_of_le h1 (Nat.le_add_right a b)⟩
            intro ht
            apply hnt
            have hs := hp_step m hm
            rcases ht with ha1 | ⟨ha2, _⟩
            · exact Or.inl (by dsimp only at ha1; omega)
            · dsimp only at ha2; omega
          · rw [dif_neg h1]
        has_basis := fun m hm =>
          coordSubspace_has_basis F
            (fun t : Fin (a + b) => t.val < p ⟨m, Nat.lt_succ_of_le hm⟩ ∨ (a ≤ t.val ∧ t.val - a < m - p ⟨m, Nat.lt_succ_of_le hm⟩))
            (hookCoords a b (p ⟨m, Nat.lt_succ_of_le hm⟩) m (hp_le_a m hm) (hp_le_m m hm) (hp_col m hm))
            (hookCoords_inj a b (p ⟨m, Nat.lt_succ_of_le hm⟩) m (hp_le_a m hm) (hp_le_m m hm) (hp_col m hm))
            (hookCoords_cover a b (p ⟨m, Nat.lt_succ_of_le hm⟩) m (hp_le_a m hm) (hp_le_m m hm) (hp_col m hm)) }
    have hcomp : ∀ (T : HookSYT a b),
        (∀ (m : Nat) (hm : m ≤ a + b), p ⟨m, Nat.lt_succ_of_le hm⟩ ≤ T.rowCount ⟨m, Nat.lt_succ_of_le hm⟩) →
        min (hookLastRow T1) (hookLastRow T2) ≤ hookLastRow T →
        InHookComponent T fl := by
      intro T hpT hLT
      constructor
      · intro m hm v hv
        show iterN (hookN F a b) (T.rowCount ⟨m, Nat.lt_succ_of_le hm⟩) v = vecZero F (a + b)
        by_cases hrc0 : T.rowCount ⟨m, Nat.lt_succ_of_le hm⟩ = 0
        · rw [hrc0]
          show v = vecZero F (a + b)
          have hm0 : m = 0 := by
            by_cases hm_pos : 0 < m
            · have h1 := hookSYT_mono T (show 1 ≤ m by omega) hm
              have hfirst := T.first_in_row (by omega)
              omega
            · omega
          subst hm0
          exact fl.bot v hv
        · funext t
          rw [iterN_hookN_pos F a b (T.rowCount ⟨m, Nat.lt_succ_of_le hm⟩) (by omega) v t]
          by_cases hlt : t.val + T.rowCount ⟨m, Nat.lt_succ_of_le hm⟩ < a
          · rw [dif_pos hlt]
            apply hv ⟨t.val + T.rowCount ⟨m, Nat.lt_succ_of_le hm⟩, Nat.lt_of_lt_of_le hlt (Nat.le_add_right a b)⟩
            have hle := hpT m hm
            intro h
            rcases h with h1 | ⟨h2, _⟩ <;> (dsimp only at *; omega)
          · rw [dif_neg hlt]; rfl
      · intro r hr1 hra hsub w ⟨x, hwx⟩ t hnt
        rw [← hwx, iterN_hookN_pos F a b r hr1 x t]
        have hL_le : min (hookLastRow T1) (hookLastRow T2) - r ≤ a + b := by omega
        have hcr := hcrit r hr1 hra hL_le
        have hmono1 := hookSYT_mono T1 (show min (hookLastRow T1) (hookLastRow T2) - r ≤ hookLastRow T - r by omega) hsub
        have hmono2 := hookSYT_mono T2 (show min (hookLastRow T1) (hookLastRow T2) - r ≤ hookLastRow T - r by omega) hsub
        have hpge : a ≤ r + p ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩ := by
          dsimp only [p] at hcr ⊢; omega
        have hge_p : p ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩ ≤ t.val := by
          by_cases hlt : t.val < p ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩
          · exact absurd (Or.inl hlt) hnt
          · omega
        rw [dif_neg (by omega)]
    exact ⟨fl,
      hcomp T1 (fun m hm => Nat.min_le_left _ _) (Nat.min_le_left _ _),
      hcomp T2 (fun m hm => Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩

/-! ### Section 6: Part 3 — Smallest Disjoint Example `λ = (3, 1)` -/

private def syt31_1 : HookSYT 3 1 where
  rowCount m := match m.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  zero_val := rfl
  top_val := rfl
  first_in_row _ := rfl
  step m hm := by
    match m with
    | 0 => exact Or.inr rfl
    | 1 => exact Or.inr rfl
    | 2 => exact Or.inr rfl
    | 3 => exact Or.inl rfl
    | m + 4 => omega
  col_bound m hm := by
    match m with
    | 0 => exact Nat.le_succ 0
    | 1 => exact Nat.le_succ 1
    | 2 => exact Nat.le_succ 2
    | 3 => exact Nat.le_succ 3
    | 4 => exact Nat.le_refl 4
    | _ + 5 => omega

private def syt31_2 : HookSYT 3 1 where
  rowCount m := match m.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | _ => 3
  zero_val := rfl
  top_val := rfl
  first_in_row _ := rfl
  step m hm := by
    match m with
    | 0 => exact Or.inr rfl
    | 1 => exact Or.inr rfl
    | 2 => exact Or.inl rfl
    | 3 => exact Or.inr rfl
    | m + 4 => omega
  col_bound m hm := by
    match m with
    | 0 => exact Nat.le_succ 0
    | 1 => exact Nat.le_succ 1
    | 2 => exact Nat.le_succ 2
    | 3 => exact Nat.le_refl 3
    | 4 => exact Nat.le_refl 4
    | _ + 5 => omega

private def syt31_3 : HookSYT 3 1 where
  rowCount m := match m.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | _ => 3
  zero_val := rfl
  top_val := rfl
  first_in_row _ := rfl
  step m hm := by
    match m with
    | 0 => exact Or.inr rfl
    | 1 => exact Or.inl rfl
    | 2 => exact Or.inr rfl
    | 3 => exact Or.inr rfl
    | m + 4 => omega
  col_bound m hm := by
    match m with
    | 0 => exact Nat.le_succ 0
    | 1 => exact Nat.le_succ 1
    | 2 => exact Nat.le_refl 2
    | 3 => exact Nat.le_refl 3
    | 4 => exact Nat.le_refl 4
    | _ + 5 => omega

private theorem part3_disjoint_3_1 :
    ∃ (T1 T2 T3 : HookSYT 3 1),
      ∀ (F : FieldData),
        (∃ fl : CompleteSpringerFlag F (hookN F 3 1), InHookComponent T1 fl ∧ InHookComponent T2 fl) ∧
        (∃ fl : CompleteSpringerFlag F (hookN F 3 1), InHookComponent T2 fl ∧ InHookComponent T3 fl) ∧
        ¬ (∃ fl : CompleteSpringerFlag F (hookN F 3 1), InHookComponent T1 fl ∧ InHookComponent T3 fl) := by
  refine ⟨syt31_1, syt31_2, syt31_3, fun F => ?_⟩
  have hL1 : hookLastRow syt31_1 = 3 := rfl
  have hL2 : hookLastRow syt31_2 = 4 := rfl
  have hL3 : hookLastRow syt31_3 = 4 := rfl
  refine ⟨?_, ?_, ?_⟩
  · apply (part2_hook_criterion F 3 1 (by omega) syt31_1 syt31_2).mpr
    intro r hr1 hra
    dsimp only
    intro _hL
    have hcases : r = 1 ∨ r = 2 := by omega
    rcases hcases with rfl | rfl
    · change 3 ≤ 1 + min 2 2; decide
    · change 3 ≤ 2 + min 1 1; decide
  · apply (part2_hook_criterion F 3 1 (by omega) syt31_2 syt31_3).mpr
    intro r hr1 hra
    dsimp only
    intro _hL
    have hcases : r = 1 ∨ r = 2 := by omega
    rcases hcases with rfl | rfl
    · change 3 ≤ 1 + min 2 2; decide
    · change 3 ≤ 2 + min 2 1; decide
  · intro hex
    have hcrit := (part2_hook_criterion F 3 1 (by omega) syt31_1 syt31_3).mp hex
    have hfail := hcrit 1 (by omega) (by omega) (by rw [hL1, hL3]; omega)
    change 3 ≤ 1 + min 2 1 at hfail
    exact absurd hfail (by decide)

/-! ### Section 7: Part 4 — Universal Intersection for Two-Row Rectangular Fibers `ℬ_{(k, k)}` -/

private theorem iterN_twoRowN (F : FieldData) (k : Nat) :
    ∀ (r : Nat) (v : Fin (2 * k) → F.Carrier) (t : Fin (2 * k)),
      iterN (twoRowN F k) r v t =
        if h : t.val + 2 * r < 2 * k then
          v ⟨t.val + 2 * r, h⟩
        else
          F.zero
  | 0, v, t => by
    show v t = if h : t.val + 2 * 0 < 2 * k then v ⟨t.val + 2 * 0, h⟩ else F.zero
    rw [dif_pos (by omega)]
    rfl
  | r + 1, v, t => by
    change (if h : t.val + 2 < 2 * k then iterN (twoRowN F k) r v ⟨t.val + 2, h⟩ else F.zero) = _
    by_cases h1 : t.val + 2 < 2 * k
    · rw [dif_pos h1, iterN_twoRowN F k r v ⟨t.val + 2, h1⟩]
      by_cases h2 : t.val + 2 * (r + 1) < 2 * k
      · have h2' : (⟨t.val + 2, h1⟩ : Fin (2 * k)).val + 2 * r < 2 * k := by dsimp only; omega
        rw [dif_pos h2', dif_pos h2]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · have h2' : ¬ ((⟨t.val + 2, h1⟩ : Fin (2 * k)).val + 2 * r < 2 * k) := by dsimp only; omega
        rw [dif_neg h2', dif_neg h2]
    · rw [dif_neg h1, dif_neg (by omega)]

private theorem part4_two_row_universal (F : FieldData) (k : Nat) :
    ∃ fl : CompleteSpringerFlag F (twoRowN F k),
      ∀ (cups : List (Cup k)), InTwoRowComponent cups fl := by
  let sp : Fin (2 * k + 1) → Subspace F (2 * k) :=
    fun m => coordSubspace F (2 * k) (fun t => t.val < m.val)
  let fl : CompleteSpringerFlag F (twoRowN F k) :=
    { space := sp
      bot := fun v hv => funext fun t => hv t (Nat.not_lt_zero t.val)
      top := fun _ t hnt => absurd t.isLt hnt
      mono := fun m hm v hv t hnt => hv t (fun h => hnt (Nat.lt_succ_of_lt h))
      n_stable := fun m hm v hv t hnt => by
        unfold twoRowN
        by_cases h2 : t.val + 2 < 2 * k
        · rw [dif_pos h2]
          exact hv ⟨t.val + 2, h2⟩ (by dsimp only at hnt ⊢; omega)
        · rw [dif_neg h2]
      has_basis := fun m hm =>
        coordSubspace_has_basis F
          (fun t : Fin (2 * k) => t.val < m)
          (fun i : Fin m => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)
          (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun t => ⟨fun h => ⟨⟨t.val, h⟩, Fin.ext rfl⟩,
                     fun ⟨i, hi⟩ => by rw [← congrArg Fin.val hi]; exact i.isLt⟩) }
  refine ⟨fl, fun cups c _ v hv t hnt => ?_⟩
  rw [iterN_twoRowN F k ((c.right - c.left + 1) / 2) v t]
  by_cases hlt : t.val + 2 * ((c.right - c.left + 1) / 2) < 2 * k
  · rw [dif_pos hlt]
    apply hv ⟨t.val + 2 * ((c.right - c.left + 1) / 2), hlt⟩
    have hodd := c.odd_diff
    have hlr := c.lt_lr
    dsimp only at hnt ⊢
    omega
  · rw [dif_neg hlt]

end OMA.S_mo_331876

theorem OMA.solution : type_of% @OMA.S_mo_331876.main :=
  ⟨OMA.S_mo_331876.part1_stratum_in_component,
   OMA.S_mo_331876.part2_hook_criterion,
   OMA.S_mo_331876.part3_disjoint_3_1,
   OMA.S_mo_331876.part4_two_row_universal⟩
