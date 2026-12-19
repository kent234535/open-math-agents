import OMAStatements.S_mo_475905

open OMA.S_mo_475905

private theorem composeSub {T : Opens} {a b c : T.U} (h : Sub T a b) (k : Sub T b c) :
    Sub T a c := fun x hx => k x (h x hx)

private theorem leftSub (T : Opens) (a b : T.U) : Sub T (T.meet a b) a :=
  fun x hx => ((T.mem_meet a b x).mp hx).1

private theorem rightSub (T : Opens) (a b : T.U) : Sub T (T.meet a b) b :=
  fun x hx => ((T.mem_meet a b x).mp hx).2

private def chain {T : Opens} (A : Sections T) (x : Nat → T.X) (n : Nat) :
    Subsheaf A where
  has u s := ∀ i, i < n → T.mem u (x i) → ZeroGerm A u s (x i)
  zero u i _ hi := ⟨u, fun _ h => h, hi, A.res_zero _⟩
  sub u s t hs ht i hlt hi := by
    obtain ⟨v, hv, hxv, hzv⟩ := hs i hlt hi
    obtain ⟨w, hw, hxw, hzw⟩ := ht i hlt hi
    have l := leftSub T v w
    have r := rightSub T v w
    have k := composeSub l hv
    refine ⟨T.meet v w, k, (T.mem_meet _ _ _).mpr ⟨hxv, hxw⟩, ?_⟩
    rw [A.res_sub, ← A.trans hv l k s, ← A.trans hw r k t,
      hzv, hzw, A.res_zero, A.res_zero, A.sub_zero]
  act u d s hs i hlt hi := by
    obtain ⟨v, hv, hxv, hzv⟩ := hs i hlt hi
    refine ⟨v, hv, hxv, ?_⟩
    rw [A.res_act, hzv, A.act_zero]
  restrict u v hv s hs i hlt hi := by
    obtain ⟨w, hw, hxw, hzw⟩ := hs i hlt (hv _ hi)
    have l := leftSub T v w
    have r := rightSub T v w
    have k := composeSub r hw
    refine ⟨T.meet v w, l, (T.mem_meet _ _ _).mpr ⟨hi, hxw⟩, ?_⟩
    rw [A.trans hv l k, ← A.trans hw r k, hzw, A.res_zero]
  glue u s hs i hlt hi := by
    obtain ⟨v, hv, hxv, h⟩ := hs _ hi
    obtain ⟨w, hw, hxw, hzw⟩ := h i hlt hxv
    refine ⟨w, composeSub hw hv, hxw, ?_⟩
    rw [← A.trans hv hw (composeSub hw hv), hzw]

private theorem avoidEarlier (T : Opens) (x : Nat → T.X)
    (inj : ∀ i j, x i = x j → i = j) (n k : Nat) (hk : k ≤ n) :
    ∃ u, T.mem u (x n) ∧ ∀ i, i < k → ¬ T.mem u (x i) := by
  induction k with
  | zero => exact ⟨T.whole, T.all_mem _, fun i h => False.elim (Nat.not_lt_zero i h)⟩
  | succ k ih =>
    obtain ⟨u, hu, hu'⟩ := ih (by omega)
    have hne : x n ≠ x k := fun h => (by have := inj n k h; omega)
    refine ⟨T.meet u (T.withoutPoint (x k)), (T.mem_meet _ _ _).mpr
      ⟨hu, (T.mem_withoutPoint _ _).mpr hne⟩, ?_⟩
    intro i hi h
    obtain ⟨ha, hb⟩ := (T.mem_meet _ _ _).mp h
    by_cases he : i = k
    · exact (T.mem_withoutPoint _ _).mp hb (congrArg x he)
    · exact hu' i (by omega) ha

theorem OMA.solution : type_of% @OMA.S_mo_475905.main := by
  intro T A x inj nonzero
  refine ⟨chain A x, fun _ _ _ => Iff.rfl, ?_⟩
  intro n
  refine ⟨fun _ _ hs i hi h => hs i (by omega) h, ?_⟩
  obtain ⟨u, hu, s, hs⟩ := nonzero n
  obtain ⟨v, hv, avoid⟩ := avoidEarlier T x inj n n (Nat.le_refl n)
  have l := leftSub T u v
  refine ⟨T.meet u v, A.res l s, ?_, ?_⟩
  · intro i hi h
    exact False.elim (avoid i hi (rightSub T u v _ h))
  · intro h
    obtain ⟨w, hw, hxw, hzw⟩ :=
      h n (Nat.lt_succ_self n) ((T.mem_meet _ _ _).mpr ⟨hu, hv⟩)
    apply hs
    refine ⟨w, composeSub hw l, hxw, ?_⟩
    rw [← A.trans l hw (composeSub hw l), hzw]
