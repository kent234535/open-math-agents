import OMAStatements.S_mo_299062

open OMA.S_mo_299062

private lemma nzd_cancel {A : Type*} [CommRing A] {u a b : A}
    (hu : ∀ x : A, u * x = 0 → x = 0) (h : u * a = u * b) : a = b := by
  have h0 : u * (a - b) = 0 := by
    rw [sub_eq_add_neg, mul_add, mul_neg, h, add_neg_cancel]
  have hab : a - b = 0 := hu (a - b) h0
  have hadd := congrArg (· + b) hab
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at hadd
  exact hadd

private lemma part1 (A : Type) [CommRing A] (pi f : A)
    (hpi : ∀ a : A, pi * a = 0 → a = 0)
    (hf : ∀ a : A, f * a = 0 → a = 0) :
    IsFlatQuot pi f ↔ IsNZDModPi pi f := by
  constructor
  · intro hflat g ⟨h, hfg⟩
    have hfh : InPrincipal f (pi * h) := ⟨g, hfg.symm⟩
    rcases hflat h hfh with ⟨h', hh'⟩
    have heq : f * g = f * (pi * h') := by
      rw [hfg, hh', ← mul_assoc, mul_comm pi f, mul_assoc]
    exact ⟨h', nzd_cancel hf heq⟩
  · intro hnzd g ⟨h, hpig⟩
    have hpih : InPrincipal pi (f * h) := ⟨g, hpig.symm⟩
    rcases hnzd h hpih with ⟨h', hh'⟩
    have heq : pi * g = pi * (f * h') := by
      rw [hpig, hh', ← mul_assoc, mul_comm f pi, mul_assoc]
    exact ⟨h', nzd_cancel hpi heq⟩

private lemma finSumR_congr {R : Type*} [CommRing R] {m : Nat} {f g : Nat → R}
    (h : ∀ i, i < m → f i = g i) : finSumR m f = finSumR m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold finSumR
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private lemma finSumR_zero {R : Type*} [CommRing R] (m : Nat) :
    finSumR m (fun _ => (0 : R)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold finSumR
    rw [ih, add_zero]

private lemma finSumR_add {R : Type*} [CommRing R] (m : Nat) (f g : Nat → R) :
    finSumR m (fun i => f i + g i) = finSumR m f + finSumR m g := by
  induction m with
  | zero =>
    unfold finSumR
    rw [add_zero]
  | succ m ih =>
    unfold finSumR
    dsimp only
    rw [ih, add_assoc (finSumR m f) (finSumR m g), ← add_assoc (finSumR m g) (f m),
      add_comm (finSumR m g) (f m), add_assoc (f m) (finSumR m g),
      ← add_assoc (finSumR m f)]

private lemma finSumR_succ_left {R : Type*} [CommRing R] (m : Nat) (f : Nat → R) :
    finSumR (m + 1) f = f 0 + finSumR m (fun i => f (i + 1)) := by
  induction m with
  | zero =>
    unfold finSumR finSumR
    rw [zero_add, add_zero]
  | succ m ih =>
    unfold finSumR
    rw [ih, add_assoc]

private lemma finSumR_rev {R : Type*} [CommRing R] (m : Nat) (f : Nat → R) :
    finSumR m (fun i => f (m - 1 - i)) = finSumR m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [finSumR_succ_left]
    have h0 : m + 1 - 1 - 0 = m := by omega
    rw [h0]
    have htail : finSumR m (fun i => f (m + 1 - 1 - (i + 1))) =
        finSumR m (fun i => f (m - 1 - i)) := by
      apply finSumR_congr
      intro i hi
      congr 1
      omega
    rw [htail, ih, add_comm]
    rfl

private lemma finSumR_single {R : Type*} [CommRing R] {m k : Nat} (hk : k < m) (f : Nat → R)
    (h0 : ∀ i, i < m → i ≠ k → f i = 0) : finSumR m f = f k := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold finSumR
    if hmk : m = k then
      subst hmk
      have hz : finSumR m f = 0 := by
        rw [finSumR_congr (g := fun _ => 0) (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (by omega)),
          finSumR_zero]
      rw [hz, zero_add]
    else
      have hkm : k < m := by omega
      have hfm : f m = 0 := h0 m (Nat.lt_succ_self m) hmk
      rw [ih hkm (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne), hfm, add_zero]

private lemma nodeFiber_ext {k : Type*} {f g : NodeFiber k}
    (hc : f.const = g.const)
    (hx : ∀ i, f.xCoeff i = g.xCoeff i)
    (hy : ∀ j, f.yCoeff j = g.yCoeff j) : f = g := by
  cases f; cases g
  simp only at hc hx hy
  congr 1
  · funext i; exact hx i
  · funext j; exact hy j

private lemma field_one_ne_zero {k : Type*} [Field k] : (1 : k) ≠ 0 := by
  intro h10
  rcases exists_pair_ne k with ⟨a, b, hab⟩
  apply hab
  rw [← one_mul a, ← one_mul b, h10, zero_mul, zero_mul]

private lemma field_mul_eq_zero_right {k : Type*} [Field k] {a x : k}
    (ha : a ≠ 0) (h : a * x = 0) : x = 0 := by
  have h1 : (x * a) * a⁻¹ = 0 * a⁻¹ := congrArg (· * a⁻¹) (by rw [mul_comm, h])
  rw [mul_assoc, mul_inv_cancel₀ ha, mul_one, zero_mul] at h1
  exact h1

private lemma part2 :
    (∀ (k : Type) [CommRing k] (f g h : NodeFiber k),
      nfMul f g = nfMul g f ∧
      nfMul nfOne f = f ∧
      nfMul f (nfAdd g h) = nfAdd (nfMul f g) (nfMul f h) ∧
      nfMul (nfX (k := k)) (nfY (k := k)) = nfZero) ∧
    (∀ (k : Type) [Field k] (a b : k),
      (∀ g : NodeFiber k, nfMul (linSection a b) g = nfZero → g = nfZero) ↔
        (a ≠ 0 ∧ b ≠ 0)) ∧
    (∀ (k : Type) [Field k],
      (∃ g : NodeFiber k, g ≠ nfZero ∧ nfMul (linSection (1 : k) 0) g = nfZero) ∧
      (∀ g : NodeFiber k, nfMul (linSection (1 : k) 1) g = nfZero → g = nfZero)) := by
  have halg : ∀ (k : Type) [CommRing k] (f g h : NodeFiber k),
      nfMul f g = nfMul g f ∧
      nfMul nfOne f = f ∧
      nfMul f (nfAdd g h) = nfAdd (nfMul f g) (nfMul f h) ∧
      nfMul (nfX (k := k)) (nfY (k := k)) = nfZero := by
    intro k _ f g h
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply nodeFiber_ext
      · exact mul_comm f.const g.const
      · intro i
        dsimp only [nfMul]
        rw [mul_comm f.const (g.xCoeff i), mul_comm (f.xCoeff i) g.const,
          add_comm (g.xCoeff i * f.const) (g.const * f.xCoeff i)]
        congr 1
        rw [← finSumR_rev i (fun a => g.xCoeff a * f.xCoeff (i - 1 - a))]
        apply finSumR_congr
        intro a ha
        have h1 : i - 1 - (i - 1 - a) = a := by omega
        rw [h1, mul_comm]
      · intro j
        dsimp only [nfMul]
        rw [mul_comm f.const (g.yCoeff j), mul_comm (f.yCoeff j) g.const,
          add_comm (g.yCoeff j * f.const) (g.const * f.yCoeff j)]
        congr 1
        rw [← finSumR_rev j (fun a => g.yCoeff a * f.yCoeff (j - 1 - a))]
        apply finSumR_congr
        intro a ha
        have h1 : j - 1 - (j - 1 - a) = a := by omega
        rw [h1, mul_comm]
    · apply nodeFiber_ext
      · exact one_mul f.const
      · intro i
        dsimp only [nfMul, nfOne]
        rw [one_mul, zero_mul, add_zero,
          finSumR_congr (g := fun _ => 0) (fun a _ => zero_mul _), finSumR_zero, add_zero]
      · intro j
        dsimp only [nfMul, nfOne]
        rw [one_mul, zero_mul, add_zero,
          finSumR_congr (g := fun _ => 0) (fun a _ => zero_mul _), finSumR_zero, add_zero]
    · apply nodeFiber_ext
      · exact mul_add f.const g.const h.const
      · intro i
        dsimp only [nfMul, nfAdd]
        rw [mul_add, mul_add]
        have hs : finSumR i (fun a => f.xCoeff a * (g.xCoeff (i - 1 - a) + h.xCoeff (i - 1 - a))) =
            finSumR i (fun a => f.xCoeff a * g.xCoeff (i - 1 - a)) +
            finSumR i (fun a => f.xCoeff a * h.xCoeff (i - 1 - a)) := by
          rw [← finSumR_add]
          apply finSumR_congr
          intro a _
          exact mul_add _ _ _
        rw [hs]
        let A1 := f.const * g.xCoeff i
        let A2 := f.const * h.xCoeff i
        let B1 := f.xCoeff i * g.const
        let B2 := f.xCoeff i * h.const
        let C1 := finSumR i (fun a => f.xCoeff a * g.xCoeff (i - 1 - a))
        let C2 := finSumR i (fun a => f.xCoeff a * h.xCoeff (i - 1 - a))
        change (A1 + A2) + (B1 + B2) + (C1 + C2) = (A1 + B1 + C1) + (A2 + B2 + C2)
        rw [add_assoc A1 A2 (B1 + B2), ← add_assoc A2 B1 B2, add_comm A2 B1,
          add_assoc B1 A2 B2, ← add_assoc A1 B1 (A2 + B2),
          add_assoc (A1 + B1) (A2 + B2) (C1 + C2), ← add_assoc (A2 + B2) C1 C2,
          add_comm (A2 + B2) C1, add_assoc C1 (A2 + B2) C2, ← add_assoc (A1 + B1) C1]
      · intro j
        dsimp only [nfMul, nfAdd]
        rw [mul_add, mul_add]
        have hs : finSumR j (fun a => f.yCoeff a * (g.yCoeff (j - 1 - a) + h.yCoeff (j - 1 - a))) =
            finSumR j (fun a => f.yCoeff a * g.yCoeff (j - 1 - a)) +
            finSumR j (fun a => f.yCoeff a * h.yCoeff (j - 1 - a)) := by
          rw [← finSumR_add]
          apply finSumR_congr
          intro a _
          exact mul_add _ _ _
        rw [hs]
        let A1 := f.const * g.yCoeff j
        let A2 := f.const * h.yCoeff j
        let B1 := f.yCoeff j * g.const
        let B2 := f.yCoeff j * h.const
        let C1 := finSumR j (fun a => f.yCoeff a * g.yCoeff (j - 1 - a))
        let C2 := finSumR j (fun a => f.yCoeff a * h.yCoeff (j - 1 - a))
        change (A1 + A2) + (B1 + B2) + (C1 + C2) = (A1 + B1 + C1) + (A2 + B2 + C2)
        rw [add_assoc A1 A2 (B1 + B2), ← add_assoc A2 B1 B2, add_comm A2 B1,
          add_assoc B1 A2 B2, ← add_assoc A1 B1 (A2 + B2),
          add_assoc (A1 + B1) (A2 + B2) (C1 + C2), ← add_assoc (A2 + B2) C1 C2,
          add_comm (A2 + B2) C1, add_assoc C1 (A2 + B2) C2, ← add_assoc (A1 + B1) C1]
    · apply nodeFiber_ext
      · exact zero_mul 0
      · intro i
        dsimp only [nfMul, nfX, nfY, nfZero]
        rw [zero_mul, mul_zero, add_zero,
          finSumR_congr (g := fun _ => 0) (fun a _ => mul_zero _), finSumR_zero, add_zero]
      · intro j
        dsimp only [nfMul, nfX, nfY, nfZero]
        rw [zero_mul, zero_mul, add_zero,
          finSumR_congr (g := fun _ => 0) (fun a _ => zero_mul _), finSumR_zero, add_zero]
  have hnzd : ∀ (k : Type) [Field k] (a b : k),
      (∀ g : NodeFiber k, nfMul (linSection a b) g = nfZero → g = nfZero) ↔
        (a ≠ 0 ∧ b ≠ 0) := by
    intro k _ a b
    constructor
    · intro h
      constructor
      · intro ha0
        subst ha0
        have hmul : nfMul (linSection (0 : k) b) nfX = nfZero := by
          apply nodeFiber_ext
          · exact zero_mul 0
          · intro i
            dsimp only [nfMul, linSection, nfX, nfZero]
            rw [zero_mul, mul_zero, add_zero,
              finSumR_congr (g := fun _ => 0) (fun r _ => by
                if hr : r = 0 then rw [if_pos hr, zero_mul] else rw [if_neg hr, zero_mul]),
              finSumR_zero, add_zero]
          · intro j
            dsimp only [nfMul, linSection, nfX, nfZero]
            rw [zero_mul, mul_zero, add_zero,
              finSumR_congr (g := fun _ => 0) (fun r _ => mul_zero _), finSumR_zero, add_zero]
        have hx0 := congrArg (fun f : NodeFiber k => f.xCoeff 0) (h nfX hmul)
        dsimp only [nfX, nfZero] at hx0
        rw [if_pos rfl] at hx0
        exact field_one_ne_zero hx0
      · intro hb0
        subst hb0
        have hmul : nfMul (linSection a (0 : k)) nfY = nfZero := by
          apply nodeFiber_ext
          · exact zero_mul 0
          · intro i
            dsimp only [nfMul, linSection, nfY, nfZero]
            rw [zero_mul, mul_zero, add_zero,
              finSumR_congr (g := fun _ => 0) (fun r _ => mul_zero _), finSumR_zero, add_zero]
          · intro j
            dsimp only [nfMul, linSection, nfY, nfZero]
            rw [zero_mul, mul_zero, add_zero,
              finSumR_congr (g := fun _ => 0) (fun r _ => by
                if hr : r = 0 then rw [if_pos hr, zero_mul] else rw [if_neg hr, zero_mul]),
              finSumR_zero, add_zero]
        have hy0 := congrArg (fun f : NodeFiber k => f.yCoeff 0) (h nfY hmul)
        dsimp only [nfY, nfZero] at hy0
        rw [if_pos rfl] at hy0
        exact field_one_ne_zero hy0
    · rintro ⟨ha, hb⟩ g hmul
      have hc : g.const = 0 := by
        have hx0 := congrArg (fun f : NodeFiber k => f.xCoeff 0) hmul
        dsimp only [nfMul, linSection, nfZero, finSumR] at hx0
        rw [zero_mul, zero_add, if_pos rfl, add_zero] at hx0
        exact field_mul_eq_zero_right ha hx0
      apply nodeFiber_ext hc
      · intro i
        have hxi := congrArg (fun f : NodeFiber k => f.xCoeff (i + 1)) hmul
        dsimp only [nfMul, linSection, nfZero] at hxi
        rw [zero_mul, if_neg (by omega), zero_mul, add_zero, zero_add] at hxi
        rw [finSumR_single (Nat.zero_lt_succ i)] at hxi
        · simp only [ite_true, Nat.sub_zero] at hxi
          have hsub : i + 1 - 1 = i := by omega
          rw [hsub] at hxi
          exact field_mul_eq_zero_right ha hxi
        · intro r _ hr
          rw [if_neg hr, zero_mul]
      · intro j
        have hyj := congrArg (fun f : NodeFiber k => f.yCoeff (j + 1)) hmul
        dsimp only [nfMul, linSection, nfZero] at hyj
        rw [zero_mul, if_neg (by omega), zero_mul, add_zero, zero_add] at hyj
        rw [finSumR_single (Nat.zero_lt_succ j)] at hyj
        · simp only [ite_true, Nat.sub_zero] at hyj
          have hsub : j + 1 - 1 = j := by omega
          rw [hsub] at hyj
          exact field_mul_eq_zero_right hb hyj
        · intro r _ hr
          rw [if_neg hr, zero_mul]
  refine ⟨halg, hnzd, ?_⟩
  intro k _
  constructor
  · refine ⟨nfY, ?_, ?_⟩
    · intro h0
      have hy := congrArg (fun f : NodeFiber k => f.yCoeff 0) h0
      dsimp only [nfY, nfZero] at hy
      rw [if_pos rfl] at hy
      exact field_one_ne_zero hy
    · have hlin : linSection (1 : k) 0 = nfX := by
        apply nodeFiber_ext
        · rfl
        · intro _; rfl
        intro j
        dsimp only [linSection, nfX]
        if hj : j = 0 then rw [if_pos hj] else rw [if_neg hj]
      rw [hlin]
      exact (halg k nfX nfY nfZero).2.2.2
  · exact (hnzd k 1 1).2 ⟨field_one_ne_zero, field_one_ne_zero⟩

private lemma finDot_zero {k : Type*} [CommRing k] :
    ∀ {m : Nat} (c : Fin m → k), finDot c (fun _ => 0) = 0
  | 0, _ => rfl
  | _ + 1, c => by
    unfold finDot
    rw [finDot_zero (fun i => c i.castSucc), mul_zero, add_zero]

private lemma finDot_single {k : Type*} [CommRing k] :
    ∀ {m : Nat} (c : Fin m → k) (p : Fin m) (w : k),
      finDot c (fun t => if t = p then w else 0) = c p * w
  | 0, _, p, _ => Fin.elim0 p
  | m + 1, c, p, w => by
    unfold finDot
    dsimp only
    if hp : p = Fin.last m then
      subst hp
      have hcongr : (fun t : Fin m => if t.castSucc = Fin.last m then w else 0) = fun _ => 0 := by
        funext t
        have hne : t.castSucc ≠ Fin.last m := by
          intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
        rw [if_neg hne]
      rw [hcongr, finDot_zero, zero_add, if_pos rfl]
    else
      let p' : Fin m := ⟨p.val, by have := p.isLt; have : p.val ≠ m := fun hv => hp (Fin.ext hv); omega⟩
      have hpcast : p'.castSucc = p := Fin.ext rfl
      have hcongr : (fun t : Fin m => if t.castSucc = p then w else 0) =
          fun t => if t = p' then w else 0 := by
        funext t
        if ht : t = p' then
          subst ht; rw [if_pos hpcast, if_pos rfl]
        else
          have hne : t.castSucc ≠ p := fun h => ht (Fin.ext (by
            have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; exact this))
          rw [if_neg hne, if_neg ht]
      have hne_last : Fin.last m ≠ p := fun h => hp h.symm
      rw [hcongr, finDot_single (fun t => c t.castSucc) p' w, if_neg hne_last,
        mul_zero, add_zero, hpcast]

private lemma finDot_two_support {k : Type*} [CommRing k] :
    ∀ {m : Nat} (c : Fin m → k) (i j : Fin m), i ≠ j → ∀ (u v : k),
      finDot c (fun t => if t = i then u else if t = j then v else 0) =
      c i * u + c j * v
  | 0, _, i, _, _, _, _ => Fin.elim0 i
  | m + 1, c, i, j, hij, u, v => by
    unfold finDot
    dsimp only
    if hi : i = Fin.last m then
      subst hi
      have hjl : j ≠ Fin.last m := fun h => hij h.symm
      let j' : Fin m := ⟨j.val, by have := j.isLt; have : j.val ≠ m := fun hv => hjl (Fin.ext hv); omega⟩
      have hjcast : j'.castSucc = j := Fin.ext rfl
      have hcongr : (fun t : Fin m => if t.castSucc = Fin.last m then u else if t.castSucc = j then v else 0) =
          fun t => if t = j' then v else 0 := by
        funext t
        have hne : t.castSucc ≠ Fin.last m := by
          intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
        rw [if_neg hne]
        if ht : t = j' then
          subst ht; rw [if_pos hjcast, if_pos rfl]
        else
          have hnej : t.castSucc ≠ j := fun h => ht (Fin.ext (by
            have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; exact this))
          rw [if_neg hnej, if_neg ht]
      rw [hcongr, finDot_single (fun t => c t.castSucc) j' v, hjcast, if_pos rfl, add_comm]
    else if hj : j = Fin.last m then
      subst hj
      let i' : Fin m := ⟨i.val, by have := i.isLt; have : i.val ≠ m := fun hv => hi (Fin.ext hv); omega⟩
      have hicast : i'.castSucc = i := Fin.ext rfl
      have hcongr : (fun t : Fin m => if t.castSucc = i then u else if t.castSucc = Fin.last m then v else 0) =
          fun t => if t = i' then u else 0 := by
        funext t
        have hne : t.castSucc ≠ Fin.last m := by
          intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
        if ht : t = i' then
          subst ht; rw [if_pos hicast, if_pos rfl]
        else
          have hnei : t.castSucc ≠ i := fun h => ht (Fin.ext (by
            have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; exact this))
          rw [if_neg hnei, if_neg hne, if_neg ht]
      have hne_i : Fin.last m ≠ i := fun h => hi h.symm
      rw [hcongr, finDot_single (fun t => c t.castSucc) i' u, hicast, if_neg hne_i, if_pos rfl]
    else
      let i' : Fin m := ⟨i.val, by have := i.isLt; have : i.val ≠ m := fun hv => hi (Fin.ext hv); omega⟩
      let j' : Fin m := ⟨j.val, by have := j.isLt; have : j.val ≠ m := fun hv => hj (Fin.ext hv); omega⟩
      have hicast : i'.castSucc = i := Fin.ext rfl
      have hjcast : j'.castSucc = j := Fin.ext rfl
      have hij' : i' ≠ j' := fun h => hij (by rw [← hicast, ← hjcast, h])
      have hcongr : (fun t : Fin m => if t.castSucc = i then u else if t.castSucc = j then v else 0) =
          fun t => if t = i' then u else if t = j' then v else 0 := by
        funext t
        if hti : t = i' then
          subst hti; rw [if_pos hicast, if_pos rfl]
        else
          have hnei : t.castSucc ≠ i := fun h => hti (Fin.ext (by
            have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; exact this))
          rw [if_neg hnei, if_neg hti]
          if htj : t = j' then
            subst htj; rw [if_pos hjcast, if_pos rfl]
          else
            have hnej : t.castSucc ≠ j := fun h => htj (Fin.ext (by
              have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; exact this))
            rw [if_neg hnej, if_neg htj]
      have hne_i : Fin.last m ≠ i := fun h => hi h.symm
      have hne_j : Fin.last m ≠ j := fun h => hj h.symm
      rw [hcongr, finDot_two_support (fun t => c t.castSucc) i' j' hij' u v,
        hicast, hjcast, if_neg hne_i, if_neg hne_j, mul_zero, add_zero]

private lemma part3 (k : Type) [Field k] (n : Nat) (c : Fin (n + 2) → k)
    (hc : ∃ i : Fin (n + 2), c i ≠ 0) :
    ∃ x : Fin (n + 2) → k, (∃ j : Fin (n + 2), x j ≠ 0) ∧ finDot c x = 0 := by
  rcases hc with ⟨i, hi⟩
  let j : Fin (n + 2) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [j] at hv
    if h0 : i.val = 0 then
      rw [if_pos h0] at hv
      change i.val = 1 at hv
      omega
    else
      rw [if_neg h0] at hv
      change i.val = 0 at hv
      omega
  let x : Fin (n + 2) → k := fun t => if t = i then -(c j) else if t = j then c i else 0
  refine ⟨x, ⟨j, ?_⟩, ?_⟩
  · dsimp only [x]
    have hji : j ≠ i := fun h => hij h.symm
    rw [if_neg hji, if_pos rfl]
    exact hi
  · rw [finDot_two_support c i j hij (-(c j)) (c i), mul_neg, mul_comm (c j) (c i), neg_add_cancel]

private lemma finDot_add {k : Type*} [CommRing k] :
    ∀ {n : Nat} (l u v : Fin n → k),
      finDot l (fun i => u i + v i) = finDot l u + finDot l v
  | 0, _, _, _ => (add_zero 0).symm
  | _ + 1, l, u, v => by
    unfold finDot
    rw [finDot_add (fun i => l i.castSucc) (fun i => u i.castSucc) (fun i => v i.castSucc),
      mul_add, add_assoc (finDot _ _), ← add_assoc (finDot _ _) (l _ * u _),
      add_comm (finDot _ _) (l _ * u _), add_assoc (l _ * u _) (finDot _ _),
      ← add_assoc (finDot _ _)]

private lemma finDot_smul {k : Type*} [CommRing k] :
    ∀ {n : Nat} (l : Fin n → k) (t : k) (v : Fin n → k),
      finDot l (fun i => t * v i) = t * finDot l v
  | 0, _, _, _ => (mul_zero _).symm
  | _ + 1, l, t, v => by
    unfold finDot
    rw [finDot_smul (fun i => l i.castSucc) t (fun i => v i.castSucc),
      mul_add, ← mul_assoc (l _) t (v _), mul_comm (l _) t, mul_assoc t (l _) (v _)]

private lemma nodup_filter {α : Type*} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact nodup_filter p h.2
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨fun hmem => h.1 (List.mem_filter.mp hmem).1, nodup_filter p h.2⟩

private lemma filter_ne_of_not_mem {α : Type*} [DecidableEq α] (a : α) :
    ∀ {l : List α}, a ∉ l → l.filter (fun x => decide (x ≠ a)) = l
  | [], _ => rfl
  | c :: cs, hnot => by
    have hcne : c ≠ a := fun hca => hnot (by rw [hca]; exact List.Mem.head cs)
    have hcs : a ∉ cs := fun hm => hnot (List.Mem.tail c hm)
    rw [List.filter_cons]
    simp only [ne_eq, hcne, not_false_eq_true, decide_true, ↓reduceIte]
    rw [filter_ne_of_not_mem a hcs]

private lemma length_le_filter_ne_succ {α : Type*} [DecidableEq α] (b : α) :
    ∀ {l : List α}, l.Nodup → l.length ≤ (l.filter (fun x => decide (x ≠ b))).length + 1
  | [], _ => Nat.zero_le 1
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    if hab : a = b then
      subst hab
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      rw [filter_ne_of_not_mem a h.1]
      exact Nat.le_refl (l.length + 1)
    else
      have hdec : decide (a ≠ b) = true := decide_eq_true hab
      rw [hdec]
      simp only [↓reduceIte, List.length_cons]
      have ih := length_le_filter_ne_succ b h.2
      omega

private lemma pigeonhole_list {k : Type*} [DecidableEq k] :
    ∀ (bad cand : List k), cand.Nodup → bad.length < cand.length →
      ∃ x ∈ cand, x ∉ bad
  | [], [], _, hlen => by simp at hlen
  | [], a :: _, _, _ => ⟨a, List.Mem.head _, fun hm => by cases hm⟩
  | b :: bs, cand, hnd, hlen => by
    let cand' := cand.filter (fun x => decide (x ≠ b))
    have hnd' : cand'.Nodup := nodup_filter _ hnd
    have hle : cand.length ≤ cand'.length + 1 := length_le_filter_ne_succ b hnd
    have hlen' : bs.length < cand'.length := by
      simp only [List.length_cons] at hlen
      omega
    rcases pigeonhole_list bs cand' hnd' hlen' with ⟨x, hxmem, hxnot⟩
    have hxcand : x ∈ cand := (List.mem_filter.mp hxmem).1
    have hxb : x ≠ b := of_decide_eq_true (List.mem_filter.mp hxmem).2
    refine ⟨x, hxcand, fun hmem => ?_⟩
    cases hmem with
    | head => exact hxb rfl
    | tail _ h => exact hxnot h

private def seqList {k : Type*} (seq : Nat → k) : Nat → List k
  | 0 => []
  | m + 1 => seq m :: seqList seq m

private lemma seqList_length {k : Type*} (seq : Nat → k) (m : Nat) :
    (seqList seq m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [seqList, ih]

private lemma seqList_mem_lt {k : Type*} (seq : Nat → k) (hseq : ∀ i j, seq i = seq j → i = j) :
    ∀ (m n : Nat), seq n ∈ seqList seq m → n < m
  | 0, _, h => by cases h
  | m + 1, n, h => by
    rcases List.mem_cons.mp h with heq | h'
    · have hnm : n = m := hseq n m heq
      omega
    · exact Nat.lt_succ_of_lt (seqList_mem_lt seq hseq m n h')

private lemma seqList_nodup {k : Type*} (seq : Nat → k) (hseq : ∀ i j, seq i = seq j → i = j) :
    ∀ m : Nat, (seqList seq m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
    rw [seqList, List.nodup_cons]
    refine ⟨fun hm => Nat.lt_irrefl m (seqList_mem_lt seq hseq m m hm), seqList_nodup seq hseq m⟩

private lemma part4 (k : Type) [Field k] [DecidableEq k] (seq : Nat → k)
    (hseq : ∀ i j : Nat, seq i = seq j → i = j)
    (n : Nat) (ls : List (Fin n → k))
    (hls : ∀ l ∈ ls, ∃ v : Fin n → k, finDot l v ≠ 0) :
    ∃ w : Fin n → k, ∀ l ∈ ls, finDot l w ≠ 0 := by
  induction ls with
  | nil =>
    exact ⟨fun _ => 0, fun _ h => by cases h⟩
  | cons l0 rest ih =>
    rcases ih (fun l hl => hls l (List.Mem.tail l0 hl)) with ⟨w1, hw1⟩
    rcases hls l0 (List.Mem.head rest) with ⟨v0, hv0⟩
    let badVal : (Fin n → k) → k := fun l => -(finDot l w1) * (finDot l v0)⁻¹
    let bad : List k := (l0 :: rest).map badVal
    let cand : List k := seqList seq (bad.length + 1)
    have hnd : cand.Nodup := seqList_nodup seq hseq (bad.length + 1)
    have hlen : bad.length < cand.length := by
      rw [seqList_length]
      exact Nat.lt_succ_self bad.length
    rcases pigeonhole_list bad cand hnd hlen with ⟨t, _, htnot⟩
    refine ⟨fun i => w1 i + t * v0 i, fun l hl hzero => ?_⟩
    rw [finDot_add, finDot_smul] at hzero
    have hne_or : finDot l w1 ≠ 0 ∨ finDot l v0 ≠ 0 := by
      cases hl with
      | head => exact Or.inr hv0
      | tail _ hrest => exact Or.inl (hw1 l hrest)
    if hlv0 : finDot l v0 = 0 then
      rw [hlv0, mul_zero, add_zero] at hzero
      cases hne_or with
      | inl h1 => exact h1 hzero
      | inr h2 => exact h2 hlv0
    else
      have hmul : t * finDot l v0 = -(finDot l w1) := by
        have hadd := congrArg (-(finDot l w1) + ·) hzero
        rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at hadd
        exact hadd
      have hteq : t = badVal l := by
        have hr := congrArg (· * (finDot l v0)⁻¹) hmul
        rw [mul_assoc, mul_inv_cancel₀ hlv0, mul_one] at hr
        exact hr
      have htmem : t ∈ bad := by
        rw [hteq]
        exact List.mem_map_of_mem hl
      exact htnot htmem

theorem OMA.solution : type_of% @OMA.S_mo_299062.main :=
  ⟨part1, part2, part3, part4⟩
