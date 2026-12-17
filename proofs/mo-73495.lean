import OMAStatements.S_mo_73495

/-!
# Proof of MathOverflow 73495 — Six-Term Exact Sequences in E-Theory

This file proves `OMA.S_mo_73495.main`:
1. Six-term exact sequences from Bott-periodic long exact sequences.
2. Exactness of directed colimits of six-term exact sequences (`DirColim`).
3. Left-exactness and Mittag-Leffler exactness of `ℕ`-indexed inverse limits (`InvLim`).
4. Explicit `lim¹ ≠ 0` obstruction on `0 → ℤ →[·2^n] ℤ →[mod 2^n] Fin (2^n) → 0`
   via the `2`-adic element `-1/3 ∈ ℤ₂ \ ℤ`.
-/

open OMA.S_mo_73495

/-! ## Section 1: Part 1 — Six-Term Exact Sequence from Bott Periodicity -/

private lemma part1_proof :
    ∀ (A0 B0 C0 A1 B1 C1 A2 : Type)
      [AddCommGroup A0] [AddCommGroup B0] [AddCommGroup C0]
      [AddCommGroup A1] [AddCommGroup B1] [AddCommGroup C1]
      [AddCommGroup A2]
      (i0 : AbHom A0 B0) (p0 : AbHom B0 C0) (d0 : AbHom C0 A1)
      (i1 : AbHom A1 B1) (p1 : AbHom B1 C1) (d1 : AbHom C1 A2)
      (β : AbHom A2 A0) (βinv : AbHom A0 A2),
      (∀ x, β.toFun (βinv.toFun x) = x) →
      (∀ y, βinv.toFun (β.toFun y) = y) →
      (∀ y, i0.toFun (β.toFun y) = 0 ↔ ∃ x, d1.toFun x = y) →
      IsExactAt i0 p0 →
      IsExactAt p0 d0 →
      IsExactAt d0 i1 →
      IsExactAt i1 p1 →
      IsExactAt p1 d1 →
      IsSixTermExact i0 p0 d0 i1 p1 (abComp β d1) := by
  intro A0 B0 C0 A1 B1 C1 A2 _ _ _ _ _ _ _ i0 p0 d0 i1 p1 d1 β βinv
    hβinv hβ hβex hi0p0 hp0d0 hd0i1 hi1p1 hp1d1
  refine ⟨?_, hi0p0, hp0d0, hd0i1, hi1p1, ?_⟩
  · intro y
    constructor
    · intro hy
      have hy' : i0.toFun (β.toFun (βinv.toFun y)) = 0 := by rw [hβinv y]; exact hy
      rcases (hβex (βinv.toFun y)).1 hy' with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      change β.toFun (d1.toFun x) = y
      rw [hx, hβinv y]
    · rintro ⟨x, hx⟩
      change β.toFun (d1.toFun x) = y at hx
      rw [← hx]
      exact (hβex (d1.toFun x)).2 ⟨x, rfl⟩
  · intro y
    constructor
    · intro hy
      change β.toFun (d1.toFun y) = 0 at hy
      have hd1 : d1.toFun y = 0 := by
        have h1 := congrArg βinv.toFun hy
        rw [hβ (d1.toFun y), βinv.map_zero] at h1
        exact h1
      exact (hp1d1 y).1 hd1
    · intro hex
      change β.toFun (d1.toFun y) = 0
      rw [(hp1d1 y).2 hex, β.map_zero]

/-! ## Section 2: Part 2 — Exactness of Directed Colimits of Six-Term Exact Sequences -/

private lemma dirEquiv_equiv {P : DirPoset} (D : DirSys P) :
    Equivalence (DirEquiv D) where
  refl p := ⟨p.1, P.le_refl p.1, P.le_refl p.1, rfl⟩
  symm := by
    rintro p q ⟨k, h1, h2, heq⟩
    exact ⟨k, h2, h1, heq.symm⟩
  trans := by
    rintro p q r ⟨k1, h1, h2, heq1⟩ ⟨k2, h3, h4, heq2⟩
    rcases P.directed k1 k2 with ⟨k, hk1, hk2⟩
    refine ⟨k, P.le_trans h1 hk1, P.le_trans h4 hk2, ?_⟩
    rw [← D.map_trans h1 hk1, heq1, D.map_trans h2 hk1]
    have hmid : D.map (P.le_trans h2 hk1) q.2 = D.map (P.le_trans h3 hk2) q.2 := rfl
    rw [hmid, ← D.map_trans h3 hk2, heq2, D.map_trans h4 hk2]

private lemma dirColim_exact {P : DirPoset} {D : DirSys P} {p q : Σ i, D.G i}
    (h : Quot.mk (DirEquiv D) p = Quot.mk (DirEquiv D) q) :
    DirEquiv D p q := by
  let _ : Setoid (Σ i, D.G i) := ⟨DirEquiv D, dirEquiv_equiv D⟩
  exact Quotient.exact h

private lemma dirColim_exactAt {P : DirPoset} {D1 D2 D3 : DirSys P}
    (f : DirSysHom D1 D2) (g : DirSysHom D2 D3)
    (hex : ∀ k, let _ := D2.inst k; let _ := D3.inst k
                ∀ y : D2.G k, g.hom k y = 0 ↔ ∃ x : D1.G k, f.hom k x = y) :
    IsDirColimExactAt f g := by
  intro y
  induction y using Quot.ind with
  | _ p =>
  rcases p with ⟨i, b⟩
  constructor
  · intro h0
    rcases dirColim_exact h0 with ⟨k, h1, h2, heq⟩
    let _ : AddCommGroup (D2.G k) := D2.inst k
    let _ : AddCommGroup (D3.G k) := D3.inst k
    have hgk : g.hom k (D2.map h1 b) = 0 := by
      rw [← g.comm h1 b, heq, D3.map_zero h2]
    rcases (hex k (D2.map h1 b)).1 hgk with ⟨a, ha⟩
    refine ⟨Quot.mk (DirEquiv D1) ⟨k, a⟩, ?_⟩
    apply Quot.sound
    refine ⟨k, P.le_refl k, h1, ?_⟩
    rw [D2.map_refl k, ha]
  · rintro ⟨x, hx⟩
    induction x using Quot.ind with
    | _ q =>
    rcases q with ⟨j, a⟩
    rcases dirColim_exact hx with ⟨k, h1, h2, heq⟩
    rcases P.directed k P.base with ⟨m, hkm, hbm⟩
    apply Quot.sound
    refine ⟨m, P.le_trans h2 hkm, hbm, ?_⟩
    let _ : AddCommGroup (D2.G k) := D2.inst k
    let _ : AddCommGroup (D3.G k) := D3.inst k
    let _ : AddCommGroup (D3.G m) := D3.inst m
    have hgk : g.hom k (D2.map h2 b) = 0 := by
      rw [← heq, f.comm h1 a]
      exact (hex k (f.hom k (D1.map h1 a))).2 ⟨D1.map h1 a, rfl⟩
    rw [← D3.map_trans h2 hkm, g.comm h2 b, hgk, D3.map_zero hkm, D3.map_zero hbm]

private lemma part2_proof :
    ∀ (P : DirPoset) (A0 B0 C0 A1 B1 C1 : DirSys P)
      (i0 : DirSysHom A0 B0) (p0 : DirSysHom B0 C0) (d0 : DirSysHom C0 A1)
      (i1 : DirSysHom A1 B1) (p1 : DirSysHom B1 C1) (d1 : DirSysHom C1 A0),
      (∀ k, let _ := A0.inst k; let _ := B0.inst k; let _ := C0.inst k
            let _ := A1.inst k; let _ := B1.inst k; let _ := C1.inst k
            (∀ y, i0.hom k y = 0 ↔ ∃ x, d1.hom k x = y) ∧
            (∀ y, p0.hom k y = 0 ↔ ∃ x, i0.hom k x = y) ∧
            (∀ y, d0.hom k y = 0 ↔ ∃ x, p0.hom k x = y) ∧
            (∀ y, i1.hom k y = 0 ↔ ∃ x, d0.hom k x = y) ∧
            (∀ y, p1.hom k y = 0 ↔ ∃ x, i1.hom k x = y) ∧
            (∀ y, d1.hom k y = 0 ↔ ∃ x, p1.hom k x = y)) →
      IsDirColimExactAt d1 i0 ∧
      IsDirColimExactAt i0 p0 ∧
      IsDirColimExactAt p0 d0 ∧
      IsDirColimExactAt d0 i1 ∧
      IsDirColimExactAt i1 p1 ∧
      IsDirColimExactAt p1 d1 := by
  intro P A0 B0 C0 A1 B1 C1 i0 p0 d0 i1 p1 d1 hex
  exact ⟨dirColim_exactAt d1 i0 (fun k => (hex k).1),
    dirColim_exactAt i0 p0 (fun k => (hex k).2.1),
    dirColim_exactAt p0 d0 (fun k => (hex k).2.2.1),
    dirColim_exactAt d0 i1 (fun k => (hex k).2.2.2.1),
    dirColim_exactAt i1 p1 (fun k => (hex k).2.2.2.2.1),
    dirColim_exactAt p1 d1 (fun k => (hex k).2.2.2.2.2)⟩

/-! ## Section 3: Part 3 — Inverse Limits: Left-Exactness & Mittag-Leffler Exactness -/

private lemma addHom_neg {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (h : A → B) (hadd : ∀ x y, h (x + y) = h x + h y) (hzero : h 0 = 0) (x : A) :
    h (-x) = -(h x) := by
  have h1 : h x + h (-x) = 0 := by rw [← hadd, add_neg_cancel, hzero]
  calc
    h (-x) = 0 + h (-x) := (zero_add _).symm
    _ = (-(h x) + h x) + h (-x) := by rw [neg_add_cancel]
    _ = -(h x) + (h x + h (-x)) := add_assoc _ _ _
    _ = -(h x) := by rw [h1, add_zero]

private lemma invLim_mittag_leffler (A B C : NatInvSys) (f : NatInvHom A B) (g : NatInvHom B C)
    (hex : ∀ n y, let _ := C.inst n; g.hom n y = 0 ↔ ∃ x, f.hom n x = y)
    (hsurj_g : ∀ n z, ∃ y, g.hom n y = z)
    (hsurj_A : ∀ n a, ∃ a', A.t n a' = a)
    (z : InvLim C) :
    ∃ y : InvLim B, invLimMap g y = z := by
  have hstep : ∀ n (yn : B.G n), g.hom n yn = z.1 n →
      ∃ yn1 : B.G (n + 1), g.hom (n + 1) yn1 = z.1 (n + 1) ∧ B.t n yn1 = yn := by
    intro n yn hyn
    let _ : AddCommGroup (A.G n) := A.inst n
    let _ : AddCommGroup (A.G (n + 1)) := A.inst (n + 1)
    let _ : AddCommGroup (B.G n) := B.inst n
    let _ : AddCommGroup (B.G (n + 1)) := B.inst (n + 1)
    let _ : AddCommGroup (C.G n) := C.inst n
    let _ : AddCommGroup (C.G (n + 1)) := C.inst (n + 1)
    rcases hsurj_g (n + 1) (z.1 (n + 1)) with ⟨w, hw⟩
    have hdiff0 : g.hom n (yn + -(B.t n w)) = 0 := by
      rw [g.hom_add n, addHom_neg (g.hom n) (g.hom_add n) (g.hom_zero n),
          ← g.comm n w, hw, z.2 n, hyn, add_neg_cancel]
    rcases (hex n (yn + -(B.t n w))).1 hdiff0 with ⟨a, ha⟩
    rcases hsurj_A n a with ⟨a', ha'⟩
    refine ⟨w + f.hom (n + 1) a', ?_, ?_⟩
    · have hgf : g.hom (n + 1) (f.hom (n + 1) a') = 0 :=
        (hex (n + 1) (f.hom (n + 1) a')).2 ⟨a', rfl⟩
      rw [g.hom_add (n + 1), hw, hgf, add_zero]
    · rw [B.t_add n, f.comm n a', ha', ha, add_comm yn (-(B.t n w)),
          ← add_assoc, add_neg_cancel, zero_add]
  let build : (n : Nat) → { y : B.G n // g.hom n y = z.1 n } :=
    Nat.rec
      ⟨Classical.choose (hsurj_g 0 (z.1 0)), Classical.choose_spec (hsurj_g 0 (z.1 0))⟩
      (fun n prev =>
        ⟨Classical.choose (hstep n prev.1 prev.2),
         (Classical.choose_spec (hstep n prev.1 prev.2)).1⟩)
  have hcompat : ∀ n, B.t n (build (n + 1)).1 = (build n).1 := fun n =>
    (Classical.choose_spec (hstep n (build n).1 (build n).2)).2
  refine ⟨⟨fun n => (build n).1, hcompat⟩, ?_⟩
  exact Subtype.ext (funext fun n => (build n).2)

private lemma part3_proof :
    ∀ (A B C : NatInvSys) (f : NatInvHom A B) (g : NatInvHom B C),
      (∀ n x y, f.hom n x = f.hom n y → x = y) →
      (∀ n y, let _ := C.inst n; g.hom n y = 0 ↔ ∃ x, f.hom n x = y) →
      (∀ x y : InvLim A, invLimMap f x = invLimMap f y → x = y) ∧
      (∀ y : InvLim B, invLimMap g y = invLimZero C ↔ ∃ x : InvLim A, invLimMap f x = y) ∧
      ((∀ n z, ∃ y, g.hom n y = z) →
       (∀ n a, ∃ a', A.t n a' = a) →
       ∀ z : InvLim C, ∃ y : InvLim B, invLimMap g y = z) := by
  intro A B C f g hinj hex
  refine ⟨?_, ?_, fun hsg hsA z => invLim_mittag_leffler A B C f g hex hsg hsA z⟩
  · intro x y hxy
    exact Subtype.ext (funext fun n => hinj n (x.1 n) (y.1 n)
      (congrFun (congrArg Subtype.val hxy) n))
  · intro y
    constructor
    · intro hy0
      have hexn : ∀ n, ∃ x : A.G n, f.hom n x = y.1 n := fun n =>
        (hex n (y.1 n)).1 (congrFun (congrArg Subtype.val hy0) n)
      let xn : ∀ n, A.G n := fun n => Classical.choose (hexn n)
      have hxn : ∀ n, f.hom n (xn n) = y.1 n := fun n => Classical.choose_spec (hexn n)
      have hcompat : ∀ n, A.t n (xn (n + 1)) = xn n := by
        intro n
        apply hinj n
        rw [← f.comm n (xn (n + 1)), hxn (n + 1), y.2 n, hxn n]
      refine ⟨⟨xn, hcompat⟩, ?_⟩
      exact Subtype.ext (funext hxn)
    · rintro ⟨x, hx⟩
      apply Subtype.ext
      funext n
      have hn : f.hom n (x.1 n) = y.1 n := congrFun (congrArg Subtype.val hx) n
      change g.hom n (y.1 n) = let _ := C.inst n; 0
      exact (hex n (y.1 n)).2 ⟨x.1 n, hn⟩

/-! ## Section 4: Part 4 — Explicit `lim¹ ≠ 0` Obstruction via `-1/3 ∈ ℤ₂ \ ℤ` -/

private lemma twoPowInt_eq (n : Nat) : twoPowInt n = (2 ^ n : Nat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [twoPowInt, ih, Nat.pow_succ]
    omega

private lemma twoPowInt_pos (n : Nat) : 0 < twoPowInt n := by
  rw [twoPowInt_eq]
  have h : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  omega

private def invThreeMod : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let r := invThreeMod n
    if (3 * r + 1) % 2 ^ (n + 1) = 0 then r else r + 2 ^ n

private lemma invThreeMod_props (n : Nat) :
    invThreeMod n < 2 ^ n ∧ (3 * invThreeMod n + 1) % 2 ^ n = 0 := by
  induction n with
  | zero => simp [invThreeMod]
  | succ n ih =>
    rcases ih with ⟨hlt, hmod⟩
    dsimp only [invThreeMod]
    by_cases h : (3 * invThreeMod n + 1) % 2 ^ (n + 1) = 0
    · rw [if_pos h]
      refine ⟨?_, h⟩
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
      omega
    · rw [if_neg h]
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
      have hq : 3 * invThreeMod n + 1 = 2 ^ n * ((3 * invThreeMod n + 1) / 2 ^ n) := by
        have hdiv := Nat.div_add_mod (3 * invThreeMod n + 1) (2 ^ n)
        rw [hmod, Nat.add_zero] at hdiv
        exact hdiv.symm
      let q := (3 * invThreeMod n + 1) / 2 ^ n
      have hqodd : q % 2 = 1 := by
        by_cases he : q % 2 = 0
        · exfalso
          apply h
          have hq2 : ∃ m, q = 2 * m := ⟨q / 2, by omega⟩
          rcases hq2 with ⟨m, hm⟩
          have hmul : 3 * invThreeMod n + 1 = 2 ^ (n + 1) * m := by
            calc
              3 * invThreeMod n + 1 = 2 ^ n * q := hq
              _ = 2 ^ n * (2 * m) := by rw [hm]
              _ = (2 ^ n * 2) * m := (Nat.mul_assoc _ _ _).symm
              _ = 2 ^ (n + 1) * m := by rw [hpow, Nat.mul_comm (2 ^ n) 2]
          rw [hmul, Nat.mul_mod_right]
        · omega
      refine ⟨by omega, ?_⟩
      have hq3 : ∃ m, q + 3 = 2 * m := ⟨(q + 3) / 2, by omega⟩
      rcases hq3 with ⟨m, hm⟩
      have hsum : 3 * (invThreeMod n + 2 ^ n) + 1 = 2 ^ (n + 1) * m := by
        calc
          3 * (invThreeMod n + 2 ^ n) + 1 = (3 * invThreeMod n + 1) + 2 ^ n * 3 := by omega
          _ = 2 ^ n * q + 2 ^ n * 3 := by rw [hq]
          _ = 2 ^ n * (q + 3) := (Nat.mul_add _ _ _).symm
          _ = 2 ^ n * (2 * m) := by rw [hm]
          _ = (2 ^ n * 2) * m := (Nat.mul_assoc _ _ _).symm
          _ = 2 ^ (n + 1) * m := by rw [hpow, Nat.mul_comm (2 ^ n) 2]
      rw [hsum, Nat.mul_mod_right]

private lemma invThreeMod_proj (n : Nat) :
    invThreeMod (n + 1) % 2 ^ n = invThreeMod n := by
  have hlt := (invThreeMod_props n).1
  dsimp only [invThreeMod]
  split
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hlt

private lemma part4_proof :
    (∀ n (a1 a2 : Int), twoPowInt n * a1 = twoPowInt n * a2 → a1 = a2) ∧
    (∀ n (b : Int), (modTwoPow n b).val = 0 ↔ ∃ a : Int, twoPowInt n * a = b) ∧
    (∀ n (c : Fin (2 ^ n)), ∃ b : Int, modTwoPow n b = c) ∧
    (∀ n (a : Int), twoPowInt (n + 1) * a = twoPowInt n * (2 * a)) ∧
    (∀ n (b : Int), projTwoPow n (modTwoPow (n + 1) b) = modTwoPow n b) ∧
    (∃ c : ∀ n, Fin (2 ^ n),
       (∀ n, projTwoPow n (c (n + 1)) = c n) ∧
       ¬ ∃ b : Int, ∀ n, modTwoPow n b = c n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n a1 a2 h
    have hpos := twoPowInt_pos n
    exact Int.eq_of_mul_eq_mul_left (by omega) h
  · intro n b
    have hpow : twoPowInt n = (2 ^ n : Nat) := twoPowInt_eq n
    have hpos : (0 : Int) < (2 ^ n : Nat) := by
      have : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2); omega
    have hnonneg : 0 ≤ b % (2 ^ n : Nat) := Int.emod_nonneg b (by omega)
    constructor
    · intro h0
      dsimp only [modTwoPow] at h0
      have hmod0 : b % (2 ^ n : Nat) = 0 := by omega
      refine ⟨b / (2 ^ n : Nat), ?_⟩
      rw [hpow]
      have hdiv := Int.mul_ediv_add_emod b (2 ^ n : Nat)
      rw [hmod0, Int.add_zero] at hdiv
      exact hdiv
    · rintro ⟨a, ha⟩
      dsimp only [modTwoPow]
      rw [← ha, hpow, Int.mul_emod_right]
      rfl
  · intro n c
    refine ⟨(c.val : Int), Fin.ext ?_⟩
    dsimp only [modTwoPow]
    have hlt : c.val < 2 ^ n := c.isLt
    have hmod : ((c.val : Int) % (2 ^ n : Nat)) = (c.val : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    omega
  · intro n a
    simp only [twoPowInt]
    rw [Int.mul_comm 2 (twoPowInt n), Int.mul_assoc]
  · intro n b
    apply Fin.ext
    dsimp only [projTwoPow, modTwoPow]
    have hpos1 : (0 : Int) < (2 ^ (n + 1) : Nat) := by
      have : 0 < 2 ^ (n + 1) := Nat.pow_pos (by decide : 0 < 2); omega
    have hpos0 : (0 : Int) < (2 ^ n : Nat) := by
      have : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2); omega
    have hnn1 : 0 ≤ b % (2 ^ (n + 1) : Nat) := Int.emod_nonneg b (by omega)
    have hnn0 : 0 ≤ b % (2 ^ n : Nat) := Int.emod_nonneg b (by omega)
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = (2 ^ n : Nat) * 2 := by
      rw [Nat.pow_succ]; omega
    have hmod : (b % (2 ^ (n + 1) : Nat)) % (2 ^ n : Nat) = b % (2 ^ n : Nat) := by
      have hdiv := Int.mul_ediv_add_emod b (2 ^ (n + 1) : Nat)
      have hb : b = (2 ^ n : Nat) * (2 * (b / (2 ^ (n + 1) : Nat))) + b % (2 ^ (n + 1) : Nat) := by
        rw [← Int.mul_assoc, ← hpow, hdiv]
      calc
        (b % (2 ^ (n + 1) : Nat)) % (2 ^ n : Nat)
            = ((2 ^ n : Nat) * (2 * (b / (2 ^ (n + 1) : Nat))) + b % (2 ^ (n + 1) : Nat)) % (2 ^ n : Nat) := by
              rw [Int.mul_add_emod_self_left]
        _ = b % (2 ^ n : Nat) := by rw [← hb]
    have h1 : (((b % (2 ^ (n + 1) : Nat)).toNat % 2 ^ n : Nat) : Int) =
        (b % (2 ^ (n + 1) : Nat)) % (2 ^ n : Nat) := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hnn1]
    have h2 : (((b % (2 ^ n : Nat)).toNat : Nat) : Int) = b % (2 ^ n : Nat) :=
      Int.toNat_of_nonneg hnn0
    omega
  · refine ⟨fun n => ⟨invThreeMod n, (invThreeMod_props n).1⟩, ?_, ?_⟩
    · intro n
      exact Fin.ext (invThreeMod_proj n)
    · rintro ⟨b, hb⟩
      let N : Nat := (3 * b + 1).natAbs + 1
      have hmodN : (b % (2 ^ N : Nat)).toNat = invThreeMod N :=
        congrArg Fin.val (hb N)
      have hposN : (0 : Int) < (2 ^ N : Nat) := by
        have : 0 < 2 ^ N := Nat.pow_pos (by decide : 0 < 2); omega
      have hnnN : 0 ≤ b % (2 ^ N : Nat) := Int.emod_nonneg b (by omega)
      have hb_eq : b % (2 ^ N : Nat) = (invThreeMod N : Int) := by omega
      have h3_dvd : (3 * invThreeMod N + 1) % 2 ^ N = 0 := (invThreeMod_props N).2
      have h3_int : (3 * (invThreeMod N : Int) + 1) % (2 ^ N : Nat) = 0 := by
        have hcast : ((3 * invThreeMod N + 1 : Nat) : Int) = 3 * (invThreeMod N : Int) + 1 := by
          omega
        rw [← hcast, ← Int.natCast_emod, h3_dvd]
        rfl
      have h3b_mod : (3 * b + 1) % (2 ^ N : Nat) = 0 := by
        have hdiv := Int.mul_ediv_add_emod b (2 ^ N : Nat)
        have hrew : 3 * b + 1 =
            (2 ^ N : Nat) * (3 * (b / (2 ^ N : Nat))) + (3 * (invThreeMod N : Int) + 1) := by
          have h3mul : 3 * ((2 ^ N : Nat) * (b / (2 ^ N : Nat))) =
              (2 ^ N : Nat) * (3 * (b / (2 ^ N : Nat))) := by
            rw [← Int.mul_assoc, Int.mul_comm 3 (2 ^ N : Nat), Int.mul_assoc]
          rw [← hb_eq, ← h3mul]
          omega
        rw [hrew, Int.mul_add_emod_self_left, h3_int]
      have hq := Int.mul_ediv_add_emod (3 * b + 1) (2 ^ N : Nat)
      rw [h3b_mod, Int.add_zero] at hq
      have hgt : (3 * b + 1).natAbs < 2 ^ N := by
        have hlt1 : N < 2 ^ N := Nat.lt_two_pow_self
        omega
      have hzero : 3 * b + 1 = 0 := by
        by_cases hq0 : (3 * b + 1) / (2 ^ N : Nat) = 0
        · rw [hq0, Int.mul_zero] at hq; exact hq.symm
        · have habs1 : 1 ≤ ((3 * b + 1) / (2 ^ N : Nat)).natAbs := by omega
          have hmul_abs : (3 * b + 1).natAbs =
              2 ^ N * ((3 * b + 1) / (2 ^ N : Nat)).natAbs := by
            have := congrArg Int.natAbs hq
            rw [Int.natAbs_mul, Int.natAbs_natCast] at this
            exact this.symm
          have hge : 2 ^ N ≤ (3 * b + 1).natAbs := by
            rw [hmul_abs]
            exact Nat.le_mul_of_pos_right (2 ^ N) (by omega)
          omega
      omega

/-! ## Section 5: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_73495.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩
