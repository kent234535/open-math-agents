import OMAStatements.S_mo_410652

namespace OMA.P_mo_410652

open OMA.S_mo_410652

-- ============================================================
-- Section 1: General Ring, Module, Homomorphism, and FG Helpers
-- ============================================================

private theorem mod_add_zero {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_neg_add {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

private theorem mod_neg_zero {R : CommRingData} (M : ModData R) : M.neg M.zero = M.zero := by
  have h := M.add_neg M.zero
  rw [M.zero_add] at h
  exact h

private theorem mod_neg_neg {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.neg (M.neg x) = x := by
  have h := M.add_neg (M.neg x)
  have h2 := congrArg (fun t => M.add x t) h
  rw [← M.add_assoc, M.add_neg, M.zero_add, mod_add_zero] at h2
  exact h2

private theorem mod_neg_add_dist {R : CommRingData} (M : ModData R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  have h : M.add (M.add x y) (M.add (M.neg x) (M.neg y)) = M.zero := by
    rw [M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc (M.neg x),
        M.add_neg, mod_add_zero, M.add_neg]
  have h2 := congrArg (fun t => M.add (M.neg (M.add x y)) t) h
  rw [← M.add_assoc, mod_neg_add, M.zero_add, mod_add_zero] at h2
  exact h2.symm

private theorem mod_sub_eq_zero_iff {R : CommRingData} (M : ModData R) (x y : M.Carrier) :
    M.add x (M.neg y) = M.zero ↔ x = y := by
  constructor
  · intro h
    have h2 := congrArg (fun t => M.add t y) h
    rw [M.add_assoc, mod_neg_add, mod_add_zero, M.zero_add] at h2
    exact h2
  · rintro rfl
    exact M.add_neg x

private theorem mod_smul_zero {R : CommRingData} (M : ModData R) (r : R.Carrier) :
    M.smul r M.zero = M.zero := by
  have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
    rw [← M.smul_add, M.zero_add, mod_add_zero]
  have h2 := congrArg (fun t => M.add (M.neg (M.smul r M.zero)) t) h1
  rw [← M.add_assoc, ← M.add_assoc, mod_neg_add, M.zero_add, M.zero_add] at h2
  exact h2

private theorem mod_smul_neg {R : CommRingData} (M : ModData R) (r : R.Carrier) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  have h1 : M.add (M.smul r x) (M.smul r (M.neg x)) = M.zero := by
    rw [← M.smul_add, M.add_neg, mod_smul_zero]
  have h2 := congrArg (fun t => M.add (M.neg (M.smul r x)) t) h1
  rw [← M.add_assoc, mod_neg_add, M.zero_add, mod_add_zero] at h2
  exact h2

private theorem mod_hom_zero {R : CommRingData} {M N : ModData R} (φ : ModHom M N) :
    φ.toFun M.zero = N.zero := by
  have h1 : N.add (φ.toFun M.zero) (φ.toFun M.zero) = N.add (φ.toFun M.zero) N.zero := by
    rw [← φ.map_add, M.zero_add, mod_add_zero]
  have h2 := congrArg (fun t => N.add (N.neg (φ.toFun M.zero)) t) h1
  rw [← N.add_assoc, ← N.add_assoc, mod_neg_add, N.zero_add, N.zero_add] at h2
  exact h2

private theorem mod_hom_neg {R : CommRingData} {M N : ModData R} (φ : ModHom M N) (x : M.Carrier) :
    φ.toFun (M.neg x) = N.neg (φ.toFun x) := by
  have h1 : N.add (φ.toFun x) (φ.toFun (M.neg x)) = N.zero := by
    rw [← φ.map_add, M.add_neg, mod_hom_zero]
  have h2 := congrArg (fun t => N.add (N.neg (φ.toFun x)) t) h1
  rw [← N.add_assoc, mod_neg_add, N.zero_add, mod_add_zero] at h2
  exact h2

private theorem mod_hom_finLinComb {R : CommRingData} {M N : ModData R} (φ : ModHom M N)
    (n : Nat) (c : Fin n → R.Carrier) (g : Fin n → M.Carrier) :
    φ.toFun (finLinComb R M n c g) = finLinComb R N n c (fun i => φ.toFun (g i)) := by
  induction n with
  | zero => exact mod_hom_zero φ
  | succ k ih =>
    dsimp only [finLinComb]
    rw [φ.map_add, φ.map_smul, ih]

private theorem finLinComb_neg {R : CommRingData} (M : ModData R)
    (n : Nat) (c : Fin n → R.Carrier) (g : Fin n → M.Carrier) :
    M.neg (finLinComb R M n c g) = finLinComb R M n c (fun i => M.neg (g i)) := by
  induction n with
  | zero => exact mod_neg_zero M
  | succ k ih =>
    dsimp only [finLinComb]
    rw [mod_neg_add_dist, mod_smul_neg, ih]

private theorem finLinComb_cast {R : CommRingData} (M : ModData R) {a b : Nat} (h : a = b)
    (c : Fin a → R.Carrier) (g : Fin a → M.Carrier) :
    finLinComb R M a c g =
    finLinComb R M b (fun i => c ⟨i.val, h ▸ i.isLt⟩) (fun i => g ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private theorem finLinComb_append {R : CommRingData} (M : ModData R)
    (m n : Nat) (c1 : Fin m → R.Carrier) (c2 : Fin n → R.Carrier)
    (g1 : Fin m → M.Carrier) (g2 : Fin n → M.Carrier) :
    M.add (finLinComb R M m c1 g1) (finLinComb R M n c2 g2) =
    finLinComb R M (m + n)
      (fun i => if h : i.val < m then c1 ⟨i.val, h⟩ else c2 ⟨i.val - m, by omega⟩)
      (fun i => if h : i.val < m then g1 ⟨i.val, h⟩ else g2 ⟨i.val - m, by omega⟩) := by
  induction m with
  | zero =>
    dsimp only [finLinComb]
    rw [M.zero_add, finLinComb_cast M (Nat.zero_add n)]
    have hc : c2 = fun i : Fin n =>
        if h : i.val < 0 then c1 ⟨i.val, h⟩ else c2 ⟨i.val - 0, by omega⟩ := funext fun i => by
      rw [dif_neg (Nat.not_lt_zero i.val)]
      exact congrArg c2 (Fin.ext (Nat.sub_zero i.val).symm)
    have hg : g2 = fun i : Fin n =>
        if h : i.val < 0 then g1 ⟨i.val, h⟩ else g2 ⟨i.val - 0, by omega⟩ := funext fun i => by
      rw [dif_neg (Nat.not_lt_zero i.val)]
      exact congrArg g2 (Fin.ext (Nat.sub_zero i.val).symm)
    rw [← hc, ← hg]
  | succ k ih =>
    rw [finLinComb_cast M (Nat.succ_add k n)]
    dsimp only [finLinComb]
    rw [M.add_assoc, ih (fun i => c1 i.succ) (fun i => g1 i.succ)]
    have hlt0 : (0 : Nat) < k + 1 := Nat.zero_lt_succ k
    rw [dif_pos hlt0, dif_pos hlt0]
    congr 1
    have hc : (fun i : Fin (k + n) => if h : i.val < k then c1 (⟨i.val, h⟩ : Fin k).succ
                else c2 ⟨i.val - k, by omega⟩) =
              (fun i : Fin (k + n) => if h : i.succ.val < k + 1 then c1 ⟨i.succ.val, h⟩
                else c2 ⟨i.succ.val - (k + 1), by omega⟩) := funext fun i =>
      if h : i.val < k then by
        have h1 : i.succ.val < k + 1 := by dsimp only [Fin.succ]; omega
        rw [dif_pos h, dif_pos h1]; rfl
      else by
        have h1 : ¬(i.succ.val < k + 1) := by dsimp only [Fin.succ]; omega
        rw [dif_neg h, dif_neg h1]
        exact congrArg c2 (Fin.ext (show i.val - k = i.succ.val - (k + 1) by dsimp only [Fin.succ]; omega))
    have hg : (fun i : Fin (k + n) => if h : i.val < k then g1 (⟨i.val, h⟩ : Fin k).succ
                else g2 ⟨i.val - k, by omega⟩) =
              (fun i : Fin (k + n) => if h : i.succ.val < k + 1 then g1 ⟨i.succ.val, h⟩
                else g2 ⟨i.succ.val - (k + 1), by omega⟩) := funext fun i =>
      if h : i.val < k then by
        have h1 : i.succ.val < k + 1 := by dsimp only [Fin.succ]; omega
        rw [dif_pos h, dif_pos h1]; rfl
      else by
        have h1 : ¬(i.succ.val < k + 1) := by dsimp only [Fin.succ]; omega
        rw [dif_neg h, dif_neg h1]
        exact congrArg g2 (Fin.ext (show i.val - k = i.succ.val - (k + 1) by dsimp only [Fin.succ]; omega))
    rw [hc, hg]

/-- Constructive finite lifting across a surjection (zero `Classical.choice`). -/
private theorem fin_lift {A B : Type} (f : A → B) (hsurj : ∀ b : B, ∃ a : A, f a = b) :
    ∀ (n : Nat) (g : Fin n → B), ∃ l : Fin n → A, ∀ i : Fin n, f (l i) = g i := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro g
    rcases hsurj (g ⟨0, Nat.zero_lt_succ k⟩) with ⟨a0, ha0⟩
    rcases ih (fun i => g i.succ) with ⟨l', hl'⟩
    refine ⟨fun i => if h : i.val = 0 then a0 else l' ⟨i.val - 1, by omega⟩, fun i => ?_⟩
    dsimp only
    exact if h : i.val = 0 then by
      rw [dif_pos h, ha0]
      exact congrArg g (Fin.ext h.symm)
    else by
      rw [dif_neg h, hl' ⟨i.val - 1, by omega⟩]
      exact congrArg g (Fin.ext (by dsimp only [Fin.succ]; omega))

private theorem isFG_of_surj {R : CommRingData} {M N : ModData R} (φ : ModHom M N)
    (hsurj : ∀ y : N.Carrier, ∃ x : M.Carrier, φ.toFun x = y) (hM : ModData.IsFG R M) :
    ModData.IsFG R N := by
  rcases hM with ⟨n, g, hgen⟩
  refine ⟨n, fun i => φ.toFun (g i), fun y => ?_⟩
  rcases hsurj y with ⟨x, rfl⟩
  rcases hgen x with ⟨c, rfl⟩
  exact ⟨c, mod_hom_finLinComb φ n c g⟩

private theorem isFG_of_bij {R : CommRingData} {M N : ModData R} (φ : ModHom M N)
    (hinj : ∀ x1 x2 : M.Carrier, φ.toFun x1 = φ.toFun x2 → x1 = x2)
    (hsurj : ∀ y : N.Carrier, ∃ x : M.Carrier, φ.toFun x = y) :
    ModData.IsFG R M ↔ ModData.IsFG R N := by
  constructor
  · exact isFG_of_surj φ hsurj
  · intro ⟨n, gN, hgen⟩
    rcases fin_lift φ.toFun hsurj n gN with ⟨gM, hgM⟩
    refine ⟨n, gM, fun x => ?_⟩
    rcases hgen (φ.toFun x) with ⟨c, hc⟩
    refine ⟨c, hinj x (finLinComb R M n c gM) ?_⟩
    rw [mod_hom_finLinComb φ n c gM]
    have hfun : (fun i => φ.toFun (gM i)) = gN := funext hgM
    rw [hfun]
    exact hc

-- ============================================================
-- Section 2: Part 1a & 1b (4-Term Exact Sequence & FG Transfer)
-- ============================================================

private theorem cechDiff0_zero {R : CommRingData} (G : TwoCoverGluing R) :
    cechDiff0 G (G.M0.zero, G.M1.zero) = G.M01.zero := by
  dsimp only [cechDiff0]
  rw [mod_hom_zero G.rho0, mod_hom_zero G.rho1, mod_neg_zero, G.M01.zero_add]

private theorem cechDiff0_add_p {R : CommRingData} (G : TwoCoverGluing R)
    (p q : G.M0.Carrier × G.M1.Carrier) :
    cechDiff0 G (G.M0.add p.1 q.1, G.M1.add p.2 q.2) =
    G.M01.add (cechDiff0 G p) (cechDiff0 G q) := by
  dsimp only [cechDiff0]
  rw [G.rho0.map_add, G.rho1.map_add, mod_neg_add_dist,
      G.M01.add_assoc, ← G.M01.add_assoc (G.rho0.toFun q.1),
      G.M01.add_comm (G.rho0.toFun q.1) (G.M01.neg (G.rho1.toFun p.2)),
      G.M01.add_assoc (G.M01.neg (G.rho1.toFun p.2)), ← G.M01.add_assoc]

private theorem cechDiff0_neg_p {R : CommRingData} (G : TwoCoverGluing R)
    (p : G.M0.Carrier × G.M1.Carrier) :
    cechDiff0 G (G.M0.neg p.1, G.M1.neg p.2) = G.M01.neg (cechDiff0 G p) := by
  dsimp only [cechDiff0]
  rw [mod_hom_neg G.rho0, mod_hom_neg G.rho1, mod_neg_add_dist]

private def cechH1Proj_hom {R : CommRingData} (G : TwoCoverGluing R) :
    ModHom G.M01 (cechH1Mod G) where
  toFun := cechH1Proj G
  map_add _ _ := rfl
  map_smul _ _ := rfl

private theorem cechH1Proj_eq_zero_iff {R : CommRingData} (G : TwoCoverGluing R)
    (x : G.M01.Carrier) :
    cechH1Proj G x = (cechH1Mod G).zero ↔
    ∃ p : G.M0.Carrier × G.M1.Carrier, cechDiff0 G p = x := by
  constructor
  · intro h
    let inIm : CechH1 G → Prop :=
      Quot.lift (fun y => ∃ p : G.M0.Carrier × G.M1.Carrier, cechDiff0 G p = y)
        (fun y1 y2 ⟨p, hp⟩ => propext ⟨
          fun ⟨q, hq⟩ => by
            refine ⟨(G.M0.add q.1 (G.M0.neg p.1), G.M1.add q.2 (G.M1.neg p.2)), ?_⟩
            rw [cechDiff0_add_p G q (G.M0.neg p.1, G.M1.neg p.2), cechDiff0_neg_p G p, hq, ← hp,
                mod_neg_add_dist, mod_neg_neg, G.M01.add_comm (G.M01.neg y1),
                G.M01.add_comm y1, G.M01.add_assoc, mod_neg_add, mod_add_zero],
          fun ⟨q, hq⟩ => by
            refine ⟨(G.M0.add p.1 q.1, G.M1.add p.2 q.2), ?_⟩
            rw [cechDiff0_add_p, ← hp, hq, G.M01.add_assoc, mod_neg_add, mod_add_zero]⟩)
    have h0 : inIm (cechH1Mod G).zero := ⟨(G.M0.zero, G.M1.zero), cechDiff0_zero G⟩
    rw [← h] at h0
    exact h0
  · rintro ⟨p, rfl⟩
    exact Quot.sound ⟨p, by rw [mod_neg_zero, mod_add_zero]⟩

private theorem part1a_exact_seq (R : CommRingData) (G : TwoCoverGluing R) :
    (∀ x y : GlobalSections G, x.1 = y.1 → x = y) ∧
    (∀ p : G.M0.Carrier × G.M1.Carrier,
      cechDiff0 G p = G.M01.zero ↔ ∃ x : GlobalSections G, x.1 = p) ∧
    (∀ c : CechH1 G, ∃ x : G.M01.Carrier, cechH1Proj G x = c) ∧
    (∀ x : G.M01.Carrier,
      cechH1Proj G x = (cechH1Mod G).zero ↔ ∃ p : G.M0.Carrier × G.M1.Carrier, cechDiff0 G p = x) := by
  refine ⟨?_, ?_, ?_, cechH1Proj_eq_zero_iff G⟩
  · intro x y h; exact Subtype.ext h
  · intro p
    constructor
    · intro h
      have heq : G.rho0.toFun p.1 = G.rho1.toFun p.2 := (mod_sub_eq_zero_iff G.M01 _ _).mp h
      exact ⟨⟨p, heq⟩, rfl⟩
    · rintro ⟨⟨p', hp'⟩, rfl⟩
      exact (mod_sub_eq_zero_iff G.M01 _ _).mpr hp'
  · intro c
    exact Quot.inductionOn c fun x => ⟨x, rfl⟩

private theorem part1b_fg_transfer (R : CommRingData) (G : TwoCoverGluing R) :
    (ModData.IsFG R G.M01 → ModData.IsFG R (cechH1Mod G)) ∧
    (ModData.IsFG R G.M0 → ModData.IsFG R G.M1 →
      ModData.IsFG R (cechH1Mod G) → ModData.IsFG R G.M01) := by
  constructor
  · exact isFG_of_surj (cechH1Proj_hom G) (fun c => Quot.inductionOn c fun x => ⟨x, rfl⟩)
  · rintro ⟨n0, g0, hg0⟩ ⟨n1, g1, hg1⟩ ⟨nc, gc, hgc⟩
    rcases fin_lift (cechH1Proj G) (fun c => Quot.inductionOn c fun x => ⟨x, rfl⟩) nc gc with
      ⟨lift, hlift⟩
    let g01 : Fin (n0 + n1) → G.M01.Carrier :=
      fun i => if h : i.val < n0 then G.rho0.toFun (g0 ⟨i.val, h⟩)
               else G.M01.neg (G.rho1.toFun (g1 ⟨i.val - n0, by omega⟩))
    let gAll : Fin ((n0 + n1) + nc) → G.M01.Carrier :=
      fun i => if h : i.val < n0 + n1 then g01 ⟨i.val, h⟩
               else lift ⟨i.val - (n0 + n1), by omega⟩
    refine ⟨(n0 + n1) + nc, gAll, fun x => ?_⟩
    rcases hgc (cechH1Proj G x) with ⟨cc, hcc⟩
    let x' := finLinComb R G.M01 nc cc lift
    have hproj_eq : cechH1Proj G x' = cechH1Proj G x := by
      have h1 := mod_hom_finLinComb (cechH1Proj_hom G) nc cc lift
      dsimp only [cechH1Proj_hom] at h1
      have hfun : (fun i => cechH1Proj G (lift i)) = gc := funext hlift
      rw [hfun] at h1
      exact h1.trans hcc.symm
    have hdiff0 : cechH1Proj G (G.M01.add x (G.M01.neg x')) = (cechH1Mod G).zero := by
      change (cechH1Mod G).add (cechH1Proj G x) ((cechH1Mod G).neg (cechH1Proj G x')) = (cechH1Mod G).zero
      rw [hproj_eq]
      exact (cechH1Mod G).add_neg (cechH1Proj G x)
    rcases (cechH1Proj_eq_zero_iff G _).mp hdiff0 with ⟨⟨m0, m1⟩, hm⟩
    rcases hg0 m0 with ⟨c0, hc0⟩
    rcases hg1 m1 with ⟨c1, hc1⟩
    let c01 : Fin (n0 + n1) → R.Carrier :=
      fun i => if h : i.val < n0 then c0 ⟨i.val, h⟩ else c1 ⟨i.val - n0, by omega⟩
    let cAll : Fin ((n0 + n1) + nc) → R.Carrier :=
      fun i => if h : i.val < n0 + n1 then c01 ⟨i.val, h⟩ else cc ⟨i.val - (n0 + n1), by omega⟩
    refine ⟨cAll, ?_⟩
    have hx_split : x = G.M01.add (cechDiff0 G (m0, m1)) x' := by
      rw [hm, G.M01.add_assoc, mod_neg_add, mod_add_zero]
    rw [hx_split]
    dsimp only [cechDiff0]
    rw [hc0, hc1, mod_hom_finLinComb G.rho0, mod_hom_finLinComb G.rho1, finLinComb_neg]
    have hcomb1 : G.M01.add (finLinComb R G.M01 n0 c0 (fun i => G.rho0.toFun (g0 i)))
                            (finLinComb R G.M01 n1 c1 (fun i => G.M01.neg (G.rho1.toFun (g1 i)))) =
                  finLinComb R G.M01 (n0 + n1) c01 g01 :=
      finLinComb_append G.M01 n0 n1 c0 c1 (fun i => G.rho0.toFun (g0 i))
        (fun i => G.M01.neg (G.rho1.toFun (g1 i)))
    rw [hcomb1]
    exact finLinComb_append G.M01 (n0 + n1) nc c01 cc g01 lift

-- ============================================================
-- Section 3: Part 2 (qcqs Mayer-Vietoris Long Exact Sequence)
-- ============================================================

private theorem part2_qcqs_mayer_vietoris (R : CommRingData) (S : MayerVietorisSystem R)
    (hacyc : ∀ (q : Nat), 1 ≤ q → ∀ y : (S.cover q).Carrier, y = (S.cover q).zero) :
    (∀ z : (S.total 1).Carrier, ∃ x : (S.inter 0).Carrier, (S.delta 0).toFun x = z) ∧
    (∀ (q : Nat), 1 ≤ q →
      (∀ x1 x2 : (S.inter q).Carrier, (S.delta q).toFun x1 = (S.delta q).toFun x2 → x1 = x2) ∧
      (∀ z : (S.total (q + 1)).Carrier, ∃ x : (S.inter q).Carrier, (S.delta q).toFun x = z) ∧
      (ModData.IsFG R (S.inter q) ↔ ModData.IsFG R (S.total (q + 1)))) := by
  constructor
  · intro z
    exact (S.exact_total 0 z).mp (hacyc 1 (Nat.le_refl 1) ((S.jMap 1).toFun z))
  · intro q hq
    have hinj : ∀ x1 x2 : (S.inter q).Carrier,
        (S.delta q).toFun x1 = (S.delta q).toFun x2 → x1 = x2 := by
      intro x1 x2 heq
      have h0 : (S.delta q).toFun ((S.inter q).add x1 ((S.inter q).neg x2)) = (S.total (q + 1)).zero := by
        rw [(S.delta q).map_add, mod_hom_neg (S.delta q), heq, (S.total (q + 1)).add_neg]
      rcases (S.exact_inter q _).mp h0 with ⟨y, hy⟩
      rw [hacyc q hq y, mod_hom_zero (S.rMap q)] at hy
      exact (mod_sub_eq_zero_iff (S.inter q) x1 x2).mp hy.symm
    have hsurj : ∀ z : (S.total (q + 1)).Carrier, ∃ x : (S.inter q).Carrier, (S.delta q).toFun x = z := by
      intro z
      exact (S.exact_total q z).mp (hacyc (q + 1) (by omega) ((S.jMap (q + 1)).toFun z))
    exact ⟨hinj, hsurj, isFG_of_bij (S.delta q) hinj hsurj⟩

-- ============================================================
-- Section 4: Part 3 (Affine Line with Doubled Origin over Z[t])
-- ============================================================

/-- Build a 1-variable monomial list for `f : Int -> Int` on degrees `0, ..., n - 1`. -/
private def mkPoly1List (f : Int → Int) : Nat → List (Nat × Int)
  | 0 => []
  | n + 1 => (n, f (n : Int)) :: mkPoly1List f n

private theorem poly1ActRaw_mkPoly1List_one (f : Int → Int) (n : Nat) (k : Int) :
    poly1ActRaw (mkPoly1List f n) (fun j => if j = 0 then 1 else 0) k =
    if 0 ≤ k ∧ k < (n : Int) then f k else 0 := by
  induction n with
  | zero =>
    dsimp only [mkPoly1List, poly1ActRaw]
    have hnot : ¬(0 ≤ k ∧ k < ((0 : Nat) : Int)) := by omega
    rw [if_neg hnot]
  | succ m ih =>
    dsimp only [mkPoly1List, poly1ActRaw]
    rw [ih]
    exact if heq : k = (m : Int) then by
      subst heq
      have h0 : (m : Int) - (m : Int) = 0 := by omega
      have h1 : 0 ≤ (m : Int) ∧ (m : Int) < ((m + 1 : Nat) : Int) := by omega
      have h2 : ¬(0 ≤ (m : Int) ∧ (m : Int) < (m : Int)) := by omega
      rw [if_pos h0, if_pos h1, if_neg h2, Int.mul_one, Int.add_zero]
    else by
      have h0 : k - (m : Int) ≠ 0 := by omega
      rw [if_neg h0, Int.mul_zero, Int.zero_add]
      exact if hlt : 0 ≤ k ∧ k < (m : Int) then by
        have h1 : 0 ≤ k ∧ k < ((m + 1 : Nat) : Int) := by omega
        rw [if_pos hlt, if_pos h1]
      else by
        have h1 : ¬(0 ≤ k ∧ k < ((m + 1 : Nat) : Int)) := by omega
        rw [if_neg hlt, if_neg h1]

private theorem poly1SubMod_isFG : ModData.IsFG poly1Ring poly1SubMod := by
  let one1 : poly1SubMod.Carrier :=
    ⟨⟨fun k => if k = 0 then 1 else 0,
      ⟨1, fun k hk => if_neg (by omega)⟩⟩,
     fun k hk => if_neg (by omega)⟩
  refine ⟨1, fun _ => one1, fun f => ?_⟩
  rcases f.1.2 with ⟨N, hN⟩
  let p : Poly1 := Quot.mk poly1Rel (mkPoly1List f.1.1 N)
  refine ⟨fun _ => p, ?_⟩
  dsimp only [finLinComb]
  rw [mod_add_zero]
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change f.1.1 k = poly1ActRaw (mkPoly1List f.1.1 N) (fun j => if j = 0 then 1 else 0) k
  rw [poly1ActRaw_mkPoly1List_one]
  exact if h : 0 ≤ k ∧ k < (N : Int) then by
    rw [if_pos h]
  else by
    rw [if_neg h]
    exact if hneg : k < 0 then f.2 k hneg
    else hN k (by omega)

private theorem laurent1_joint_bound :
    ∀ (n : Nat) (g : Fin n → Laurent1),
      ∃ B : Nat, ∀ (i : Fin n) (k : Int), B ≤ k.natAbs → (g i).1 k = 0 := by
  intro n
  induction n with
  | zero => intro _; exact ⟨0, fun i => nomatch i⟩
  | succ m ih =>
    intro g
    rcases (g ⟨0, Nat.zero_lt_succ m⟩).2 with ⟨B0, hB0⟩
    rcases ih (fun i => g i.succ) with ⟨B1, hB1⟩
    refine ⟨max B0 B1, fun i k hk => ?_⟩
    exact if h0 : i.val = 0 then by
      have hi : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext h0
      rw [hi]
      exact hB0 k (by omega)
    else by
      have hi : i = (⟨i.val - 1, by omega⟩ : Fin m).succ := Fin.ext (by dsimp only [Fin.succ]; omega)
      rw [hi]
      exact hB1 ⟨i.val - 1, by omega⟩ k (by omega)

private theorem poly1_smul_vanish_below (p : Poly1) (f : Laurent1) (B : Nat)
    (hf : ∀ k : Int, k < -(B : Int) → f.1 k = 0) :
    ∀ k : Int, k < -(B : Int) → (laurent1Mod.smul p f).1 k = 0 :=
  Quot.inductionOn p fun L k hk => by
    change poly1ActRaw L f.1 k = 0
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, c⟩
      dsimp only [poly1ActRaw]
      rw [hf (k - (a : Int)) (by omega), Int.mul_zero, Int.zero_add, ih]

private theorem laurent1_finLinComb_vanish_below (n : Nat) (c : Fin n → Poly1)
    (g : Fin n → Laurent1) (B : Nat)
    (hg : ∀ (i : Fin n) (k : Int), k < -(B : Int) → (g i).1 k = 0) :
    ∀ k : Int, k < -(B : Int) → (finLinComb poly1Ring laurent1Mod n c g).1 k = 0 := by
  induction n with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro k hk
    dsimp only [finLinComb]
    change (laurent1Mod.smul (c ⟨0, Nat.zero_lt_succ m⟩) (g ⟨0, Nat.zero_lt_succ m⟩)).1 k +
           (finLinComb poly1Ring laurent1Mod m (fun i => c i.succ) (fun i => g i.succ)).1 k = 0
    rw [poly1_smul_vanish_below _ _ B (hg ⟨0, Nat.zero_lt_succ m⟩) k hk,
        ih (fun i => c i.succ) (fun i => g i.succ) (fun i => hg i.succ) k hk]
    rfl

private theorem laurent1Mod_not_isFG : ¬ ModData.IsFG poly1Ring laurent1Mod := by
  rintro ⟨n, g, hgen⟩
  rcases laurent1_joint_bound n g with ⟨B, hB⟩
  let k0 : Int := -((B + 1 : Nat) : Int)
  let tNeg : Laurent1 :=
    ⟨fun k => if k = k0 then 1 else 0,
     ⟨B + 2, fun k hk => if_neg (by omega)⟩⟩
  rcases hgen tNeg with ⟨c, hc⟩
  have hval := congrFun (congrArg Subtype.val hc) k0
  have h0 : (finLinComb poly1Ring laurent1Mod n c g).1 k0 = 0 :=
    laurent1_finLinComb_vanish_below n c g B (fun i k hk => hB i k (by omega)) k0 (by omega)
  rw [h0] at hval
  dsimp only [tNeg] at hval
  rw [if_pos rfl] at hval
  omega

private theorem doubledLine_H1_not_isFG : ¬ ModData.IsFG poly1Ring (cechH1Mod doubledLineGluing) := by
  intro hfg
  exact laurent1Mod_not_isFG
    ((part1b_fg_transfer poly1Ring doubledLineGluing).2 poly1SubMod_isFG poly1SubMod_isFG hfg)

private theorem part3_doubled_line :
    ModData.IsFG poly1Ring doubledLineGluing.M0 ∧
    ModData.IsFG poly1Ring doubledLineGluing.M1 ∧
    ¬ ModData.IsFG poly1Ring doubledLineGluing.M01 ∧
    ¬ ModData.IsFG poly1Ring (cechH1Mod doubledLineGluing) :=
  ⟨poly1SubMod_isFG, poly1SubMod_isFG, laurent1Mod_not_isFG, doubledLine_H1_not_isFG⟩

-- ============================================================
-- Section 5: Part 4 (Affine Plane with Doubled Origin over Z[x, y])
-- ============================================================

/-- Build a 2-variable monomial list for row `a` and columns `0, ..., m - 1`. -/
private def mkPoly2Row (f : Int → Int → Int) (a : Nat) : Nat → List (Nat × Nat × Int)
  | 0 => []
  | m + 1 => (a, m, f (a : Int) (m : Int)) :: mkPoly2Row f a m

/-- Build a 2-variable monomial list for rows `0, ..., n - 1` and columns `0, ..., N - 1`. -/
private def mkPoly2Grid (f : Int → Int → Int) (N : Nat) : Nat → List (Nat × Nat × Int)
  | 0 => []
  | n + 1 => mkPoly2Row f n N ++ mkPoly2Grid f N n

private theorem poly2ActRaw_append (U V : List (Nat × Nat × Int)) (g : Int → Int → Int) (i j : Int) :
    poly2ActRaw (U ++ V) g i j = poly2ActRaw U g i j + poly2ActRaw V g i j := by
  induction U with
  | nil => dsimp only [List.nil_append, poly2ActRaw]; omega
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    dsimp only [List.cons_append, poly2ActRaw]; rw [ih]; omega

private theorem poly2ActRaw_row_one (f : Int → Int → Int) (a m : Nat) (i j : Int) :
    poly2ActRaw (mkPoly2Row f a m) (fun u v => if u = 0 ∧ v = 0 then 1 else 0) i j =
    if i = (a : Int) ∧ 0 ≤ j ∧ j < (m : Int) then f i j else 0 := by
  induction m with
  | zero =>
    dsimp only [mkPoly2Row, poly2ActRaw]
    have hnot : ¬(i = (a : Int) ∧ 0 ≤ j ∧ j < ((0 : Nat) : Int)) := by omega
    rw [if_neg hnot]
  | succ k ih =>
    dsimp only [mkPoly2Row, poly2ActRaw]
    rw [ih]
    exact if heq : i = (a : Int) ∧ j = (k : Int) then by
      rcases heq with ⟨hi, hj⟩
      subst hi; subst hj
      have h0 : (a : Int) - (a : Int) = 0 ∧ (k : Int) - (k : Int) = 0 := by omega
      have h1 : (a : Int) = (a : Int) ∧ 0 ≤ (k : Int) ∧ (k : Int) < ((k + 1 : Nat) : Int) := by omega
      have h2 : ¬((a : Int) = (a : Int) ∧ 0 ≤ (k : Int) ∧ (k : Int) < (k : Int)) := by omega
      rw [if_pos h0, if_pos h1, if_neg h2, Int.mul_one, Int.add_zero]
    else by
      have h0 : ¬(i - (a : Int) = 0 ∧ j - (k : Int) = 0) := by omega
      rw [if_neg h0, Int.mul_zero, Int.zero_add]
      exact if hlt : i = (a : Int) ∧ 0 ≤ j ∧ j < (k : Int) then by
        have h1 : i = (a : Int) ∧ 0 ≤ j ∧ j < ((k + 1 : Nat) : Int) := by omega
        rw [if_pos hlt, if_pos h1]
      else by
        have h1 : ¬(i = (a : Int) ∧ 0 ≤ j ∧ j < ((k + 1 : Nat) : Int)) := by omega
        rw [if_neg hlt, if_neg h1]

private theorem poly2ActRaw_grid_one (f : Int → Int → Int) (N n : Nat) (i j : Int) :
    poly2ActRaw (mkPoly2Grid f N n) (fun u v => if u = 0 ∧ v = 0 then 1 else 0) i j =
    if 0 ≤ i ∧ i < (n : Int) ∧ 0 ≤ j ∧ j < (N : Int) then f i j else 0 := by
  induction n with
  | zero =>
    dsimp only [mkPoly2Grid, poly2ActRaw]
    have hnot : ¬(0 ≤ i ∧ i < ((0 : Nat) : Int) ∧ 0 ≤ j ∧ j < (N : Int)) := by omega
    rw [if_neg hnot]
  | succ k ih =>
    dsimp only [mkPoly2Grid]
    rw [poly2ActRaw_append, poly2ActRaw_row_one, ih]
    exact if hi : i = (k : Int) then by
      subst hi
      have hnot : ¬(0 ≤ (k : Int) ∧ (k : Int) < (k : Int) ∧ 0 ≤ j ∧ j < (N : Int)) := by omega
      rw [if_neg hnot, Int.add_zero]
      exact if hj : 0 ≤ j ∧ j < (N : Int) then by
        have h1 : (k : Int) = (k : Int) ∧ 0 ≤ j ∧ j < (N : Int) := ⟨rfl, hj⟩
        have h2 : 0 ≤ (k : Int) ∧ (k : Int) < ((k + 1 : Nat) : Int) ∧ 0 ≤ j ∧ j < (N : Int) := by omega
        rw [if_pos h1, if_pos h2]
      else by
        have h1 : ¬((k : Int) = (k : Int) ∧ 0 ≤ j ∧ j < (N : Int)) := fun h => hj h.2
        have h2 : ¬(0 ≤ (k : Int) ∧ (k : Int) < ((k + 1 : Nat) : Int) ∧ 0 ≤ j ∧ j < (N : Int)) := by omega
        rw [if_neg h1, if_neg h2]
    else by
      have hnot1 : ¬(i = (k : Int) ∧ 0 ≤ j ∧ j < (N : Int)) := fun h => hi h.1
      rw [if_neg hnot1, Int.zero_add]
      exact if hlt : 0 ≤ i ∧ i < (k : Int) ∧ 0 ≤ j ∧ j < (N : Int) then by
        have h2 : 0 ≤ i ∧ i < ((k + 1 : Nat) : Int) ∧ 0 ≤ j ∧ j < (N : Int) := by omega
        rw [if_pos hlt, if_pos h2]
      else by
        have h2 : ¬(0 ≤ i ∧ i < ((k + 1 : Nat) : Int) ∧ 0 ≤ j ∧ j < (N : Int)) := by omega
        rw [if_neg hlt, if_neg h2]

private theorem poly2SubMod_isFG : ModData.IsFG poly2Ring poly2SubMod := by
  let one2 : poly2SubMod.Carrier :=
    ⟨⟨fun i j => if i = 0 ∧ j = 0 then 1 else 0,
      ⟨1, fun i j hij => if_neg (by omega)⟩⟩,
     fun i j hij => if_neg (by omega)⟩
  refine ⟨1, fun _ => one2, fun f => ?_⟩
  rcases f.1.2 with ⟨N, hN⟩
  let p : Poly2 := Quot.mk poly2Rel (mkPoly2Grid f.1.1 N N)
  refine ⟨fun _ => p, ?_⟩
  dsimp only [finLinComb]
  rw [mod_add_zero]
  apply Subtype.ext
  apply Subtype.ext
  funext i; funext j
  change f.1.1 i j = poly2ActRaw (mkPoly2Grid f.1.1 N N) (fun u v => if u = 0 ∧ v = 0 then 1 else 0) i j
  rw [poly2ActRaw_grid_one]
  exact if h : 0 ≤ i ∧ i < (N : Int) ∧ 0 ≤ j ∧ j < (N : Int) then by
    rw [if_pos h]
  else by
    rw [if_neg h]
    exact if hneg : i < 0 ∨ j < 0 then f.2 i j hneg
    else hN i j (by omega)

private theorem laurent2_joint_bound :
    ∀ (n : Nat) (g : Fin n → Laurent2),
      ∃ B : Nat, ∀ (r : Fin n) (i j : Int), (B ≤ i.natAbs ∨ B ≤ j.natAbs) → (g r).1 i j = 0 := by
  intro n
  induction n with
  | zero => intro _; exact ⟨0, fun r => nomatch r⟩
  | succ m ih =>
    intro g
    rcases (g ⟨0, Nat.zero_lt_succ m⟩).2 with ⟨B0, hB0⟩
    rcases ih (fun r => g r.succ) with ⟨B1, hB1⟩
    refine ⟨max B0 B1, fun r i j hij => ?_⟩
    exact if h0 : r.val = 0 then by
      have hr : r = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext h0
      rw [hr]
      exact hB0 i j (by omega)
    else by
      have hr : r = (⟨r.val - 1, by omega⟩ : Fin m).succ := Fin.ext (by dsimp only [Fin.succ]; omega)
      rw [hr]
      exact hB1 ⟨r.val - 1, by omega⟩ i j (by omega)

private theorem poly2_smul_vanish_quadrant (p : Poly2) (f : Laurent2) (B : Nat)
    (hf : ∀ i j : Int, (i < -(B : Int) ∨ j < -(B : Int)) → f.1 i j = 0) :
    ∀ i j : Int, (i < -(B : Int) ∨ j < -(B : Int)) → (laurent2Mod.smul p f).1 i j = 0 :=
  Quot.inductionOn p fun L i j hij => by
    change poly2ActRaw L f.1 i j = 0
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, b, c⟩
      dsimp only [poly2ActRaw]
      rw [hf (i - (a : Int)) (j - (b : Int)) (by omega), Int.mul_zero, Int.zero_add, ih]

private theorem laurent2_finLinComb_vanish_quadrant (n : Nat) (c : Fin n → Poly2)
    (g : Fin n → Laurent2) (B : Nat)
    (hg : ∀ (r : Fin n) (i j : Int), (i < -(B : Int) ∨ j < -(B : Int)) → (g r).1 i j = 0) :
    ∀ i j : Int, (i < -(B : Int) ∨ j < -(B : Int)) →
      (finLinComb poly2Ring laurent2Mod n c g).1 i j = 0 := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ m ih =>
    intro i j hij
    dsimp only [finLinComb]
    change (laurent2Mod.smul (c ⟨0, Nat.zero_lt_succ m⟩) (g ⟨0, Nat.zero_lt_succ m⟩)).1 i j +
           (finLinComb poly2Ring laurent2Mod m (fun r => c r.succ) (fun r => g r.succ)).1 i j = 0
    rw [poly2_smul_vanish_quadrant _ _ B (hg ⟨0, Nat.zero_lt_succ m⟩) i j hij,
        ih (fun r => c r.succ) (fun r => g r.succ) (fun r => hg r.succ) i j hij]
    rfl

private theorem puncturedPlane_H1_not_isFG :
    ¬ ModData.IsFG poly2Ring (cechH1Mod puncturedPlaneGluing) := by
  rintro ⟨n, gc, hgen⟩
  rcases fin_lift (cechH1Proj puncturedPlaneGluing)
      (fun c => Quot.inductionOn c fun x => ⟨x, rfl⟩) n gc with ⟨g, hg⟩
  rcases laurent2_joint_bound n g with ⟨B, hB⟩
  let k0 : Int := -((B + 1 : Nat) : Int)
  let xyNeg : Laurent2 :=
    ⟨fun i j => if i = k0 ∧ j = k0 then 1 else 0,
     ⟨B + 2, fun i j hij => if_neg (by omega)⟩⟩
  rcases hgen (cechH1Proj puncturedPlaneGluing xyNeg) with ⟨c, hc⟩
  let comb := finLinComb poly2Ring laurent2Mod n c g
  have hproj_eq : cechH1Proj puncturedPlaneGluing comb = cechH1Proj puncturedPlaneGluing xyNeg := by
    have h1 := mod_hom_finLinComb (cechH1Proj_hom puncturedPlaneGluing) n c g
    dsimp only [cechH1Proj_hom] at h1
    have hfun : (fun r => cechH1Proj puncturedPlaneGluing (g r)) = gc := funext hg
    rw [hfun] at h1
    exact h1.trans hc.symm
  have hdiff0 : cechH1Proj puncturedPlaneGluing (laurent2Mod.add xyNeg (laurent2Mod.neg comb)) =
                (cechH1Mod puncturedPlaneGluing).zero := by
    change (cechH1Mod puncturedPlaneGluing).add (cechH1Proj puncturedPlaneGluing xyNeg)
             ((cechH1Mod puncturedPlaneGluing).neg (cechH1Proj puncturedPlaneGluing comb)) =
           (cechH1Mod puncturedPlaneGluing).zero
    rw [hproj_eq]
    exact (cechH1Mod puncturedPlaneGluing).add_neg (cechH1Proj puncturedPlaneGluing xyNeg)
  rcases (cechH1Proj_eq_zero_iff puncturedPlaneGluing _).mp hdiff0 with ⟨⟨mx, my⟩, hm⟩
  have hval := congrFun (congrFun (congrArg Subtype.val hm) k0) k0
  change mx.1.1 k0 k0 + - my.1.1 k0 k0 = xyNeg.1 k0 k0 + - comb.1 k0 k0 at hval
  have hmx : mx.1.1 k0 k0 = 0 := mx.2 k0 k0 (by omega)
  have hmy : my.1.1 k0 k0 = 0 := my.2 k0 k0 (by omega)
  have hcomb : comb.1 k0 k0 = 0 :=
    laurent2_finLinComb_vanish_quadrant n c g B (fun r i j hij => hB r i j (by omega)) k0 k0 (by omega)
  rw [hmx, hmy, hcomb] at hval
  dsimp only [xyNeg] at hval
  rw [if_pos ⟨rfl, rfl⟩] at hval
  omega

private theorem part4_doubled_plane :
    (∀ a b : poly2SubMod.Carrier, planeToPunctured.toFun a = planeToPunctured.toFun b → a = b) ∧
    (∀ g : (globalSectionsMod puncturedPlaneGluing).Carrier,
      ∃ a : poly2SubMod.Carrier, planeToPunctured.toFun a = g) ∧
    ModData.IsFG poly2Ring doubledPlaneGluing.M01 ∧
    ModData.IsFG poly2Ring (cechH1Mod doubledPlaneGluing) ∧
    (∀ c : (cechH1Mod doubledPlaneGluing).Carrier, c = (cechH1Mod doubledPlaneGluing).zero) ∧
    ¬ ModData.IsFG poly2Ring (cechH1Mod puncturedPlaneGluing) := by
  have hinj : ∀ a b : poly2SubMod.Carrier,
      planeToPunctured.toFun a = planeToPunctured.toFun b → a = b := by
    intro a b h
    exact Subtype.ext (congrArg (fun p => p.1.1.1) h)
  have hsurj : ∀ g : (globalSectionsMod puncturedPlaneGluing).Carrier,
      ∃ a : poly2SubMod.Carrier, planeToPunctured.toFun a = g := by
    rintro ⟨⟨fx, fy⟩, hxy⟩
    have hvan : ∀ i j : Int, (i < 0 ∨ j < 0) → fx.1.1 i j = 0 := fun i j hij => by
      rcases hij with hi | hj
      · have heq : fx.1.1 i j = fy.1.1 i j := congrFun (congrFun (congrArg Subtype.val hxy) i) j
        rw [heq]
        exact fy.2 i j hi
      · exact fx.2 i j hj
    refine ⟨⟨fx.1, hvan⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext rfl
    · exact Subtype.ext hxy
  have hM01_fg : ModData.IsFG poly2Ring doubledPlaneGluing.M01 :=
    (isFG_of_bij planeToPunctured hinj hsurj).mp poly2SubMod_isFG
  have hH1_zero : ∀ c : (cechH1Mod doubledPlaneGluing).Carrier,
      c = (cechH1Mod doubledPlaneGluing).zero := by
    intro c
    exact Quot.inductionOn c fun x => by
      rcases hsurj x with ⟨a, ha⟩
      refine (cechH1Proj_eq_zero_iff doubledPlaneGluing x).mpr ⟨(a, poly2SubMod.zero), ?_⟩
      dsimp only [cechDiff0, doubledPlaneGluing]
      rw [ha, mod_hom_zero planeToPunctured,
          mod_neg_zero (globalSectionsMod puncturedPlaneGluing)]
      exact mod_add_zero (globalSectionsMod puncturedPlaneGluing) x
  have hH1_fg : ModData.IsFG poly2Ring (cechH1Mod doubledPlaneGluing) :=
    ⟨0, fun i => Fin.elim0 i, fun c => ⟨fun i => Fin.elim0 i, hH1_zero c⟩⟩
  exact ⟨hinj, hsurj, hM01_fg, hH1_fg, hH1_zero, puncturedPlane_H1_not_isFG⟩

end OMA.P_mo_410652

theorem OMA.solution : type_of% @OMA.S_mo_410652.main :=
  ⟨OMA.P_mo_410652.part1a_exact_seq,
   OMA.P_mo_410652.part1b_fg_transfer,
   OMA.P_mo_410652.part2_qcqs_mayer_vietoris,
   OMA.P_mo_410652.part3_doubled_line,
   OMA.P_mo_410652.part4_doubled_plane⟩
