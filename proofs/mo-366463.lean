import OMAStatements.S_mo_366463

open OMA.S_mo_366463

/-! ### Part 1: Abelian Group Homological Algebra and Even-Cell `K`-Theory Induction -/

private theorem ab_neg_add (A : AbGroup) (a : A.Carrier) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem ab_add_left_cancel (A : AbGroup) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 : A.add (A.neg a) (A.add a b) = A.add (A.neg a) (A.add a c) := congrArg _ h
  rw [← A.add_assoc, ← A.add_assoc, ab_neg_add, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_add_right_cancel (A : AbGroup) {a b c : A.Carrier}
    (h : A.add b a = A.add c a) : b = c := by
  rw [A.add_comm b a, A.add_comm c a] at h
  exact ab_add_left_cancel A h

private theorem abHom_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_add_left_cancel B (a := f.toFun a)
  rw [← f.map_add, A.add_neg, f.map_zero, B.add_neg]

private def abHomComp {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun a := g.toFun (f.toFun a)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]

private theorem isGroupIso_comp {A B C : AbGroup} {f : AbHom A B} {g : AbHom B C}
    (hf : IsGroupIso f) (hg : IsGroupIso g) : IsGroupIso (abHomComp g f) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    exact hf.1 x y (hg.1 _ _ hxy)
  · intro c
    rcases hg.2 c with ⟨b, rfl⟩
    rcases hf.2 b with ⟨a, rfl⟩
    exact ⟨a, rfl⟩

private theorem trivial_of_iso {A B : AbGroup} {f : AbHom A B}
    (hA : IsTrivial A) (hf : IsGroupIso f) : IsTrivial B := by
  intro b
  rcases hf.2 b with ⟨a, rfl⟩
  rw [hA a, f.map_zero]

private theorem trivial_of_exact {A B C : AbGroup} {f : AbHom A B} {g : AbHom B C}
    (hEx : IsExactAt f g) (hA : IsTrivial A) (hC : IsTrivial C) : IsTrivial B := by
  intro b
  rcases hEx.2 b (hC (g.toFun b)) with ⟨a, rfl⟩
  rw [hA a, f.map_zero]

private theorem inj_of_exact_trivial_left {A B C : AbGroup} {f : AbHom A B} {g : AbHom B C}
    (hEx : IsExactAt f g) (hA : IsTrivial A) :
    ∀ x y : B.Carrier, g.toFun x = g.toFun y → x = y := by
  intro x y hxy
  have hzero : g.toFun (B.add x (B.neg y)) = C.zero := by
    rw [g.map_add, abHom_map_neg, hxy, C.add_neg]
  rcases hEx.2 _ hzero with ⟨a, ha⟩
  rw [hA a, f.map_zero] at ha
  apply ab_add_right_cancel B (a := B.neg y)
  rw [← ha, B.add_neg]

private theorem surj_of_exact_trivial_right {A B C : AbGroup} {f : AbHom A B} {g : AbHom B C}
    (hEx : IsExactAt f g) (hC : IsTrivial C) :
    ∀ b : B.Carrier, ∃ a : A.Carrier, f.toFun a = b := by
  intro b
  exact hEx.2 b (hC (g.toFun b))

private def nsmul (A : AbGroup) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, x => A.add (nsmul A n x) x

private theorem nsmul_add (A : AbGroup) (m n : Nat) (x : A.Carrier) :
    nsmul A (m + n) x = A.add (nsmul A m x) (nsmul A n x) := by
  induction n with
  | zero => rw [Nat.add_zero, nsmul, A.add_zero]
  | succ n ih =>
    rw [Nat.add_succ, nsmul, ih, nsmul, A.add_assoc]

private theorem abHom_map_nsmul {A B : AbGroup} (f : AbHom A B) (n : Nat) (x : A.Carrier) :
    f.toFun (nsmul A n x) = nsmul B n (f.toFun x) := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih => rw [nsmul, f.map_add, ih, nsmul]

private def zsmul (A : AbGroup) : Int → A.Carrier → A.Carrier
  | Int.ofNat n, x => nsmul A n x
  | Int.negSucc n, x => A.neg (nsmul A (n + 1) x)

private theorem ab_neg_add_distrib (A : AbGroup) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply ab_add_left_cancel A (a := A.add x y)
  rw [A.add_neg]
  calc A.zero = A.add (A.add x (A.neg x)) (A.add y (A.neg y)) := by
          rw [A.add_neg, A.add_neg, A.add_zero]
    _ = A.add x (A.add (A.neg x) (A.add y (A.neg y))) := by rw [A.add_assoc]
    _ = A.add x (A.add (A.add y (A.neg x)) (A.neg y)) := by
          rw [← A.add_assoc (A.neg x), A.add_comm (A.neg x) y]
    _ = A.add x (A.add y (A.add (A.neg x) (A.neg y))) := by rw [A.add_assoc]
    _ = A.add (A.add x y) (A.add (A.neg x) (A.neg y)) := by rw [A.add_assoc]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  apply ab_add_left_cancel A (a := A.zero)
  rw [A.add_neg, A.add_zero]

private theorem zsmul_sub_nat (A : AbGroup) (m n : Nat) (x : A.Carrier) :
    zsmul A ((m : Int) - (n : Int)) x = A.add (nsmul A m x) (A.neg (nsmul A n x)) := by
  induction n generalizing m with
  | zero =>
    rw [Int.natCast_zero, Int.sub_zero, nsmul, ab_neg_zero, A.add_zero]; rfl
  | succ n ih =>
    cases m with
    | zero =>
      rw [Int.natCast_zero, Int.zero_sub, nsmul, A.zero_add]; rfl
    | succ m =>
      have hsub : ((m + 1 : Nat) : Int) - ((n + 1 : Nat) : Int) = (m : Int) - (n : Int) := by omega
      rw [hsub, ih m, nsmul, nsmul, ab_neg_add_distrib]
      calc A.add (nsmul A m x) (A.neg (nsmul A n x))
          = A.add (A.add (nsmul A m x) (A.neg (nsmul A n x))) (A.add x (A.neg x)) := by
              rw [A.add_neg, A.add_zero]
        _ = A.add (nsmul A m x) (A.add (A.neg (nsmul A n x)) (A.add x (A.neg x))) := by
              rw [A.add_assoc]
        _ = A.add (nsmul A m x) (A.add (A.add x (A.neg (nsmul A n x))) (A.neg x)) := by
              rw [← A.add_assoc (A.neg (nsmul A n x)), A.add_comm (A.neg (nsmul A n x)) x]
        _ = A.add (nsmul A m x) (A.add x (A.add (A.neg (nsmul A n x)) (A.neg x))) := by
              rw [A.add_assoc]
        _ = A.add (A.add (nsmul A m x) x) (A.add (A.neg (nsmul A n x)) (A.neg x)) := by
              rw [A.add_assoc]

private theorem zsmul_add (A : AbGroup) (k l : Int) (x : A.Carrier) :
    zsmul A (k + l) x = A.add (zsmul A k x) (zsmul A l x) := by
  cases k with
  | ofNat m =>
    cases l with
    | ofNat n =>
      exact nsmul_add A m n x
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by rw [Int.ofNat_eq_natCast]; omega
      rw [h, zsmul_sub_nat]; rfl
  | negSucc m =>
    cases l with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by rw [Int.ofNat_eq_natCast]; omega
      rw [h, zsmul_sub_nat, A.add_comm]; rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h]
      change A.neg (nsmul A (m + n + 1 + 1) x) = A.add (A.neg (nsmul A (m + 1) x)) (A.neg (nsmul A (n + 1) x))
      have hadd : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hadd, nsmul_add, ab_neg_add_distrib]

private theorem abHom_map_zsmul {A B : AbGroup} (f : AbHom A B) (k : Int) (x : A.Carrier) :
    f.toFun (zsmul A k x) = zsmul B k (f.toFun x) := by
  cases k with
  | ofNat n => exact abHom_map_nsmul f n x
  | negSucc n =>
    change f.toFun (A.neg (nsmul A (n + 1) x)) = B.neg (nsmul B (n + 1) (f.toFun x))
    rw [abHom_map_neg, abHom_map_nsmul]

private theorem zsmul_freeAbGroup (r : Nat) (k : Int) (v : (freeAbGroup r).Carrier) (i : Fin r) :
    zsmul (freeAbGroup r) k v i = k * v i := by
  have hnat : ∀ n : Nat, nsmul (freeAbGroup r) n v i = (n : Int) * v i := by
    intro n
    induction n with
    | zero => simp [nsmul, freeAbGroup]
    | succ n ih =>
      change nsmul (freeAbGroup r) n v i + v i = ((n + 1 : Nat) : Int) * v i
      rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    change -(nsmul (freeAbGroup r) (n + 1) v i) = Int.negSucc n * v i
    rw [hnat (n + 1)]
    have hneg : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    rw [hneg, Int.neg_mul]

private def finSum (A : AbGroup) : ∀ {r : Nat}, (Fin r → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | _ + 1, f => A.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum A (fun j => f j.succ))

private theorem finSum_zero (A : AbGroup) {r : Nat} :
    finSum A (fun _ : Fin r => A.zero) = A.zero := by
  induction r with
  | zero => rfl
  | succ r ih => rw [finSum, ih, A.add_zero]

private theorem ab_add_interchange (A : AbGroup) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  calc A.add (A.add a b) (A.add c d)
      = A.add a (A.add b (A.add c d)) := by rw [A.add_assoc]
    _ = A.add a (A.add (A.add c b) d) := by rw [← A.add_assoc b c d, A.add_comm b c]
    _ = A.add a (A.add c (A.add b d)) := by rw [A.add_assoc]
    _ = A.add (A.add a c) (A.add b d) := by rw [A.add_assoc]

private theorem finSum_add (A : AbGroup) {r : Nat} (f g : Fin r → A.Carrier) :
    finSum A (fun i => A.add (f i) (g i)) = A.add (finSum A f) (finSum A g) := by
  induction r with
  | zero => exact (A.add_zero A.zero).symm
  | succ r ih =>
    rw [finSum, finSum, finSum, ih]
    exact ab_add_interchange A _ _ _ _

private theorem abHom_map_finSum {A B : AbGroup} (φ : AbHom A B) {r : Nat}
    (f : Fin r → A.Carrier) :
    φ.toFun (finSum A f) = finSum B (fun i => φ.toFun (f i)) := by
  induction r with
  | zero => exact φ.map_zero
  | succ r ih => rw [finSum, finSum, φ.map_add, ih]

private def stdBasis {r : Nat} (i : Fin r) : (freeAbGroup r).Carrier :=
  fun j => if i = j then 1 else 0

private def evalCoord {r : Nat} (m : Fin r) : AbHom (freeAbGroup r) (freeAbGroup 1) where
  toFun v _ := v m
  map_zero := rfl
  map_add _ _ := rfl

private theorem finSum_stdBasis {r : Nat} (v : Fin r → Int) :
    finSum (freeAbGroup r) (fun i => zsmul (freeAbGroup r) (v i) (stdBasis i)) = v := by
  induction r with
  | zero => funext i; exact Fin.elim0 i
  | succ r ih =>
    funext k
    have hev : (finSum (freeAbGroup (r + 1)) (fun i => zsmul (freeAbGroup (r + 1)) (v i) (stdBasis i))) k =
        (zsmul (freeAbGroup (r + 1)) (v ⟨0, Nat.zero_lt_succ r⟩) (stdBasis ⟨0, Nat.zero_lt_succ r⟩) : Fin (r + 1) → Int) k +
        (finSum (freeAbGroup (r + 1)) (fun j : Fin r =>
          zsmul (freeAbGroup (r + 1)) (v j.succ) (stdBasis j.succ)) : Fin (r + 1) → Int) k := rfl
    rw [hev, zsmul_freeAbGroup]
    cases k using Fin.cases with
    | zero =>
      have h0 : stdBasis (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) 0 = 1 := if_pos rfl
      have htail0 : (finSum (freeAbGroup (r + 1)) (fun j : Fin r =>
          zsmul (freeAbGroup (r + 1)) (v j.succ) (stdBasis j.succ)) : Fin (r + 1) → Int) 0 = 0 := by
        have hm := congrFun (abHom_map_finSum (evalCoord (0 : Fin (r + 1)))
          (fun j : Fin r => zsmul (freeAbGroup (r + 1)) (v j.succ) (stdBasis j.succ))) ⟨0, Nat.zero_lt_one⟩
        have hzero_fn : (fun j : Fin r => (evalCoord (0 : Fin (r + 1))).toFun
            (zsmul (freeAbGroup (r + 1)) (v j.succ) (stdBasis j.succ))) =
            (fun _ : Fin r => (freeAbGroup 1).zero) := by
          funext j _
          change zsmul (freeAbGroup (r + 1)) (v j.succ) (stdBasis j.succ) 0 = 0
          rw [zsmul_freeAbGroup]
          have hne : j.succ ≠ (0 : Fin (r + 1)) := by
            intro heq; exact Nat.succ_ne_zero j.val (congrArg Fin.val heq)
          have hs0 : stdBasis j.succ 0 = 0 := if_neg hne
          rw [hs0, Int.mul_zero]
        change (evalCoord (0 : Fin (r + 1))).toFun _ ⟨0, Nat.zero_lt_one⟩ = 0
        rw [hm, hzero_fn, finSum_zero]; rfl
      rw [h0, Int.mul_one, htail0, Int.add_zero]
      rfl
    | succ k' =>
      have h0 : stdBasis (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) k'.succ = 0 := by
        have hne : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) ≠ k'.succ := by
          intro heq; exact Nat.succ_ne_zero k'.val (congrArg Fin.val heq).symm
        exact if_neg hne
      have htailk : (finSum (freeAbGroup (r + 1)) (fun j : Fin r =>
          zsmul (freeAbGroup (r + 1)) (v j.succ) (stdBasis j.succ)) : Fin (r + 1) → Int) k'.succ =
          (finSum (freeAbGroup r) (fun j : Fin r =>
            zsmul (freeAbGroup r) (v j.succ) (stdBasis j)) : Fin r → Int) k' := by
        have hm1 := congrFun (abHom_map_finSum (evalCoord k'.succ)
          (fun j : Fin r => zsmul (freeAbGroup (r + 1)) (v j.succ) (stdBasis j.succ))) ⟨0, Nat.zero_lt_one⟩
        have hm2 := congrFun (abHom_map_finSum (evalCoord k')
          (fun j : Fin r => zsmul (freeAbGroup r) (v j.succ) (stdBasis j))) ⟨0, Nat.zero_lt_one⟩
        change (evalCoord k'.succ).toFun _ ⟨0, Nat.zero_lt_one⟩ = (evalCoord k').toFun _ ⟨0, Nat.zero_lt_one⟩
        rw [hm1, hm2]
        refine congrFun (congrArg (finSum (freeAbGroup 1)) ?_) ⟨0, Nat.zero_lt_one⟩
        funext j _
        change zsmul (freeAbGroup (r + 1)) (v j.succ) (stdBasis j.succ) k'.succ =
          zsmul (freeAbGroup r) (v j.succ) (stdBasis j) k'
        rw [zsmul_freeAbGroup, zsmul_freeAbGroup]
        have hiff : (j.succ = k'.succ) ↔ (j = k') := by
          constructor
          · intro h; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
          · intro h; cases h; rfl
        exact if hjk : j = k' then by
          simp [stdBasis, hjk]
        else by
          have hjk' : j.succ ≠ k'.succ := fun h => hjk (hiff.mp h)
          simp [stdBasis, hjk, hjk']
      rw [h0, Int.mul_zero, Int.zero_add, htailk]
      exact congrFun (ih (fun j => v j.succ)) k'

/-- Constructive finite choice over `Fin r` (no `Classical.choice`). -/
private theorem fin_choice {α : Type} {r : Nat} {P : Fin r → α → Prop}
    (h : ∀ i : Fin r, ∃ a : α, P i a) :
    ∃ f : Fin r → α, ∀ i : Fin r, P i (f i) := by
  induction r with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ r ih =>
    rcases h ⟨0, Nat.zero_lt_succ r⟩ with ⟨a0, ha0⟩
    rcases ih (fun j => h j.succ) with ⟨f, hf⟩
    refine ⟨Fin.cases a0 f, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact ha0
    | succ j => exact hf j

private theorem even_cell_ktheory (K : ComplexKTheory) (dims : List Nat) (X : K.Space)
    (heven : ∀ d ∈ dims, ∃ k : Nat, d = 2 * k)
    (hfilt : HasCellFiltration K dims X) :
    IsTrivial (K.K1 X) ∧
    ∃ φ : AbHom (freeAbGroup (dims.length + 1)) (K.K0 X), IsGroupIso φ := by
  induction hfilt with
  | base =>
    exact ⟨K.K1_pt, K.K0_pt⟩
  | @attach dims' X' Y' d hfilt' hAtt ih =>
    have heven' : ∀ d' ∈ dims', ∃ k : Nat, d' = 2 * k :=
      fun d' hd' => heven d' (List.mem_cons_of_mem d hd')
    rcases ih heven' with ⟨hK1X', ⟨φX', hφX'⟩⟩
    rcases heven d (List.mem_cons_self) with ⟨k, rfl⟩
    rcases K.attach_hexagon hAtt with ⟨hex⟩
    rcases K.bott0 k with ⟨φB0, hφB0⟩
    rcases K.bott1 k with ⟨φB1, hφB1⟩
    rcases K.K0_pt with ⟨φPt0, hφPt0⟩
    have hK1S : IsTrivial (K.K1_sphere (2 * k)) := trivial_of_iso K.K1_pt hφB1
    have hK1Y' : IsTrivial (K.K1 Y') := trivial_of_exact hex.exact_K1Y hK1S hK1X'
    have hq0_inj : ∀ x y, hex.q0.toFun x = hex.q0.toFun y → x = y :=
      inj_of_exact_trivial_left hex.exact_K0S hK1X'
    have hj0_surj : ∀ x, ∃ y, hex.j0.toFun y = x :=
      surj_of_exact_trivial_right hex.exact_K0X hK1S
    -- Compose `freeAbGroup 1 --φPt0--> K0 pt --φB0--> K0_sphere (2*k) --q0--> K0 Y'`
    let φS0 : AbHom (freeAbGroup 1) (K.K0_sphere (2 * k)) := abHomComp φB0 φPt0
    have hφS0 : IsGroupIso φS0 := isGroupIso_comp hφPt0 hφB0
    let iHom : AbHom (freeAbGroup 1) (K.K0 Y') := abHomComp hex.q0 φS0
    have hi_inj : ∀ x y, iHom.toFun x = iHom.toFun y → x = y :=
      fun x y h => hφS0.1 x y (hq0_inj _ _ h)
    -- Construct the splitting directly on basis preimages without `Classical.choice`.
    let r := dims'.length + 1
    rcases fin_choice (fun j : Fin r => hj0_surj (φX'.toFun (stdBasis j))) with ⟨s, hs⟩
    let ψ : AbHom (freeAbGroup (r + 1)) (K.K0 Y') :=
      { toFun := fun v =>
          (K.K0 Y').add (iHom.toFun (fun _ => v ⟨0, Nat.zero_lt_succ r⟩))
            (finSum (K.K0 Y') (fun j : Fin r => zsmul (K.K0 Y') (v j.succ) (s j)))
        map_zero := by
          have hz1 : (fun _ : Fin 1 => (0 : Int)) = (freeAbGroup 1).zero := rfl
          have hz2 : (fun j : Fin r => zsmul (K.K0 Y') (0 : Int) (s j)) = (fun _ => (K.K0 Y').zero) := rfl
          change (K.K0 Y').add (iHom.toFun (fun _ => 0))
              (finSum (K.K0 Y') (fun j : Fin r => zsmul (K.K0 Y') 0 (s j))) = (K.K0 Y').zero
          rw [hz1, iHom.map_zero, hz2, finSum_zero, (K.K0 Y').add_zero]
        map_add := fun v w => by
          have h1 : iHom.toFun (fun _ => v ⟨0, Nat.zero_lt_succ r⟩ + w ⟨0, Nat.zero_lt_succ r⟩) =
              (K.K0 Y').add (iHom.toFun (fun _ => v ⟨0, Nat.zero_lt_succ r⟩))
                (iHom.toFun (fun _ => w ⟨0, Nat.zero_lt_succ r⟩)) :=
            iHom.map_add (fun _ => v ⟨0, Nat.zero_lt_succ r⟩) (fun _ => w ⟨0, Nat.zero_lt_succ r⟩)
          have h2 : finSum (K.K0 Y') (fun j : Fin r => zsmul (K.K0 Y') (v j.succ + w j.succ) (s j)) =
              (K.K0 Y').add (finSum (K.K0 Y') (fun j : Fin r => zsmul (K.K0 Y') (v j.succ) (s j)))
                (finSum (K.K0 Y') (fun j : Fin r => zsmul (K.K0 Y') (w j.succ) (s j))) := by
            have hz : (fun j : Fin r => zsmul (K.K0 Y') (v j.succ + w j.succ) (s j)) =
                (fun j : Fin r => (K.K0 Y').add (zsmul (K.K0 Y') (v j.succ) (s j))
                  (zsmul (K.K0 Y') (w j.succ) (s j))) := by
              funext j; exact zsmul_add (K.K0 Y') _ _ _
            rw [hz, finSum_add]
          change (K.K0 Y').add (iHom.toFun (fun _ => v ⟨0, Nat.zero_lt_succ r⟩ + w ⟨0, Nat.zero_lt_succ r⟩))
              (finSum (K.K0 Y') (fun j : Fin r => zsmul (K.K0 Y') (v j.succ + w j.succ) (s j))) = _
          rw [h1, h2]
          exact ab_add_interchange (K.K0 Y') _ _ _ _ }
    have hj_sec : ∀ u : Fin r → Int,
        hex.j0.toFun (finSum (K.K0 Y') (fun j : Fin r => zsmul (K.K0 Y') (u j) (s j))) =
        φX'.toFun u := by
      intro u
      rw [abHom_map_finSum]
      have hfun : (fun j : Fin r => hex.j0.toFun (zsmul (K.K0 Y') (u j) (s j))) =
          (fun j : Fin r => φX'.toFun (zsmul (freeAbGroup r) (u j) (stdBasis j))) := by
        funext j
        rw [abHom_map_zsmul, hs j, abHom_map_zsmul]
      rw [hfun, ← abHom_map_finSum, finSum_stdBasis]
    refine ⟨hK1Y', ψ, ?_, ?_⟩
    · intro v w hvw
      have hj_eq : hex.j0.toFun (ψ.toFun v) = hex.j0.toFun (ψ.toFun w) :=
        congrArg hex.j0.toFun hvw
      have hj_eval : ∀ u : Fin (r + 1) → Int,
          hex.j0.toFun (ψ.toFun u) = φX'.toFun (fun j : Fin r => u j.succ) := by
        intro u
        change hex.j0.toFun ((K.K0 Y').add (hex.q0.toFun (φS0.toFun _)) (finSum (K.K0 Y') _)) = _
        rw [hex.j0.map_add, hex.exact_K0Y.1, (K.K0 X').zero_add, hj_sec]
      rw [hj_eval v, hj_eval w] at hj_eq
      have htail_fn : (fun j : Fin r => v j.succ) = (fun j : Fin r => w j.succ) :=
        hφX'.1 _ _ hj_eq
      have htail : ∀ j : Fin r, v j.succ = w j.succ := fun j => congrFun htail_fn j
      have hsum : finSum (K.K0 Y') (fun j : Fin r => zsmul (K.K0 Y') (v j.succ) (s j)) =
          finSum (K.K0 Y') (fun j : Fin r => zsmul (K.K0 Y') (w j.succ) (s j)) := by
        congr 1; funext j; rw [htail j]
      have hi_eq : iHom.toFun (fun _ => v ⟨0, Nat.zero_lt_succ r⟩) =
          iHom.toFun (fun _ => w ⟨0, Nat.zero_lt_succ r⟩) := by
        apply ab_add_right_cancel (K.K0 Y')
          (a := finSum (K.K0 Y') (fun j : Fin r => zsmul (K.K0 Y') (v j.succ) (s j)))
        change ψ.toFun v = (K.K0 Y').add (iHom.toFun (fun _ => w ⟨0, Nat.zero_lt_succ r⟩)) _
        rw [hsum]; exact hvw
      have h0 : v ⟨0, Nat.zero_lt_succ r⟩ = w ⟨0, Nat.zero_lt_succ r⟩ :=
        congrFun (hi_inj _ _ hi_eq) ⟨0, Nat.zero_lt_one⟩
      funext idx
      cases idx using Fin.cases with
      | zero => exact h0
      | succ j => exact htail j
    · intro y
      rcases hφX'.2 (hex.j0.toFun y) with ⟨u, hu⟩
      let sy := finSum (K.K0 Y') (fun j : Fin r => zsmul (K.K0 Y') (u j) (s j))
      have hker : hex.j0.toFun ((K.K0 Y').add y ((K.K0 Y').neg sy)) = (K.K0 X').zero := by
        rw [hex.j0.map_add, abHom_map_neg, hj_sec u, hu, (K.K0 X').add_neg]
      rcases hex.exact_K0Y.2 _ hker with ⟨z, hz⟩
      rcases hφS0.2 z with ⟨c, hc⟩
      refine ⟨Fin.cases (c ⟨0, Nat.zero_lt_one⟩) u, ?_⟩
      have hc_eq : (fun _ : Fin 1 => Fin.cases (c ⟨0, Nat.zero_lt_one⟩) u ⟨0, Nat.zero_lt_succ r⟩) = c := by
        funext idx
        have hidx : idx = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp idx.isLt)
        rw [hidx]; rfl
      change (K.K0 Y').add (hex.q0.toFun (φS0.toFun
          (fun _ => Fin.cases (c ⟨0, Nat.zero_lt_one⟩) u ⟨0, Nat.zero_lt_succ r⟩)))
          (finSum (K.K0 Y') (fun j : Fin r =>
            zsmul (K.K0 Y') (Fin.cases (c ⟨0, Nat.zero_lt_one⟩) u j.succ) (s j))) = y
      rw [hc_eq, hc, hz]
      change (K.K0 Y').add ((K.K0 Y').add y ((K.K0 Y').neg sy)) sy = y
      rw [(K.K0 Y').add_assoc, ab_neg_add, (K.K0 Y').add_zero]

/-! ### Part 2: Exact Enumeration of `S_n` and Bruhat Cell Decomposition of `U(n)/Tⁿ` -/

private theorem perm_ext {n : Nat} {w₁ w₂ : Perm n} (h : w₁.toFun = w₂.toFun) : w₁ = w₂ := by
  cases w₁ with
  | mk f1 g1 l1 r1 =>
    cases w₂ with
    | mk f2 g2 l2 r2 =>
      dsimp at h
      subst h
      have hg : g1 = g2 := by
        funext y
        calc g1 y = g1 (f1 (g2 y)) := by rw [r2 y]
          _ = g2 y := l1 (g2 y)
      subst hg
      rfl

private def permComp {n : Nat} (u v : Perm n) : Perm n where
  toFun i := u.toFun (v.toFun i)
  invFun i := v.invFun (u.invFun i)
  left_inv i := by rw [u.left_inv, v.left_inv]
  right_inv i := by rw [v.right_inv, u.right_inv]

private def swapLastFun {n : Nat} (j : Fin (n + 1)) (i : Fin (n + 1)) : Fin (n + 1) :=
  if i = j then Fin.last n else if i = Fin.last n then j else i

private theorem swapLastFun_invol {n : Nat} (j i : Fin (n + 1)) :
    swapLastFun j (swapLastFun j i) = i := by
  unfold swapLastFun
  exact if hij : i = j then by
    subst hij
    exact if hjl : i = Fin.last n then by simp [hjl]
    else by simp [Ne.symm hjl]
  else if hil : i = Fin.last n then by
    subst hil; simp [hij]
  else by simp [hij, hil]

private def swapLast {n : Nat} (j : Fin (n + 1)) : Perm (n + 1) where
  toFun := swapLastFun j
  invFun := swapLastFun j
  left_inv := swapLastFun_invol j
  right_inv := swapLastFun_invol j

private theorem swapLast_last (n : Nat) : swapLast (Fin.last n) = permId (n + 1) := by
  apply perm_ext
  funext i
  change swapLastFun (Fin.last n) i = i
  unfold swapLastFun
  exact if h : i = Fin.last n then by simp [h] else by simp [h]

private def liftPermFun {n : Nat} (f : Fin n → Fin n) (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : i.val < n then Fin.castSucc (f ⟨i.val, h⟩) else Fin.last n

private theorem liftPermFun_castSucc {n : Nat} (f : Fin n → Fin n) (i : Fin n) :
    liftPermFun f i.castSucc = (f i).castSucc := by
  simp [liftPermFun, i.isLt]

private theorem liftPermFun_last {n : Nat} (f : Fin n → Fin n) :
    liftPermFun f (Fin.last n) = Fin.last n := by
  simp [liftPermFun]

private def liftPerm {n : Nat} (w : Perm n) : Perm (n + 1) where
  toFun := liftPermFun w.toFun
  invFun := liftPermFun w.invFun
  left_inv i :=
    if h : i.val < n then by
      have hi : i = Fin.castSucc ⟨i.val, h⟩ := Fin.ext rfl
      rw [hi, liftPermFun_castSucc, liftPermFun_castSucc, w.left_inv]
    else by
      have hi : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      rw [hi, liftPermFun_last, liftPermFun_last]
  right_inv i :=
    if h : i.val < n then by
      have hi : i = Fin.castSucc ⟨i.val, h⟩ := Fin.ext rfl
      rw [hi, liftPermFun_castSucc, liftPermFun_castSucc, w.right_inv]
    else by
      have hi : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      rw [hi, liftPermFun_last, liftPermFun_last]

private theorem liftPerm_id (n : Nat) : liftPerm (permId n) = permId (n + 1) := by
  apply perm_ext
  funext i
  exact if h : i.val < n then by
    have hi : i = Fin.castSucc ⟨i.val, h⟩ := Fin.ext rfl
    rw [hi]
    change liftPermFun (permId n).toFun (Fin.castSucc ⟨i.val, h⟩) = Fin.castSucc ⟨i.val, h⟩
    rw [liftPermFun_castSucc]; rfl
  else by
    have hi : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
    rw [hi]
    change liftPermFun (permId n).toFun (Fin.last n) = Fin.last n
    rw [liftPermFun_last]

private def restrictLast {n : Nat} (u : Perm (n + 1))
    (hlast : u.toFun (Fin.last n) = Fin.last n) : Perm n where
  toFun i :=
    ⟨(u.toFun i.castSucc).val, by
      have hne : u.toFun i.castSucc ≠ Fin.last n := by
        intro heq
        have h1 : i.castSucc = Fin.last n := by
          calc i.castSucc = u.invFun (u.toFun i.castSucc) := (u.left_inv _).symm
            _ = u.invFun (Fin.last n) := by rw [heq]
            _ = u.invFun (u.toFun (Fin.last n)) := by rw [hlast]
            _ = Fin.last n := u.left_inv _
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val h1)
      have hlt := (u.toFun i.castSucc).isLt
      have hne_val : (u.toFun i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
      omega⟩
  invFun i :=
    ⟨(u.invFun i.castSucc).val, by
      have hinv_last : u.invFun (Fin.last n) = Fin.last n := by
        calc u.invFun (Fin.last n) = u.invFun (u.toFun (Fin.last n)) := by rw [hlast]
          _ = Fin.last n := u.left_inv _
      have hne : u.invFun i.castSucc ≠ Fin.last n := by
        intro heq
        have h1 : i.castSucc = Fin.last n := by
          calc i.castSucc = u.toFun (u.invFun i.castSucc) := (u.right_inv _).symm
            _ = u.toFun (Fin.last n) := by rw [heq]
            _ = Fin.last n := hlast
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val h1)
      have hlt := (u.invFun i.castSucc).isLt
      have hne_val : (u.invFun i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
      omega⟩
  left_inv i := by
    apply Fin.ext
    change (u.invFun (u.toFun i.castSucc)).val = i.val
    rw [u.left_inv]; rfl
  right_inv i := by
    apply Fin.ext
    change (u.toFun (u.invFun i.castSucc)).val = i.val
    rw [u.right_inv]; rfl

private theorem lift_restrictLast {n : Nat} (u : Perm (n + 1))
    (hlast : u.toFun (Fin.last n) = Fin.last n) :
    liftPerm (restrictLast u hlast) = u := by
  apply perm_ext
  funext i
  exact if h : i.val < n then by
    have hi : i = Fin.castSucc ⟨i.val, h⟩ := Fin.ext rfl
    rw [hi, liftPerm]
    change liftPermFun (restrictLast u hlast).toFun (Fin.castSucc ⟨i.val, h⟩) = u.toFun _
    rw [liftPermFun_castSucc]
    exact Fin.ext rfl
  else by
    have hi : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
    rw [hi, liftPerm]
    change liftPermFun (restrictLast u hlast).toFun (Fin.last n) = u.toFun (Fin.last n)
    rw [liftPermFun_last, hlast]

private def lastFirstList (n : Nat) : List (Fin (n + 1)) :=
  Fin.last n :: (List.finRange n).map Fin.castSucc

private theorem lastFirstList_length (n : Nat) : (lastFirstList n).length = n + 1 := by
  simp [lastFirstList, List.length_finRange]

private theorem lastFirstList_mem (n : Nat) (j : Fin (n + 1)) : j ∈ lastFirstList n := by
  exact if h : j.val < n then by
    apply List.mem_cons_of_mem
    refine List.mem_map.mpr ⟨⟨j.val, h⟩, List.mem_finRange _, Fin.ext rfl⟩
  else by
    have hj : j = Fin.last n := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
    rw [hj]; exact List.mem_cons_self

private theorem list_nodup_map {α β : Type} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hbt, hfb⟩
    exact h.1 (hinj b a hfb ▸ hbt)

private theorem lastFirstList_nodup (n : Nat) : (lastFirstList n).Nodup := by
  rw [lastFirstList, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
    exact Nat.ne_of_lt i.isLt (congrArg Fin.val hi)
  · exact list_nodup_map (f := Fin.castSucc) (fun x y h => by have hv : x.castSucc.val = y.castSucc.val := congrArg Fin.val h; exact Fin.ext hv) (List.nodup_finRange n)

private def allPerms : (n : Nat) → List (Perm n)
  | 0 => [permId 0]
  | n + 1 => (lastFirstList n).flatMap fun j =>
      (allPerms n).map fun w => permComp (swapLast j) (liftPerm w)

private theorem allPerms_head (n : Nat) : (allPerms n).head? = some (permId n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hlist : allPerms n with
    | nil => rw [hlist] at ih; cases ih
    | cons w0 ws =>
      rw [hlist] at ih
      have hw0 : w0 = permId n := Option.some.inj ih
      subst hw0
      change ((((allPerms n).map fun w => permComp (swapLast (Fin.last n)) (liftPerm w)) ++ _) :
        List (Perm (n + 1))).head? = some (permId (n + 1))
      rw [hlist]
      change some (permComp (swapLast (Fin.last n)) (liftPerm (permId n))) = some (permId (n + 1))
      congr 1
      rw [swapLast_last, liftPerm_id]
      apply perm_ext; rfl

private theorem allPerms_length (n : Nat) : (allPerms n).length = fact n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allPerms, List.length_flatMap]
    have hmap : ((lastFirstList n).map fun j =>
        ((allPerms n).map fun w => permComp (swapLast j) (liftPerm w)).length) =
        List.replicate (n + 1) (fact n) := by
      have hlen : ∀ j ∈ lastFirstList n,
          ((allPerms n).map fun w => permComp (swapLast j) (liftPerm w)).length = fact n := by
        intro _ _; rw [List.length_map, ih]
      apply List.ext_getElem
      · rw [List.length_map, List.length_replicate, lastFirstList_length]
      · intro i h1 h2
        rw [List.getElem_map, List.getElem_replicate]
        exact hlen _ (List.getElem_mem _)
    have hsum : ∀ (m k : Nat), (List.replicate m k).sum = m * k := by
      intro m k
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.replicate_succ, List.sum_cons, ihm, Nat.succ_mul, Nat.add_comm]
    rw [hmap, hsum]; rfl

private theorem swapLast_lift_inj {n : Nat} {j₁ j₂ : Fin (n + 1)} {w₁ w₂ : Perm n}
    (h : permComp (swapLast j₁) (liftPerm w₁) = permComp (swapLast j₂) (liftPerm w₂)) :
    j₁ = j₂ ∧ w₁ = w₂ := by
  have hj : j₁ = j₂ := by
    have hlast := congrArg (fun p : Perm (n + 1) => p.toFun (Fin.last n)) h
    change swapLastFun j₁ (liftPermFun w₁.toFun (Fin.last n)) =
      swapLastFun j₂ (liftPermFun w₂.toFun (Fin.last n)) at hlast
    rw [liftPermFun_last, liftPermFun_last] at hlast
    have hsf : ∀ j : Fin (n + 1), swapLastFun j (Fin.last n) = j := by
      intro j; unfold swapLastFun
      exact if hjl : Fin.last n = j then by simp [hjl] else by simp [hjl]
    rw [hsf j₁, hsf j₂] at hlast
    exact hlast
  subst hj
  refine ⟨rfl, ?_⟩
  apply perm_ext
  funext i
  have hi := congrArg (fun p : Perm (n + 1) => swapLastFun j₁ (p.toFun i.castSucc)) h
  change swapLastFun j₁ (swapLastFun j₁ (liftPermFun w₁.toFun i.castSucc)) =
    swapLastFun j₁ (swapLastFun j₁ (liftPermFun w₂.toFun i.castSucc)) at hi
  rw [swapLastFun_invol, swapLastFun_invol, liftPermFun_castSucc, liftPermFun_castSucc] at hi
  exact Fin.ext (congrArg (Fin.val : Fin (n + 1) → Nat) hi)

private theorem list_nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a List.mem_cons_self,
      ih hnd.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun b hb c hc hne x hxb hxc =>
          hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hne x hxb hxc),
      ?_⟩
    intro x hxa y hyt hxy
    subst hxy
    rcases List.mem_flatMap.mp hyt with ⟨b, hbt, hxb⟩
    have hne : a ≠ b := fun h => hnd.1 (h ▸ hbt)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hbt) hne x hxa hxb

private theorem allPerms_nodup (n : Nat) : (allPerms n).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | succ n ih =>
    rw [allPerms]
    apply list_nodup_flatMap (lastFirstList_nodup n)
    · intro j _
      exact list_nodup_map (fun _ _ h => (swapLast_lift_inj h).2) ih
    · intro j₁ _ j₂ _ hne x hx₁ hx₂
      rcases List.mem_map.mp hx₁ with ⟨w₁, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨w₂, _, hEq⟩
      exact hne (swapLast_lift_inj hEq.symm).1

private theorem allPerms_complete (n : Nat) (u : Perm n) : u ∈ allPerms n := by
  induction n with
  | zero =>
    have hu : u = permId 0 := by apply perm_ext; funext i; exact Fin.elim0 i
    rw [hu]; exact List.mem_cons_self
  | succ n ih =>
    let j := u.toFun (Fin.last n)
    let v := permComp (swapLast j) u
    have hv_last : v.toFun (Fin.last n) = Fin.last n := by
      change swapLastFun j (u.toFun (Fin.last n)) = Fin.last n
      simp [swapLastFun, j]
    let w := restrictLast v hv_last
    have hu_eq : u = permComp (swapLast j) (liftPerm w) := by
      rw [lift_restrictLast v hv_last]
      apply perm_ext
      funext i
      change u.toFun i = swapLastFun j (swapLastFun j (u.toFun i))
      exact (swapLastFun_invol j _).symm
    rw [hu_eq, allPerms, List.mem_flatMap]
    exact ⟨j, lastFirstList_mem n j, List.mem_map.mpr ⟨w, ih w, rfl⟩⟩

private def perm_decEq {n : Nat} (w₁ w₂ : Perm n) : Decidable (w₁ = w₂) :=
  if h : (List.finRange n).all (fun i => decide (w₁.toFun i = w₂.toFun i)) then
    isTrue (by
      apply perm_ext; funext i
      have hall := List.all_eq_true.mp h i (List.mem_finRange i)
      exact of_decide_eq_true hall)
  else
    isFalse (fun heq => by
      subst heq
      apply h
      exact List.all_eq_true.mpr fun i _ => decide_eq_true rfl)

private def listErase {α : Type} (dec : ∀ x y : α, Decidable (x = y)) (a : α) : List α → List α
  | [] => []
  | b :: bs => match dec a b with | isTrue _ => bs | isFalse _ => b :: listErase dec a bs

private theorem listErase_spec {α : Type} (dec : ∀ x y : α, Decidable (x = y))
    {a : α} {l : List α} (ha : a ∈ l) :
    (listErase dec a l).length + 1 = l.length ∧
    ∀ x, x ∈ l → x ≠ a → x ∈ listErase dec a l := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
    unfold listErase
    cases h : dec a b with
    | isTrue hab =>
      subst hab
      refine ⟨rfl, fun x hx hne => ?_⟩
      cases hx with
      | head => exact absurd rfl hne
      | tail _ hmem => exact hmem
    | isFalse hne_ab =>
      have habs : a ∈ bs := by
        cases ha with
        | head => exact absurd rfl hne_ab
        | tail _ hmem => exact hmem
      rcases ih habs with ⟨hlen, hmem⟩
      refine ⟨by simp only [List.length_cons]; omega, fun x hx hne => ?_⟩
      cases hx with
      | head => exact List.mem_cons_self
      | tail _ hxb => exact List.mem_cons_of_mem b (hmem x hxb hne)

private theorem nodup_length_le_of_subset {α : Type} (dec : ∀ x y : α, Decidable (x = y))
    {l₁ l₂ : List α} (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    rcases listErase_spec dec ha with ⟨herase, hmem⟩
    have hsub' : ∀ x ∈ t, x ∈ listErase dec a l₂ := fun x hx =>
      hmem x (hsub x (List.mem_cons_of_mem a hx)) (fun h => hnd.1 (h ▸ hx))
    have hle := ih hnd.2 hsub'
    simp only [List.length_cons]
    omega

private theorem bruhat_cell_list_length (n : Nat) (ws : List (Perm n))
    (h : IsBruhatCellList n ws) : ws.length = fact n := by
  have h1 : ws.length ≤ (allPerms n).length :=
    nodup_length_le_of_subset perm_decEq h.2.1 (fun w _ => allPerms_complete n w)
  have h2 : (allPerms n).length ≤ ws.length :=
    nodup_length_le_of_subset perm_decEq (allPerms_nodup n) (fun w _ => h.2.2 w)
  rw [allPerms_length] at h1 h2
  omega

private theorem bruhat_n2_dims : (allPerms 2).map bruhatCellRealDim = [0, 2] := by
  decide

private theorem bruhat_enumeration_main (n : Nat) (_ : 1 ≤ n) :
    ∃ ws : List (Perm n),
      IsBruhatCellList n ws ∧
      ws.length = fact n ∧
      (∀ w ∈ ws, ∃ k : Nat, bruhatCellRealDim w = 2 * k) ∧
      (n = 2 → ws.map bruhatCellRealDim = [0, 2]) := by
  refine ⟨allPerms n, ⟨allPerms_head n, allPerms_nodup n, allPerms_complete n⟩,
    allPerms_length n, fun w _ => ⟨bruhatLength w, rfl⟩, ?_⟩
  intro hn2
  subst hn2
  exact bruhat_n2_dims

/-! ### Part 3: Vanishing of `K¹(U(n)/Tⁿ)` and Rank `n!` of `K⁰(U(n)/Tⁿ)` -/

private theorem flag_variety_ktheory (K : ComplexKTheory) (n : Nat) (X : K.Space)
    (_ : 1 ≤ n) (hFlag : IsFlagVarietyCW K n X) :
    IsTrivial (K.K1 X) ∧
    ∃ φ : AbHom (freeAbGroup (fact n)) (K.K0 X), IsGroupIso φ := by
  rcases hFlag with ⟨ws, hBruhat, hFilt⟩
  have hlen : ws.length = fact n := bruhat_cell_list_length n ws hBruhat
  have htail_len : (ws.tail.map bruhatCellRealDim).length + 1 = fact n := by
    rw [List.length_map]
    cases hws : ws with
    | nil =>
      have hhead := hBruhat.1
      rw [hws] at hhead; cases hhead
    | cons w0 tl =>
      rw [hws] at hlen
      exact hlen
  have heven : ∀ d ∈ ws.tail.map bruhatCellRealDim, ∃ k : Nat, d = 2 * k := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨w, _, rfl⟩
    exact ⟨bruhatLength w, rfl⟩
  rcases even_cell_ktheory K (ws.tail.map bruhatCellRealDim) X heven hFilt with ⟨hK1, hK0⟩
  rw [htail_len] at hK0
  exact ⟨hK1, hK0⟩

/-! ### Part 4: Concrete `ComplexKTheory` Model and Parity Sharpness (`K¹(S¹) ≠ 0`) -/

private def abHomId (A : AbGroup) : AbHom A A where
  toFun a := a
  map_zero := rfl
  map_add _ _ := rfl

private theorem isGroupIso_id (A : AbGroup) : IsGroupIso (abHomId A) :=
  ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

private def abHomZero (A B : AbGroup) : AbHom A B where
  toFun _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.add_zero B.zero).symm

private def freeInl (r : Nat) : AbHom (freeAbGroup 1) (freeAbGroup (r + 1)) where
  toFun c := Fin.cases (c ⟨0, Nat.zero_lt_one⟩) (fun _ => 0)
  map_zero := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ _ => rfl
  map_add x y := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ _ => rfl

private def freeProj (r : Nat) : AbHom (freeAbGroup (r + 1)) (freeAbGroup r) where
  toFun v j := v j.succ
  map_zero := rfl
  map_add _ _ := rfl

private theorem free_exact_mid (r : Nat) : IsExactAt (freeInl r) (freeProj r) := by
  refine ⟨fun _ => rfl, fun v hv => ?_⟩
  refine ⟨fun _ => v ⟨0, Nat.zero_lt_succ r⟩, ?_⟩
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact (congrFun hv j).symm

private theorem free_exact_left (r : Nat) :
    IsExactAt (abHomZero (freeAbGroup 0) (freeAbGroup 1)) (freeInl r) := by
  refine ⟨fun _ => (freeInl r).map_zero, fun c hc => ?_⟩
  refine ⟨Fin.elim0, ?_⟩
  funext i
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  rw [hi]
  exact (congrFun hc ⟨0, Nat.zero_lt_succ r⟩).symm

private theorem free_exact_right (r : Nat) :
    IsExactAt (freeProj r) (abHomZero (freeAbGroup r) (freeAbGroup 0)) := by
  refine ⟨fun _ => rfl, fun u _ => ?_⟩
  exact ⟨Fin.cases 0 u, rfl⟩

private theorem free_exact_id_zero (r : Nat) :
    IsExactAt (abHomZero (freeAbGroup 0) (freeAbGroup r)) (abHomId (freeAbGroup r)) :=
  ⟨fun _ => rfl, fun _ hb => ⟨Fin.elim0, hb.symm⟩⟩

private theorem free_exact_zero_zero (A B : AbGroup) :
    IsExactAt (abHomZero A (freeAbGroup 0)) (abHomZero (freeAbGroup 0) B) :=
  ⟨fun _ => rfl, fun _ _ => ⟨A.zero, funext fun i => Fin.elim0 i⟩⟩

private def evenCellModel : ComplexKTheory where
  Space := Nat × Nat
  pt := (1, 0)
  K0 p := freeAbGroup p.1
  K1 p := freeAbGroup p.2
  K0_sphere d := if d % 2 = 0 then freeAbGroup 1 else freeAbGroup 0
  K1_sphere d := if d % 2 = 0 then freeAbGroup 0 else freeAbGroup 1
  K0_pt := ⟨abHomId (freeAbGroup 1), isGroupIso_id _⟩
  K1_pt := fun f => funext fun i => Fin.elim0 i
  bott0 k := by
    change ∃ φ : AbHom (freeAbGroup 1) (if 2 * k % 2 = 0 then freeAbGroup 1 else freeAbGroup 0), IsGroupIso φ
    rw [if_pos (Nat.mul_mod_right 2 k)]
    exact ⟨abHomId (freeAbGroup 1), isGroupIso_id _⟩
  bott1 k := by
    change ∃ φ : AbHom (freeAbGroup 0) (if 2 * k % 2 = 0 then freeAbGroup 0 else freeAbGroup 1), IsGroupIso φ
    rw [if_pos (Nat.mul_mod_right 2 k)]
    exact ⟨abHomId (freeAbGroup 0), isGroupIso_id _⟩
  AttachCell p q d :=
    (d % 2 = 0 ∧ q = (p.1 + 1, p.2)) ∨ (d % 2 = 1 ∧ q = (p.1, p.2 + 1))
  attach_hexagon {p q d} h := by
    rcases p with ⟨e, o⟩
    rcases h with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
    · simp only [hd, ↓reduceIte]
      exact ⟨{ q0 := freeInl e
               j0 := freeProj e
               δ0 := abHomZero (freeAbGroup e) (freeAbGroup 0)
               q1 := abHomZero (freeAbGroup 0) (freeAbGroup o)
               j1 := abHomId (freeAbGroup o)
               δ1 := abHomZero (freeAbGroup o) (freeAbGroup 1)
               exact_K0Y := free_exact_mid e
               exact_K0X := free_exact_right e
               exact_K1S := free_exact_zero_zero (freeAbGroup e) (freeAbGroup o)
               exact_K1Y := free_exact_id_zero o
               exact_K1X := ⟨fun _ => rfl, fun b _ => ⟨b, rfl⟩⟩
               exact_K0S := ⟨fun _ => (freeInl e).map_zero, fun c hc => by
                 have h0 := (free_exact_left e).2 c hc
                 rcases h0 with ⟨_, hcz⟩
                 exact ⟨(freeAbGroup o).zero, hcz⟩⟩ }⟩
    · have hne : d % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      exact ⟨{ q0 := abHomZero (freeAbGroup 0) (freeAbGroup e)
               j0 := abHomId (freeAbGroup e)
               δ0 := abHomZero (freeAbGroup e) (freeAbGroup 1)
               q1 := freeInl o
               j1 := freeProj o
               δ1 := abHomZero (freeAbGroup o) (freeAbGroup 0)
               exact_K0Y := free_exact_id_zero e
               exact_K0X := ⟨fun _ => rfl, fun b _ => ⟨b, rfl⟩⟩
               exact_K1S := ⟨fun _ => (freeInl o).map_zero, fun c hc => by
                 have h0 := (free_exact_left o).2 c hc
                 rcases h0 with ⟨_, hcz⟩
                 exact ⟨(freeAbGroup e).zero, hcz⟩⟩
               exact_K1Y := free_exact_mid o
               exact_K1X := free_exact_right o
               exact_K0S := free_exact_zero_zero (freeAbGroup o) (freeAbGroup e) }⟩

private theorem s1_nontrivial_k1 :
    ∃ (K : ComplexKTheory) (S1 : K.Space),
      HasCellFiltration K [1] S1 ∧ ¬ IsTrivial (K.K1 S1) := by
  refine ⟨evenCellModel, (1, 1), ?_, ?_⟩
  · exact HasCellFiltration.attach HasCellFiltration.base (Or.inr ⟨rfl, rfl⟩)
  · intro htriv
    have h1 := congrFun (htriv (fun _ => (1 : Int))) ⟨0, Nat.zero_lt_one⟩
    exact Int.zero_ne_one h1.symm

/-! ### Main Theorem Proof -/

theorem OMA.solution : type_of% @OMA.S_mo_366463.main :=
  ⟨even_cell_ktheory, bruhat_enumeration_main, flag_variety_ktheory, s1_nontrivial_k1⟩
