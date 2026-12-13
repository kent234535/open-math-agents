import OMAStatements.S_mo_266843

private lemma foldl_mul_r {A : Type} (zeroA : A) (addA mulA : A → A → A)
    (hmul_comm : ∀ a b, mulA a b = mulA b a)
    (hmul_zero : ∀ a, mulA a zeroA = zeroA)
    (hdist : ∀ a b c, mulA a (addA b c) = addA (mulA a b) (mulA a c))
    (l : List Nat) (f : Nat → A) (c : A) :
    mulA (l.foldl (fun acc j => addA acc (f j)) zeroA) c =
      l.foldl (fun acc j => addA acc (mulA (f j) c)) zeroA := by
  have hgen : ∀ (init : A),
      mulA (l.foldl (fun acc j => addA acc (f j)) init) c =
        l.foldl (fun acc j => addA acc (mulA (f j) c)) (mulA init c) := by
    induction l with
    | nil => intro _; rfl
    | cons x t ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih (addA init (f x)), hmul_comm (addA init (f x)) c, hdist,
          hmul_comm c init, hmul_comm c (f x)]
  rw [hgen zeroA, hmul_comm zeroA c, hmul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_266843.main := by
  refine ⟨?_, ?_⟩
  · -- ========================================================================
    -- (1) Stalk-level Mayer-Vietoris pushforward on X = X_1 ∪_D X_2
    -- ========================================================================
    intro R R₁ R₂ D LD oneR₂ oneD addR mulR addR₁ mulR₁ addR₂ mulR₂ addD mulD addLD smulLD
      π₁ π₂ ρ₁ ρ₂ φ₀ ψ₀ φInf ψInf
      hmul₂_assoc hmul₂_one_r hdist₂_r hmulD_assoc hmulD_one_r hsmulLD_add hsmulLD_mul
      hπ₁_add hπ₁_mul hπ₂_add hπ₂_mul hρ₁_add hρ₁_mul hρ₂_add hρ₂_mul
      hcompat hgluing huniq hlift_unit
      hφ₀_add hφ₀_smul hψ₀φ₀ hφ₀ψ₀ hφInf_add hφInf_smul hψInfφInf hφInfψInf
      Pushforward addPF smulPF
    let eE : LD := ψ₀ oneD
    let u : D := φInf eE
    let uinv : D := φ₀ (ψInf oneD)
    have hφ₀_inj : ∀ v w : LD, φ₀ v = φ₀ w → v = w := fun v w h => by
      have := congrArg ψ₀ h; rwa [hψ₀φ₀, hψ₀φ₀] at this
    have hφInf_inj : ∀ v w : LD, φInf v = φInf w → v = w := fun v w h => by
      have := congrArg ψInf h; rwa [hψInfφInf, hψInfφInf] at this
    have huinv_u : mulD uinv u = oneD := by
      have h1 : smulLD uinv eE = ψInf oneD := by
        apply hφ₀_inj
        rw [hφ₀_smul, hφ₀ψ₀, hmulD_one_r]
      have h2 := congrArg φInf h1
      rw [hφInf_smul, hφInfψInf] at h2
      exact h2
    have hu_uinv : mulD u uinv = oneD := by
      have h1 : smulLD u (ψInf oneD) = eE := by
        apply hφInf_inj
        rw [hφInf_smul, hφInfψInf, hmulD_one_r]
      have h2 := congrArg φ₀ h1
      rw [hφ₀_smul, hφ₀ψ₀] at h2
      exact h2
    obtain ⟨v, vinv, hvv, hvinv_v, hρ₂v, hρ₂vinv⟩ := hlift_unit u uinv hu_uinv huinv_u
    let Φ : R → Pushforward := fun r =>
      ⟨(π₁ r, mulR₂ (π₂ r) v, smulLD (ρ₁ (π₁ r)) eE),
       ⟨by rw [hφ₀_smul, hφ₀ψ₀, hmulD_one_r],
        by rw [hρ₂_mul, hρ₂v, hφInf_smul, hcompat r]⟩⟩
    refine ⟨Φ, ?_, ?_, ?_, ?_⟩
    · -- Additivity
      intro r r'
      apply Subtype.ext
      dsimp only [Φ, addPF]
      rw [hπ₁_add, hπ₂_add, hdist₂_r, hρ₁_add, hsmulLD_add]
    · -- R-linearity
      intro r r'
      apply Subtype.ext
      dsimp only [Φ, smulPF]
      rw [hπ₁_mul, hπ₂_mul, hmul₂_assoc, hρ₁_mul, hsmulLD_mul]
    · -- Injectivity
      intro r r' h
      have hval := congrArg Subtype.val h
      have h1 : π₁ r = π₁ r' := congrArg Prod.fst hval
      have h2v : mulR₂ (π₂ r) v = mulR₂ (π₂ r') v := congrArg (fun p => p.2.1) hval
      have h2 : π₂ r = π₂ r' := by
        have h' := congrArg (fun x => mulR₂ x vinv) h2v
        rwa [hmul₂_assoc, hmul₂_assoc, hvv, hmul₂_one_r, hmul₂_one_r] at h'
      exact huniq r r' h1 h2
    · -- Surjectivity
      intro s
      have hsE : s.1.2.2 = smulLD (ρ₁ s.1.1) eE := by
        apply hφ₀_inj
        rw [hφ₀_smul, hφ₀ψ₀, hmulD_one_r, s.2.1]
      have hgl : ρ₁ s.1.1 = ρ₂ (mulR₂ s.1.2.1 vinv) := by
        rw [hρ₂_mul, hρ₂vinv, s.2.2, hsE, hφInf_smul, hmulD_assoc, hu_uinv, hmulD_one_r]
      obtain ⟨r, hr₁, hr₂⟩ := hgluing s.1.1 (mulR₂ s.1.2.1 vinv) hgl
      refine ⟨r, ?_⟩
      apply Subtype.ext
      dsimp only [Φ]
      have h2 : mulR₂ (π₂ r) v = s.1.2.1 := by
        rw [hr₂, hmul₂_assoc, hvinv_v, hmul₂_one_r]
      exact Prod.ext hr₁ (Prod.ext h2 (by rw [hr₁, ← hsE]))
  · -- ========================================================================
    -- (2) Concrete local model R = A[x, y]/(xy) and Y = Proj(Sym_R(x, y))
    -- ========================================================================
    intro A zeroA oneA addA mulA lam lamInv
      hadd_zero hmul_assoc hmul_comm hmul_one hmul_zero hdist hlam
      FinSupp Raw IsPoly addSeq mulPoly mulBranch addRaw mulR
      smulU1 smulU2 addPair smulPair coeffU1 coeffU2 Glues
    have hmul_zero_l : ∀ a : A, mulA zeroA a = zeroA := fun a => by rw [hmul_comm, hmul_zero]
    have hmul_one_l : ∀ a : A, mulA oneA a = a := fun a => by rw [hmul_comm, hmul_one]
    have hdist_r : ∀ a b c : A, mulA (addA a b) c = addA (mulA a c) (mulA b c) := fun a b c => by
      rw [hmul_comm (addA a b) c, hdist, hmul_comm c a, hmul_comm c b]
    have hlam_cancel : ∀ a : A, mulA lam a = zeroA → a = zeroA := fun a h => by
      have h1 := congrArg (fun x => mulA lamInv x) h
      rw [← hmul_assoc, hmul_comm lamInv lam, hlam, hmul_one_l, hmul_zero] at h1
      exact h1
    have hzero_fs : FinSupp (fun _ => zeroA) := ⟨0, fun _ _ => rfl⟩
    have hunit_fs : ∀ c : A, FinSupp (fun k => match k with | 0 => c | _ + 1 => zeroA) := fun c =>
      ⟨1, fun k hk => by cases k with | zero => omega | succ _ => rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · -- (2a) d = 0: Γ(Y, M_0) ≅ R as an R-module
      let Φ : Raw → Raw × Raw := fun r =>
        ((mulA r.1 lam, fun k => mulA (r.2.1 k) lam, fun _ => zeroA),
         (r.1, r.2.2, fun _ => zeroA))
      refine ⟨Φ, ?_, ?_, ?_, ?_, ?_⟩
      · -- Preserves IsPoly and Glues 0
        intro r ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩
        refine ⟨⟨⟨N₁, fun k hk => by dsimp only [Φ]; rw [hN₁ k hk, hmul_zero_l]⟩, hzero_fs⟩,
                ⟨⟨N₂, hN₂⟩, hzero_fs⟩, ?_⟩
        intro m
        cases m with
        | ofNat k =>
          cases k with
          | zero => exact hmul_comm r.1 lam
          | succ j =>
            change zeroA = mulA lam (coeffU2 (r.1, r.2.2, fun _ => zeroA) (Int.ofNat (j + 1) - 0))
            have hsub : (Int.ofNat (j + 1) - 0 : Int) = Int.ofNat (j + 1) := Int.sub_zero _
            rw [hsub]
            exact (hmul_zero lam).symm
        | negSucc j =>
          change zeroA = mulA lam (coeffU2 (r.1, r.2.2, fun _ => zeroA) (Int.negSucc j - 0))
          have hsub : (Int.negSucc j - 0 : Int) = Int.negSucc j := Int.sub_zero _
          rw [hsub]
          exact (hmul_zero lam).symm
      · -- Additivity
        intro r₁ r₂
        dsimp only [Φ, addRaw, addPair, addSeq]
        refine Prod.ext (Prod.ext (hdist_r r₁.1 r₂.1 lam) (Prod.ext ?_ ?_))
          (Prod.ext rfl (Prod.ext rfl ?_))
        · funext k; exact hdist_r (r₁.2.1 k) (r₂.2.1 k) lam
        · funext k; exact (hadd_zero zeroA).symm
        · funext k; exact (hadd_zero zeroA).symm
      · -- R-linearity
        intro r₁ r₂
        dsimp only [Φ, mulR, smulPair, smulU1, smulU2]
        refine Prod.ext (Prod.ext (hmul_assoc r₁.1 r₂.1 lam) (Prod.ext ?_ ?_))
          (Prod.ext rfl (Prod.ext rfl ?_))
        · funext k
          cases k with
          | zero =>
            dsimp only [mulBranch]
            rw [hdist_r, hmul_assoc, hmul_assoc, hmul_comm (r₁.2.1 0) lam, ← hmul_assoc r₂.1 lam]
          | succ m =>
            dsimp only [mulBranch, mulPoly]
            rw [hdist_r, hdist_r, hmul_assoc, hmul_assoc,
                hmul_comm (r₁.2.1 (m + 1)) lam, ← hmul_assoc r₂.1 lam,
                foldl_mul_r zeroA addA mulA hmul_comm hmul_zero hdist]
            congr 1; congr 1
            funext acc j
            rw [hmul_assoc]
        · funext k; exact (hmul_zero r₁.1).symm
        · funext k; exact (hmul_zero r₁.1).symm
      · -- Injectivity
        intro r₁ r₂ h
        have h2 : r₁.1 = r₂.1 := congrArg (fun p => p.2.1) h
        have h22 : r₁.2.2 = r₂.2.2 := congrArg (fun p => p.2.2.1) h
        have h12 : (fun k => mulA (r₁.2.1 k) lam) = (fun k => mulA (r₂.2.1 k) lam) :=
          congrArg (fun p => p.1.2.1) h
        have h21 : r₁.2.1 = r₂.2.1 := by
          funext k
          have hk := congrArg (fun x => mulA x lamInv) (congrFun h12 k)
          rwa [hmul_assoc, hmul_assoc, hlam, hmul_one, hmul_one] at hk
        exact Prod.ext h2 (Prod.ext h21 h22)
      · -- Surjectivity
        intro s ⟨⟨N₁, hN₁⟩, _⟩ ⟨⟨N₂, hN₂⟩, _⟩ hgl
        let r : Raw := (s.2.1, fun k => mulA (s.1.2.1 k) lamInv, s.2.2.1)
        refine ⟨r, ⟨⟨N₁, fun k hk => by dsimp only [r]; rw [hN₁ k hk, hmul_zero_l]⟩, ⟨N₂, hN₂⟩⟩, ?_⟩
        have hc : mulA s.2.1 lam = s.1.1 := by
          have h0 : s.1.1 = mulA lam s.2.1 := hgl 0
          rw [hmul_comm s.2.1 lam, ← h0]
        have hf1 : (fun k => mulA (mulA (s.1.2.1 k) lamInv) lam) = s.1.2.1 := by
          funext k
          rw [hmul_assoc, hmul_comm lamInv lam, hlam, hmul_one]
        have hg1 : (fun _ => zeroA) = s.1.2.2 := by
          funext k
          have hk := hgl (Int.ofNat (k + 1))
          have hsub : (Int.ofNat (k + 1) - 0 : Int) = Int.ofNat (k + 1) := Int.sub_zero _
          rw [hsub] at hk
          dsimp only [coeffU1, coeffU2] at hk
          rw [hmul_zero] at hk
          exact hk.symm
        have hg2 : (fun _ => zeroA) = s.2.2.2 := by
          funext k
          have hk := hgl (Int.negSucc k)
          have hsub : (Int.negSucc k - 0 : Int) = Int.negSucc k := Int.sub_zero _
          rw [hsub] at hk
          dsimp only [coeffU1, coeffU2] at hk
          exact (hlam_cancel (s.2.2.2 k) hk.symm).symm
        exact Prod.ext (Prod.ext hc (Prod.ext hf1 hg1)) (Prod.ext rfl (Prod.ext rfl hg2))
    · -- (2b) d = -1: not cyclic over R when 1_A ≠ 0_A
      intro h10 ⟨e, _, _, he_gl, hgen⟩
      have he1 : e.1.1 = zeroA := by
        have h0 := he_gl 0
        have hsub : ((0 : Int) - (-1 : Int)) = Int.ofNat 1 := rfl
        rw [hsub] at h0
        dsimp only [coeffU1, coeffU2] at h0
        rwa [hmul_zero] at h0
      have he2 : e.2.1 = zeroA := by
        have h1 := he_gl (-1)
        have hsub : ((-1 : Int) - (-1 : Int)) = Int.ofNat 0 := rfl
        rw [hsub] at h1
        dsimp only [coeffU1, coeffU2] at h1
        exact hlam_cancel e.2.1 h1.symm
      -- Test section sX = ((0, [1,0,...], 0), (0, 0, 0)) representing x on U_1, 0 on U_2
      let sX : Raw × Raw :=
        ((zeroA, fun k => match k with | 0 => oneA | _ + 1 => zeroA, fun _ => zeroA),
         (zeroA, fun _ => zeroA, fun _ => zeroA))
      -- Test section sY = ((0, 0, 0), (0, [1,0,...], 0)) representing 0 on U_1, y on U_2
      let sY : Raw × Raw :=
        ((zeroA, fun _ => zeroA, fun _ => zeroA),
         (zeroA, fun k => match k with | 0 => oneA | _ + 1 => zeroA, fun _ => zeroA))
      have hsX_gl : Glues (-1) sX := by
        intro m
        cases m with
        | ofNat k =>
          cases k with
          | zero => exact (hmul_zero lam).symm
          | succ j =>
            change zeroA = mulA lam (coeffU2 sX.2 (Int.ofNat (j + 1) - (-1)))
            have hsub : (Int.ofNat (j + 1) - (-1) : Int) = Int.ofNat (j + 2) := by change ((j + 1 : Nat) : Int) - (-1) = ((j + 2 : Nat) : Int); omega
            rw [hsub]; exact (hmul_zero lam).symm
        | negSucc j =>
          cases j with
          | zero =>
            change zeroA = mulA lam (coeffU2 sX.2 (Int.negSucc 0 - (-1)))
            have hsub : (Int.negSucc 0 - (-1) : Int) = Int.ofNat 0 := rfl
            rw [hsub]; exact (hmul_zero lam).symm
          | succ k =>
            change zeroA = mulA lam (coeffU2 sX.2 (Int.negSucc (k + 1) - (-1)))
            have hsub : (Int.negSucc (k + 1) - (-1) : Int) = Int.negSucc k := by omega
            rw [hsub]; exact (hmul_zero lam).symm
      have hsY_gl : Glues (-1) sY := by
        intro m
        cases m with
        | ofNat k =>
          cases k with
          | zero => exact (hmul_zero lam).symm
          | succ j =>
            change zeroA = mulA lam (coeffU2 sY.2 (Int.ofNat (j + 1) - (-1)))
            have hsub : (Int.ofNat (j + 1) - (-1) : Int) = Int.ofNat (j + 2) := by change ((j + 1 : Nat) : Int) - (-1) = ((j + 2 : Nat) : Int); omega
            rw [hsub]; exact (hmul_zero lam).symm
        | negSucc j =>
          cases j with
          | zero =>
            change zeroA = mulA lam (coeffU2 sY.2 (Int.negSucc 0 - (-1)))
            have hsub : (Int.negSucc 0 - (-1) : Int) = Int.ofNat 0 := rfl
            rw [hsub]; exact (hmul_zero lam).symm
          | succ k =>
            change zeroA = mulA lam (coeffU2 sY.2 (Int.negSucc (k + 1) - (-1)))
            have hsub : (Int.negSucc (k + 1) - (-1) : Int) = Int.negSucc k := by omega
            rw [hsub]; exact (hmul_zero lam).symm
      obtain ⟨r₁, _, hr₁⟩ := hgen sX ⟨hunit_fs oneA, hzero_fs⟩ ⟨hzero_fs, hzero_fs⟩ hsX_gl
      obtain ⟨r₂, _, hr₂⟩ := hgen sY ⟨hzero_fs, hzero_fs⟩ ⟨hunit_fs oneA, hzero_fs⟩ hsY_gl
      have h1x : mulA r₁.1 (e.1.2.1 0) = oneA := by
        have h := congrFun (congrArg (fun p => p.1.2.1) hr₁) 0
        dsimp only [smulPair, smulU1, mulBranch, sX] at h
        rwa [he1, hmul_zero_l, hadd_zero] at h
      have h1y : mulA r₁.1 (e.2.2.1 0) = zeroA := by
        have h := congrFun (congrArg (fun p => p.2.2.1) hr₁) 0
        dsimp only [smulPair, smulU2, mulBranch, sX] at h
        rwa [he2, hmul_zero_l, hadd_zero] at h
      have h2y : mulA r₂.1 (e.2.2.1 0) = oneA := by
        have h := congrFun (congrArg (fun p => p.2.2.1) hr₂) 0
        dsimp only [smulPair, smulU2, mulBranch, sY] at h
        rwa [he2, hmul_zero_l, hadd_zero] at h
      have he20 : e.2.2.1 0 = zeroA := by
        calc e.2.2.1 0 = mulA oneA (e.2.2.1 0) := (hmul_one_l _).symm
          _ = mulA (mulA r₁.1 (e.1.2.1 0)) (e.2.2.1 0) := by rw [h1x]
          _ = mulA (e.1.2.1 0) (mulA r₁.1 (e.2.2.1 0)) := by
                rw [hmul_assoc, hmul_comm r₁.1, hmul_assoc, hmul_comm (e.2.2.1 0) r₁.1]
          _ = zeroA := by rw [h1y, hmul_zero]
      rw [he20, hmul_zero] at h2y
      exact h10 h2y.symm
    · -- (2c) d = +1: not cyclic over R when 1_A ≠ 0_A
      intro h10 ⟨e, _, _, _, hgen⟩
      -- Test section s1 = ((1, 0, 0), (0, 0, [lamInv, 0, ...]))
      let s1 : Raw × Raw :=
        ((oneA, fun _ => zeroA, fun _ => zeroA),
         (zeroA, fun _ => zeroA, fun k => match k with | 0 => lamInv | _ + 1 => zeroA))
      -- Test section s2 = ((0, 0, [lam, 0, ...]), (1, 0, 0))
      let s2 : Raw × Raw :=
        ((zeroA, fun _ => zeroA, fun k => match k with | 0 => lam | _ + 1 => zeroA),
         (oneA, fun _ => zeroA, fun _ => zeroA))
      have hs1_gl : Glues 1 s1 := by
        intro m
        cases m with
        | ofNat k =>
          cases k with
          | zero =>
            change oneA = mulA lam (coeffU2 s1.2 ((0 : Int) - 1))
            have hsub : ((0 : Int) - 1) = Int.negSucc 0 := rfl
            rw [hsub]; exact hlam.symm
          | succ j =>
            change zeroA = mulA lam (coeffU2 s1.2 (Int.ofNat (j + 1) - 1))
            have hsub : (Int.ofNat (j + 1) - 1 : Int) = Int.ofNat j := by change ((j + 1 : Nat) : Int) - 1 = (j : Int); omega
            rw [hsub]
            cases j with
            | zero => exact (hmul_zero lam).symm
            | succ _ => exact (hmul_zero lam).symm
        | negSucc j =>
          change zeroA = mulA lam (coeffU2 s1.2 (Int.negSucc j - 1))
          have hsub : (Int.negSucc j - 1 : Int) = Int.negSucc (j + 1) := by omega
          rw [hsub]; exact (hmul_zero lam).symm
      have hs2_gl : Glues 1 s2 := by
        intro m
        cases m with
        | ofNat k =>
          cases k with
          | zero =>
            change zeroA = mulA lam (coeffU2 s2.2 ((0 : Int) - 1))
            have hsub : ((0 : Int) - 1) = Int.negSucc 0 := rfl
            rw [hsub]; exact (hmul_zero lam).symm
          | succ j =>
            cases j with
            | zero =>
              change lam = mulA lam (coeffU2 s2.2 (Int.ofNat 1 - 1))
              have hsub : (Int.ofNat 1 - 1 : Int) = Int.ofNat 0 := rfl
              rw [hsub]; exact (hmul_one lam).symm
            | succ i =>
              change zeroA = mulA lam (coeffU2 s2.2 (Int.ofNat (i + 2) - 1))
              have hsub : (Int.ofNat (i + 2) - 1 : Int) = Int.ofNat (i + 1) := by change ((i + 2 : Nat) : Int) - 1 = ((i + 1 : Nat) : Int); omega
              rw [hsub]; exact (hmul_zero lam).symm
        | negSucc j =>
          change zeroA = mulA lam (coeffU2 s2.2 (Int.negSucc j - 1))
          have hsub : (Int.negSucc j - 1 : Int) = Int.negSucc (j + 1) := by omega
          rw [hsub]; exact (hmul_zero lam).symm
      obtain ⟨r₁, _, hr₁⟩ := hgen s1 ⟨hzero_fs, hzero_fs⟩ ⟨hzero_fs, hunit_fs lamInv⟩ hs1_gl
      obtain ⟨r₂, _, hr₂⟩ := hgen s2 ⟨hzero_fs, hunit_fs lam⟩ ⟨hzero_fs, hzero_fs⟩ hs2_gl
      have h11 : mulA r₁.1 e.1.1 = oneA := congrArg (fun p => p.1.1) hr₁
      have h12 : mulA r₁.1 e.2.1 = zeroA := congrArg (fun p => p.2.1) hr₁
      have h22 : mulA r₂.1 e.2.1 = oneA := congrArg (fun p => p.2.1) hr₂
      have he2 : e.2.1 = zeroA := by
        calc e.2.1 = mulA oneA e.2.1 := (hmul_one_l _).symm
          _ = mulA (mulA r₁.1 e.1.1) e.2.1 := by rw [h11]
          _ = mulA e.1.1 (mulA r₁.1 e.2.1) := by
                rw [hmul_assoc, hmul_comm r₁.1, hmul_assoc, hmul_comm e.2.1 r₁.1]
          _ = zeroA := by rw [h12, hmul_zero]
      rw [he2, hmul_zero] at h22
      exact h10 h22.symm
