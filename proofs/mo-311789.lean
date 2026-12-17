import OMAStatements.S_mo_311789

open OMA.S_mo_311789

/-! ### Part 1: Transfinite Factorization, Naturality, and Uniqueness -/

private structure StageFactor (C : Cat) (I : TransfiniteIndex)
    (S : HirschhornSystem C I) (a : I.Idx) where
  mor : C.Hom (S.V.obj a) (S.Z.obj a)
  comm : C.comp (S.u a) mor = C.comp (S.retr a) (S.j a)

private structure InnerFactor (C : Cat) (I : TransfiniteIndex)
    (S : HirschhornSystem C I) (a b : I.Idx) (h_lt : I.lt b a)
    (hc : I.classify a = StageKind.succ b h_lt)
    (pres : InnerICellPresentation C (S.Xtilde.trans (I.le_of_lt h_lt))
      (S.j b) (S.j a) (S.rStep a b h_lt hc).phiTilde)
    (ξ : pres.J.Idx) where
  mor : C.Hom (pres.vSeq.obj ξ) (S.Z.obj a)
  comm : C.comp (S.u a) mor =
    C.comp (S.retr a)
      (C.comp pres.xtEnd (C.comp (pres.xtSeq.trans (pres.le_top ξ)) (pres.incl ξ)))

private def buildInnerFactor (C : Cat) (I : TransfiniteIndex)
    (S : HirschhornSystem C I) (a b : I.Idx) (h_lt : I.lt b a)
    (hc : I.classify a = StageKind.succ b h_lt)
    (hz : S.inZ a b h_lt hc)
    (fb : StageFactor C I S b)
    (pres : InnerICellPresentation C (S.Xtilde.trans (I.le_of_lt h_lt))
      (S.j b) (S.j a) (S.rStep a b h_lt hc).phiTilde) :
    ∀ ξ : pres.J.Idx, InnerFactor C I S a b h_lt hc pres ξ :=
  pres.J.wf.fix fun ξ rec =>
    match hcls : pres.J.classify ξ with
    | StageKind.zero hξ =>
      hξ ▸
        { mor := C.comp (S.Z.trans (I.le_of_lt h_lt)) (C.comp fb.mor pres.startIsoV_inv)
          comm := by
            have h1 :
                C.comp (S.u a)
                  (C.comp (S.Z.trans (I.le_of_lt h_lt)) (C.comp fb.mor pres.startIsoV_inv)) =
                C.comp (S.retr a) (C.comp (S.Xtilde.trans (I.le_of_lt h_lt))
                  (C.comp (S.j b) pres.startIsoV_inv)) := by
              rw [← C.comp_assoc, S.u_nat, C.comp_assoc, ← C.comp_assoc (S.u b), fb.comm,
                ← C.comp_assoc, ← C.comp_assoc, ← S.retr_nat, C.comp_assoc, C.comp_assoc]
            have h2 :
                C.comp (S.Xtilde.trans (I.le_of_lt h_lt)) (C.comp (S.j b) pres.startIsoV_inv) =
                C.comp pres.xtEnd (C.comp (pres.xtSeq.trans (pres.le_top pres.J.zero))
                  (pres.incl pres.J.zero)) := by
              rw [← C.comp_assoc, ← pres.start_compat, C.comp_assoc, C.comp_assoc,
                C.comp_assoc, pres.startIsoV_lr, C.comp_id]
            rw [h1, h2] }
    | StageKind.succ ξ' hξ' =>
      let prev := rec ξ' hξ'
      match pres.step ξ ξ' hξ' hcls with
      | InnerICellStep.skipped inv _ right_inv =>
        { mor := C.comp prev.mor inv
          comm := by
            have hinc :
                C.comp (pres.xtSeq.trans (pres.le_top ξ')) (C.comp (pres.incl ξ') inv) =
                C.comp (pres.xtSeq.trans (pres.le_top ξ)) (pres.incl ξ) := by
              have htrans :
                  pres.xtSeq.trans (pres.le_top ξ') =
                  C.comp (pres.xtSeq.trans (pres.le_top ξ))
                    (pres.xtSeq.trans (pres.J.le_of_lt hξ')) := by
                rw [pres.xtSeq.trans_comp]
              rw [htrans, C.comp_assoc, ← C.comp_assoc (pres.xtSeq.trans (pres.J.le_of_lt hξ')),
                ← pres.incl_nat (pres.J.le_of_lt hξ'), C.comp_assoc,
                right_inv, C.comp_id]
            calc C.comp (S.u a) (C.comp prev.mor inv)
                = C.comp (C.comp (S.u a) prev.mor) inv := by rw [C.comp_assoc]
              _ = C.comp (C.comp (S.retr a) (C.comp pres.xtEnd
                    (C.comp (pres.xtSeq.trans (pres.le_top ξ')) (pres.incl ξ')))) inv := by
                  rw [prev.comm]
              _ = C.comp (S.retr a) (C.comp pres.xtEnd
                    (C.comp (pres.xtSeq.trans (pres.le_top ξ')) (C.comp (pres.incl ξ') inv))) := by
                  rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
              _ = C.comp (S.retr a) (C.comp pres.xtEnd
                    (C.comp (pres.xtSeq.trans (pres.le_top ξ)) (pres.incl ξ))) := by
                  rw [hinc] }
      | InnerICellStep.attached _ _ cellMor attachV cellV pushoutV cellInDtilde
          incl_step incl_cell =>
        let g : C.Hom _ (S.Z.obj a) :=
          C.comp (S.zCellMap a b h_lt hc hz) (C.comp (S.rStep a b h_lt hc).q cellInDtilde)
        have hg_u :
            C.comp (S.u a) g =
            C.comp (S.retr a)
              (C.comp pres.xtEnd
                (C.comp (pres.xtSeq.trans (pres.le_top ξ)) (C.comp (pres.incl ξ) cellV))) := by
          dsimp only [g]
          rw [← C.comp_assoc, S.zCellMap_compat, ← C.comp_assoc,
            ← (S.rStep a b h_lt hc).retr_cell, C.comp_assoc, ← incl_cell,
            C.comp_assoc]
        have hstep_eq :
            C.comp (pres.xtSeq.trans (pres.le_top ξ')) (pres.incl ξ') =
            C.comp (pres.xtSeq.trans (pres.le_top ξ))
              (C.comp (pres.incl ξ) (pres.vSeq.trans (pres.J.le_of_lt hξ'))) := by
          have htrans :
              pres.xtSeq.trans (pres.le_top ξ') =
              C.comp (pres.xtSeq.trans (pres.le_top ξ))
                (pres.xtSeq.trans (pres.J.le_of_lt hξ')) := by
            rw [pres.xtSeq.trans_comp]
          rw [htrans, C.comp_assoc, ← incl_step]
        have hcompat : C.comp prev.mor attachV = C.comp g cellMor := by
          apply S.u_mono a
          calc C.comp (S.u a) (C.comp prev.mor attachV)
              = C.comp (C.comp (S.u a) prev.mor) attachV := by rw [C.comp_assoc]
            _ = C.comp (C.comp (S.retr a) (C.comp pres.xtEnd
                  (C.comp (pres.xtSeq.trans (pres.le_top ξ')) (pres.incl ξ')))) attachV := by
                rw [prev.comm]
            _ = C.comp (S.retr a) (C.comp pres.xtEnd
                  (C.comp (pres.xtSeq.trans (pres.le_top ξ))
                    (C.comp (pres.incl ξ)
                      (C.comp (pres.vSeq.trans (pres.J.le_of_lt hξ')) attachV)))) := by
                rw [hstep_eq, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc]
            _ = C.comp (S.retr a) (C.comp pres.xtEnd
                  (C.comp (pres.xtSeq.trans (pres.le_top ξ))
                    (C.comp (pres.incl ξ) (C.comp cellV cellMor)))) := by
                rw [pushoutV.comm]
            _ = C.comp (C.comp (S.retr a) (C.comp pres.xtEnd
                  (C.comp (pres.xtSeq.trans (pres.le_top ξ))
                    (C.comp (pres.incl ξ) cellV)))) cellMor := by
                rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc]
            _ = C.comp (C.comp (S.u a) g) cellMor := by rw [← hg_u]
            _ = C.comp (S.u a) (C.comp g cellMor) := by rw [C.comp_assoc]
        let m := pushoutV.desc prev.mor g hcompat
        { mor := m
          comm := by
            apply pushoutV.uniq
            · calc C.comp (C.comp (S.u a) m) (pres.vSeq.trans (pres.J.le_of_lt hξ'))
                  = C.comp (S.u a) (C.comp m (pres.vSeq.trans (pres.J.le_of_lt hξ'))) := by
                      rw [C.comp_assoc]
                _ = C.comp (S.u a) prev.mor := by rw [pushoutV.fac_left]
                _ = C.comp (S.retr a) (C.comp pres.xtEnd
                      (C.comp (pres.xtSeq.trans (pres.le_top ξ')) (pres.incl ξ'))) := prev.comm
                _ = C.comp (S.retr a) (C.comp pres.xtEnd
                      (C.comp (pres.xtSeq.trans (pres.le_top ξ))
                        (C.comp (pres.incl ξ) (pres.vSeq.trans (pres.J.le_of_lt hξ'))))) := by
                      rw [hstep_eq]
                _ = C.comp (C.comp (S.retr a) (C.comp pres.xtEnd
                      (C.comp (pres.xtSeq.trans (pres.le_top ξ)) (pres.incl ξ))))
                      (pres.vSeq.trans (pres.J.le_of_lt hξ')) := by
                      rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
            · calc C.comp (C.comp (S.u a) m) cellV
                  = C.comp (S.u a) (C.comp m cellV) := by rw [C.comp_assoc]
                _ = C.comp (S.u a) g := by rw [pushoutV.fac_right]
                _ = C.comp (S.retr a) (C.comp pres.xtEnd
                      (C.comp (pres.xtSeq.trans (pres.le_top ξ))
                        (C.comp (pres.incl ξ) cellV))) := hg_u
                _ = C.comp (C.comp (S.retr a) (C.comp pres.xtEnd
                      (C.comp (pres.xtSeq.trans (pres.le_top ξ)) (pres.incl ξ)))) cellV := by
                      rw [C.comp_assoc, C.comp_assoc, C.comp_assoc] }
    | StageKind.limit =>
      let colim := pres.limitColimit ξ hcls
      let c : ∀ ζ, pres.J.lt ζ ξ → C.Hom (pres.vSeq.obj ζ) (S.Z.obj a) :=
        fun ζ hζ => (rec ζ hζ).mor
      have hc_cone :
          ∀ {ζ₁ ζ₂} (h12 : pres.J.le ζ₁ ζ₂) (h2 : pres.J.lt ζ₂ ξ),
            C.comp (c ζ₂ h2) (pres.vSeq.trans h12) =
              c ζ₁ (pres.J.lt_of_le_of_lt h12 h2) := by
        intro ζ₁ ζ₂ h12 h2
        apply S.u_mono a
        rw [← C.comp_assoc, (rec ζ₂ h2).comm, (rec ζ₁ (pres.J.lt_of_le_of_lt h12 h2)).comm]
        rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, pres.incl_nat h12,
          ← C.comp_assoc (pres.xtSeq.trans (pres.le_top ζ₂)), pres.xtSeq.trans_comp]
      let m := colim.desc c hc_cone
      { mor := m
        comm := by
          apply colim.uniq
          intro ζ hζ
          rw [C.comp_assoc, colim.fac c hc_cone ζ hζ, (rec ζ hζ).comm]
          rw [C.comp_assoc, C.comp_assoc, C.comp_assoc,
            pres.incl_nat (pres.J.le_of_lt hζ),
            ← C.comp_assoc (pres.xtSeq.trans (pres.le_top ξ)), pres.xtSeq.trans_comp] }

private def buildOuterFactor (C : Cat) (I : TransfiniteIndex)
    (S : HirschhornSystem C I) (hcov : CoversUsedCells C I S) :
    ∀ a : I.Idx, StageFactor C I S a :=
  I.wf.fix fun a rec =>
    match hc : I.classify a with
    | StageKind.zero ha =>
      ha ▸
        { mor := C.comp S.zeroIsoZ (C.comp (S.retr I.zero) (S.j I.zero))
          comm := by
            rw [← C.comp_assoc, S.zeroIsoZ_compat, C.id_comp] }
    | StageKind.succ b h_lt =>
      let fb := rec b h_lt
      match hv : S.vStep a b h_lt hc with
      | OuterVStep.noCells inv _ right_inv =>
        { mor := C.comp (S.Z.trans (I.le_of_lt h_lt)) (C.comp fb.mor inv)
          comm := by
            rw [← C.comp_assoc, S.u_nat, C.comp_assoc, ← C.comp_assoc (S.u b), fb.comm,
              ← C.comp_assoc, ← C.comp_assoc, ← S.retr_nat, C.comp_assoc, C.comp_assoc,
              ← C.comp_assoc (S.Xtilde.trans (I.le_of_lt h_lt)),
              ← S.j_nat (I.le_of_lt h_lt), C.comp_assoc, right_inv, C.comp_id] }
      | OuterVStep.hasCells pres =>
        have huses : (S.vStep a b h_lt hc).usesCells := by
          rw [hv]; exact True.intro
        have hz : S.inZ a b h_lt hc := hcov a b h_lt hc huses
        let topFac := buildInnerFactor C I S a b h_lt hc hz fb pres pres.top
        { mor := C.comp topFac.mor pres.endIsoV_inv
          comm := by
            rw [← C.comp_assoc, topFac.comm, pres.xtSeq.trans_refl, C.id_comp,
              C.comp_assoc, C.comp_assoc, pres.end_compat] }
    | StageKind.limit =>
      let colim := S.vLimit a hc
      let c : ∀ b, I.lt b a → C.Hom (S.V.obj b) (S.Z.obj a) :=
        fun b hb => C.comp (S.Z.trans (I.le_of_lt hb)) (rec b hb).mor
      have hc_cone :
          ∀ {b d} (hbd : I.le b d) (hd : I.lt d a),
            C.comp (c d hd) (S.V.trans hbd) = c b (I.lt_of_le_of_lt hbd hd) := by
        intro b d hbd hd
        apply S.u_mono a
        dsimp only [c]
        calc C.comp (S.u a) (C.comp (C.comp (S.Z.trans (I.le_of_lt hd)) (rec d hd).mor) (S.V.trans hbd))
            = C.comp (C.comp (S.u a) (S.Z.trans (I.le_of_lt hd)))
                (C.comp (rec d hd).mor (S.V.trans hbd)) := by rw [C.comp_assoc, C.comp_assoc]
          _ = C.comp (S.X.trans (I.le_of_lt hd))
                (C.comp (C.comp (S.u d) (rec d hd).mor) (S.V.trans hbd)) := by
              rw [S.u_nat, C.comp_assoc, C.comp_assoc]
          _ = C.comp (C.comp (S.X.trans (I.le_of_lt hd)) (S.retr d))
                (C.comp (S.j d) (S.V.trans hbd)) := by
              rw [(rec d hd).comm, C.comp_assoc, C.comp_assoc]
          _ = C.comp (S.retr a)
                (C.comp (S.Xtilde.trans (I.le_of_lt hd))
                  (C.comp (S.Xtilde.trans hbd) (S.j b))) := by
              rw [← S.retr_nat, S.j_nat hbd, C.comp_assoc]
          _ = C.comp (C.comp (S.retr a) (S.Xtilde.trans (I.le_of_lt (I.lt_of_le_of_lt hbd hd))))
                (S.j b) := by
              rw [← C.comp_assoc (S.Xtilde.trans (I.le_of_lt hd)), S.Xtilde.trans_comp,
                C.comp_assoc]
          _ = C.comp (S.X.trans (I.le_of_lt (I.lt_of_le_of_lt hbd hd)))
                (C.comp (S.u b) (rec b (I.lt_of_le_of_lt hbd hd)).mor) := by
              rw [S.retr_nat, C.comp_assoc, ← (rec b (I.lt_of_le_of_lt hbd hd)).comm]
          _ = C.comp (S.u a)
                (C.comp (S.Z.trans (I.le_of_lt (I.lt_of_le_of_lt hbd hd)))
                  (rec b (I.lt_of_le_of_lt hbd hd)).mor) := by
              rw [← C.comp_assoc, ← S.u_nat, C.comp_assoc]
      let m := colim.desc c hc_cone
      { mor := m
        comm := by
          apply colim.uniq
          intro b hb
          rw [C.comp_assoc, colim.fac c hc_cone b hb]
          dsimp only [c]
          rw [← C.comp_assoc, S.u_nat, C.comp_assoc, (rec b hb).comm,
            ← C.comp_assoc, ← S.retr_nat, C.comp_assoc, C.comp_assoc,
            S.j_nat (I.le_of_lt hb)] }

private theorem factorization_main (C : Cat) (I : TransfiniteIndex)
    (S : HirschhornSystem C I) (hcov : CoversUsedCells C I S) :
    ∃ f : ∀ a : I.Idx, C.Hom (S.V.obj a) (S.Z.obj a),
      (∀ a, C.comp (S.u a) (f a) = C.comp (S.retr a) (S.j a)) ∧
      (∀ {a b} (h : I.le a b),
        C.comp (f b) (S.V.trans h) = C.comp (S.Z.trans h) (f a)) ∧
      (∀ a (g : C.Hom (S.V.obj a) (S.Z.obj a)),
        C.comp (S.u a) g = C.comp (S.retr a) (S.j a) → g = f a) := by
  let fam := buildOuterFactor C I S hcov
  refine ⟨fun a => (fam a).mor, fun a => (fam a).comm, ?_, ?_⟩
  · intro a b hab
    apply S.u_mono b
    rw [← C.comp_assoc, (fam b).comm, C.comp_assoc, S.j_nat hab,
      ← C.comp_assoc, S.retr_nat hab, C.comp_assoc, ← (fam a).comm,
      ← C.comp_assoc, ← S.u_nat hab, C.comp_assoc]
  · intro a g hg
    apply S.u_mono a
    rw [hg, (fam a).comm]

/-! ### Part 2: Concrete Finite-Set Counterexample Showing Necessity of Coverage -/

private def fin2Index : TransfiniteIndex where
  Idx := Fin 2
  lt a b := a.val < b.val
  le a b := a.val ≤ b.val
  wf := InvImage.wf (fun a : Fin 2 => a.val) Nat.lt_wfRel.wf
  le_refl _ := Nat.le_refl _
  le_trans h1 h2 := Nat.le_trans h1 h2
  le_of_lt h := Nat.le_of_lt h
  lt_of_le_of_lt h1 h2 := Nat.lt_of_le_of_lt h1 h2
  zero := ⟨0, Nat.zero_lt_succ 1⟩
  zero_le _ := Nat.zero_le _
  classify a :=
    match a with
    | ⟨0, _⟩ => StageKind.zero rfl
    | ⟨1, _⟩ => StageKind.succ ⟨0, Nat.zero_lt_succ 1⟩ Nat.zero_lt_one

private def fin0Elim {n : Nat} : Fin 0 → Fin n := Fin.elim0

private theorem fin0_fun_eq {n : Nat} (f g : Fin 0 → Fin n) : f = g := by
  funext x
  exact Fin.elim0 x

private def obj0 : FinSetCat.Obj := (0 : Nat)
private def obj1 : FinSetCat.Obj := (1 : Nat)

private def pushout0011 :
    PushoutSquare FinSetCat (A := obj0) (B := obj0) (D := obj1) (P := obj1)
      (fun x => x) fin0Elim fin0Elim (fun x => x) where
  comm := fin0_fun_eq _ _
  desc _ v _ := v
  fac_left u _ _ := fin0_fun_eq _ u
  fac_right _ _ _ := rfl
  uniq _ _ _ h2 := h2

private def pushout0101 :
    PushoutSquare FinSetCat (A := obj0) (B := obj1) (D := obj0) (P := obj1)
      fin0Elim (fun x => x) (fun x => x) fin0Elim where
  comm := fin0_fun_eq _ _
  desc u _ _ := u
  fac_left _ _ _ := rfl
  fac_right _ v _ := fin0_fun_eq _ v
  uniq _ _ h1 _ := h1

private def ceXObj : Fin 3 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

private def ceXTrans {a b : Fin 3} (h : fin3Index.le a b) :
    Fin (ceXObj a) → Fin (ceXObj b) :=
  match a, b, h with
  | ⟨0, _⟩, ⟨0, _⟩, _ => fun x => x
  | ⟨0, _⟩, ⟨1, _⟩, _ => fin0Elim
  | ⟨0, _⟩, ⟨2, _⟩, _ => fin0Elim
  | ⟨1, _⟩, ⟨1, _⟩, _ => fun x => x
  | ⟨1, _⟩, ⟨2, _⟩, _ => fun x => x
  | ⟨2, _⟩, ⟨2, _⟩, _ => fun x => x
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h)
  | ⟨2, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 1 h)
  | ⟨2, _⟩, ⟨1, _⟩, h => False.elim (Nat.not_succ_le_self 1 h)

private def ceXSeq : TransfiniteSeq FinSetCat fin3Index where
  obj := ceXObj
  trans := ceXTrans
  trans_refl a := by
    match a with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  trans_comp {a b c} hab hbc := by
    dsimp [fin3Index] at hab hbc
    match a, b, c with
    | ⟨0, _⟩, _, _ => exact fin0_fun_eq _ _
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩, _ => exact False.elim (Nat.not_succ_le_zero 0 hab)
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (Nat.not_succ_le_zero 0 hbc)
    | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => exact False.elim (Nat.not_succ_le_zero 1 hbc)
    | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ => exact False.elim (Nat.not_succ_le_self 1 hbc)
    | ⟨2, _⟩, ⟨0, _⟩, _ => exact False.elim (Nat.not_succ_le_zero 1 hab)
    | ⟨2, _⟩, ⟨1, _⟩, _ => exact False.elim (Nat.not_succ_le_self 1 hab)
    | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => exact False.elim (Nat.not_succ_le_zero 1 hbc)
    | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => exact False.elim (Nat.not_succ_le_self 1 hbc)

private def ceZSeq : TransfiniteSeq FinSetCat fin3Index where
  obj _ := obj0
  trans _ := fun x => x
  trans_refl _ := rfl
  trans_comp _ _ := rfl

private def ceInnerSeq : TransfiniteSeq FinSetCat fin2Index where
  obj
    | ⟨0, _⟩ => obj0
    | ⟨1, _⟩ => obj1
  trans {a b} h :=
    match a, b, h with
    | ⟨0, _⟩, ⟨0, _⟩, _ => fun x => x
    | ⟨0, _⟩, ⟨1, _⟩, _ => fin0Elim
    | ⟨1, _⟩, ⟨1, _⟩, _ => fun x => x
    | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h)
  trans_refl a := by
    match a with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  trans_comp {a b c} hab hbc := by
    dsimp [fin2Index] at hab hbc
    match a, b, c with
    | ⟨0, _⟩, _, _ => exact fin0_fun_eq _ _
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩, _ => exact False.elim (Nat.not_succ_le_zero 0 hab)
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (Nat.not_succ_le_zero 0 hbc)

private def ceInnerPres :
    InnerICellPresentation FinSetCat
      (Xt_b := obj0) (Xt_a := obj1) (V_b := obj0) (V_a := obj1) (codTilde := obj1)
      fin0Elim (fun x => x) (fun x => x) (fun x => x) where
  J := fin2Index
  top := ⟨1, Nat.lt_succ_self 1⟩
  le_top ξ := match ξ with
    | ⟨0, _⟩ => Nat.zero_le 1
    | ⟨1, _⟩ => Nat.le_refl 1
  xtSeq := ceInnerSeq
  vSeq := ceInnerSeq
  incl _ := fun x => x
  incl_nat _ := rfl
  startIsoV := fun x => x
  startIsoV_inv := fun x => x
  startIsoV_lr := rfl
  startIsoV_rl := rfl
  endIsoV := fun x => x
  endIsoV_inv := fun x => x
  endIsoV_lr := rfl
  endIsoV_rl := rfl
  xtEnd := fun x => x
  start_compat := fin0_fun_eq _ _
  end_compat := rfl
  step ξ ξ' h hcls := by
    match ξ with
    | ⟨0, _⟩ => exact nomatch hcls
    | ⟨1, _⟩ =>
      cases hcls
      exact InnerICellStep.attached obj0 obj1 fin0Elim (fun x => x) (fun x => x)
        pushout0011 (fun x => x) (fin0_fun_eq _ _) rfl
  limitColimit η hcls := by
    match η with
    | ⟨0, _⟩ => exact nomatch hcls
    | ⟨1, _⟩ => exact nomatch hcls

private def counterexampleSystem : HirschhornSystem FinSetCat fin3Index where
  X := ceXSeq
  Xtilde := ceXSeq
  Z := ceZSeq
  V := ceXSeq
  sect _ := fun x => x
  retr _ := fun x => x
  retr_sect _ := rfl
  retr_nat _ := rfl
  u _ := fun x => Fin.elim0 x
  u_mono _ _ f g _ := by
    funext x
    exact Fin.elim0 (f x)
  u_nat _ := fin0_fun_eq _ _
  j _ := fun x => x
  j_nat _ := rfl
  zeroIsoZ := fun x => x
  zeroIsoZ_compat := fin0_fun_eq _ _
  kStep a b h hc := by
    match a with
    | ⟨0, _⟩ => exact nomatch hc
    | ⟨1, _⟩ =>
      cases hc
      exact ⟨obj0, obj1, fin0Elim, fun x => x, fun x => x, pushout0011⟩
    | ⟨2, _⟩ =>
      cases hc
      exact ⟨obj0, obj0, fun x => x, fin0Elim, fin0Elim, pushout0101⟩
  rStep a b h hc := by
    match a with
    | ⟨0, _⟩ => exact nomatch hc
    | ⟨1, _⟩ =>
      cases hc
      exact ⟨obj1, fun x => x, fun x => x, rfl⟩
    | ⟨2, _⟩ =>
      cases hc
      exact ⟨obj0, fun x => x, fin0Elim, fin0_fun_eq _ _⟩
  inZ a _ _ _ :=
    match a with
    | ⟨0, _⟩ => False
    | ⟨1, _⟩ => False
    | ⟨2, _⟩ => True
  zCellMap a b h hc hz := by
    match a with
    | ⟨0, _⟩ => exact nomatch hc
    | ⟨1, _⟩ => exact False.elim hz
    | ⟨2, _⟩ =>
      cases hc
      exact fun x => x
  zCellMap_compat a b h hc hz := by
    match a with
    | ⟨0, _⟩ => exact nomatch hc
    | ⟨1, _⟩ => exact False.elim hz
    | ⟨2, _⟩ =>
      cases hc
      exact fin0_fun_eq _ _
  vStep a b h hc := by
    match a with
    | ⟨0, _⟩ => exact nomatch hc
    | ⟨1, _⟩ =>
      cases hc
      exact OuterVStep.hasCells ceInnerPres
    | ⟨2, _⟩ =>
      cases hc
      exact OuterVStep.noCells (fun x => x) rfl rfl
  vLimit μ hc := by
    match μ with
    | ⟨0, _⟩ => exact nomatch hc
    | ⟨1, _⟩ => exact nomatch hc
    | ⟨2, _⟩ => exact nomatch hc

private theorem counterexample_main :
    ∃ S : HirschhornSystem FinSetCat fin3Index,
      ¬ CoversUsedCells FinSetCat fin3Index S ∧
      ¬ ∃ f : FinSetCat.Hom (S.V.obj ⟨2, by decide⟩) (S.Z.obj ⟨2, by decide⟩),
        FinSetCat.comp (S.u ⟨2, by decide⟩) f =
          FinSetCat.comp (S.retr ⟨2, by decide⟩) (S.j ⟨2, by decide⟩) := by
  refine ⟨counterexampleSystem, ?_, ?_⟩
  · intro hcov
    have huses : (counterexampleSystem.vStep
        ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
        ⟨0, Nat.zero_lt_succ 2⟩ Nat.zero_lt_one rfl).usesCells := by
      dsimp [counterexampleSystem, OuterVStep.usesCells]
    exact hcov ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ⟨0, Nat.zero_lt_succ 2⟩
      Nat.zero_lt_one rfl huses
  · rintro ⟨f, _⟩
    have f' : Fin 1 → Fin 0 := f
    exact Fin.elim0 (f' ⟨0, Nat.zero_lt_one⟩)

/-! ### Main Theorem Proof -/

theorem OMA.solution : type_of% @OMA.S_mo_311789.main :=
  ⟨factorization_main, counterexample_main⟩
