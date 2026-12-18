import OMAStatements.S_mo_172710

open OMA.S_mo_172710

/-!
# Proof of MathOverflow 172710: Preservation of Čech-Nerve Colimits in Categories of Fibrant Objects

All helper definitions and lemmas are `private` and proved constructively without
`Classical.choice`.
-/

/-! ### Part 1: Ken Brown's Factorization Lemma -/

private lemma prod_snd_fib (C : CFO) (X Y : C.cat.Obj) :
    C.F (C.prod X Y).snd := by
  let pb := C.pb (C.toTerm X) (C.toTerm Y) (C.toTerm_fib X)
  let pr := C.prod X Y
  let toPb : C.cat.Hom pr.P pb.P :=
    pb.lift pr.fst pr.snd ((C.toTerm_uniq _).trans (C.toTerm_uniq _).symm)
  let fromPb : C.cat.Hom pb.P pr.P := pr.pair pb.fst pb.snd
  have hIso : IsIso C.cat toPb := by
    refine ⟨fromPb, ?_, ?_⟩
    · apply pr.uniq
      · rw [← C.cat.assoc, pr.fst_pair, pb.fst_lift, C.cat.comp_id]
      · rw [← C.cat.assoc, pr.snd_pair, pb.snd_lift, C.cat.comp_id]
    · apply pb.uniq
      · rw [← C.cat.assoc, pb.fst_lift, pr.fst_pair, C.cat.comp_id]
      · rw [← C.cat.assoc, pb.snd_lift, pr.snd_pair, C.cat.comp_id]
  have heq : pr.snd = C.cat.comp pb.snd toPb := (pb.snd_lift _ _ _).symm
  rw [heq]
  exact C.F_comp (C.F_pb (C.toTerm X) (C.toTerm Y) (C.toTerm_fib X)) (C.iso_F toPb hIso)

private lemma prod_fst_fib (C : CFO) (X Y : C.cat.Obj) :
    C.F (C.prod X Y).fst := by
  let prXY := C.prod X Y
  let prYX := C.prod Y X
  let swap : C.cat.Hom prXY.P prYX.P := prYX.pair prXY.snd prXY.fst
  let swapInv : C.cat.Hom prYX.P prXY.P := prXY.pair prYX.snd prYX.fst
  have hIso : IsIso C.cat swap := by
    refine ⟨swapInv, ?_, ?_⟩
    · apply prXY.uniq
      · rw [← C.cat.assoc, prXY.fst_pair, prYX.snd_pair, C.cat.comp_id]
      · rw [← C.cat.assoc, prXY.snd_pair, prYX.fst_pair, C.cat.comp_id]
    · apply prYX.uniq
      · rw [← C.cat.assoc, prYX.fst_pair, prXY.snd_pair, C.cat.comp_id]
      · rw [← C.cat.assoc, prYX.snd_pair, prXY.fst_pair, C.cat.comp_id]
  have heq : prXY.fst = C.cat.comp prYX.snd swap := (prYX.snd_pair _ _).symm
  rw [heq]
  exact C.F_comp (prod_snd_fib C Y X) (C.iso_F swap hIso)

private lemma brown_factorization (C : CFO) {A B : C.cat.Obj} (u : C.cat.Hom A B) :
    ∃ (P : C.cat.Obj) (i : C.cat.Hom A P) (r : C.cat.Hom P A) (p : C.cat.Hom P B),
      C.cat.comp p i = u ∧
      C.cat.comp r i = C.cat.id A ∧
      C.F r ∧ C.W r ∧ C.W i ∧ C.F p ∧
      (C.W u → C.W p) := by
  let prBB := C.prod B B
  let prAB := C.prod A B
  let d0 : C.cat.Hom (C.pathObj B) B := C.cat.comp prBB.fst (C.pathEv B)
  let d1 : C.cat.Hom (C.pathObj B) B := C.cat.comp prBB.snd (C.pathEv B)
  have hd0_F : C.F d0 := C.F_comp (prod_fst_fib C B B) (C.pathEv_F B)
  have hd0_s : C.cat.comp d0 (C.pathConst B) = C.cat.id B := by
    dsimp only [d0]
    rw [C.cat.assoc, C.pathEv_const B, prBB.fst_pair]
  have hd1_s : C.cat.comp d1 (C.pathConst B) = C.cat.id B := by
    dsimp only [d1]
    rw [C.cat.assoc, C.pathEv_const B, prBB.snd_pair]
  have hd0_W : C.W d0 :=
    C.W_of_comp_right (hd0_s.symm ▸ C.W_id B) (C.pathConst_W B)
  let pb := C.pb d0 u hd0_F
  let r : C.cat.Hom pb.P A := pb.snd
  have hr_F : C.F r := C.F_pb d0 u hd0_F
  have hr_W : C.W r := C.AF_pb d0 u hd0_F hd0_W
  have hi_comm : C.cat.comp d0 (C.cat.comp (C.pathConst B) u) = C.cat.comp u (C.cat.id A) := by
    rw [← C.cat.assoc, hd0_s, C.cat.id_comp, C.cat.comp_id]
  let i : C.cat.Hom A pb.P := pb.lift (C.cat.comp (C.pathConst B) u) (C.cat.id A) hi_comm
  have hri : C.cat.comp r i = C.cat.id A := pb.snd_lift _ _ _
  have hi_W : C.W i := C.W_of_comp_left (hri.symm ▸ C.W_id A) hr_W
  let p : C.cat.Hom pb.P B := C.cat.comp d1 pb.fst
  have hpi : C.cat.comp p i = u := by
    dsimp only [p, i]
    rw [C.cat.assoc, pb.fst_lift, ← C.cat.assoc, hd1_s, C.cat.id_comp]
  let uId : C.cat.Hom prAB.P prBB.P := prBB.pair (C.cat.comp u prAB.fst) prAB.snd
  let pb2 := C.pb (C.pathEv B) uId (C.pathEv_F B)
  have hto_comm : C.cat.comp (C.pathEv B) pb.fst =
      C.cat.comp uId (prAB.pair pb.snd p) := by
    apply prBB.uniq
    · rw [← C.cat.assoc, ← C.cat.assoc, prBB.fst_pair, C.cat.assoc u prAB.fst, prAB.fst_pair]
      exact pb.comm
    · rw [← C.cat.assoc, ← C.cat.assoc, prBB.snd_pair, prAB.snd_pair]
  let toPb2 : C.cat.Hom pb.P pb2.P := pb2.lift pb.fst (prAB.pair pb.snd p) hto_comm
  have hfrom_comm : C.cat.comp d0 pb2.fst = C.cat.comp u (C.cat.comp prAB.fst pb2.snd) := by
    dsimp only [d0]
    rw [C.cat.assoc, pb2.comm, ← C.cat.assoc, prBB.fst_pair, C.cat.assoc]
  let fromPb2 : C.cat.Hom pb2.P pb.P := pb.lift pb2.fst (C.cat.comp prAB.fst pb2.snd) hfrom_comm
  have hto_iso : IsIso C.cat toPb2 := by
    refine ⟨fromPb2, ?_, ?_⟩
    · apply pb.uniq
      · rw [← C.cat.assoc, pb.fst_lift, pb2.fst_lift, C.cat.comp_id]
      · rw [← C.cat.assoc, pb.snd_lift, C.cat.assoc, pb2.snd_lift, prAB.fst_pair, C.cat.comp_id]
    · apply pb2.uniq
      · rw [← C.cat.assoc, pb2.fst_lift, pb.fst_lift, C.cat.comp_id]
      · rw [← C.cat.assoc, pb2.snd_lift]
        apply prAB.uniq
        · rw [← C.cat.assoc, prAB.fst_pair, pb.snd_lift, C.cat.comp_id]
        · rw [← C.cat.assoc, prAB.snd_pair]
          dsimp only [p, d1]
          rw [C.cat.assoc, C.cat.assoc, pb.fst_lift, pb2.comm,
              ← C.cat.assoc, prBB.snd_pair, C.cat.comp_id]
  have hp_eq : p = C.cat.comp prAB.snd (C.cat.comp pb2.snd toPb2) := by
    rw [pb2.snd_lift, prAB.snd_pair]
  have hp_F : C.F p := by
    rw [hp_eq]
    exact C.F_comp (prod_snd_fib C A B)
      (C.F_comp (C.F_pb (C.pathEv B) uId (C.pathEv_F B)) (C.iso_F toPb2 hto_iso))
  refine ⟨pb.P, i, r, p, hpi, hri, hr_F, hr_W, hi_W, hp_F, ?_⟩
  intro hu
  exact C.W_of_comp_right (hpi.symm ▸ hu) hi_W

/-! ### Part 2: Strict Simplicial Identities for the Čech Nerve `Č_•(f)` -/

private def cechFst (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) (n : Nat) :
    C.cat.Hom (cechObj C hf (n + 1)) (cechObj C hf 0) :=
  (C.pb f (cechAug C hf n) hf).fst

private def cechSnd (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) (n : Nat) :
    C.cat.Hom (cechObj C hf (n + 1)) (cechObj C hf n) :=
  (C.pb f (cechAug C hf n) hf).snd

private lemma cechUniq (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n : Nat) {W : C.cat.Obj} {h₁ h₂ : C.cat.Hom W (cechObj C hf (n + 1))}
    (h1 : C.cat.comp (cechFst C hf n) h₁ = C.cat.comp (cechFst C hf n) h₂)
    (h2 : C.cat.comp (cechSnd C hf n) h₁ = C.cat.comp (cechSnd C hf n) h₂) : h₁ = h₂ :=
  (C.pb f (cechAug C hf n) hf).uniq h1 h2

private lemma cechFace_zero (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n : Nat) (h : 0 ≤ n + 1) :
    cechFace C hf n 0 h = cechSnd C hf n := by
  cases n <;> rfl

private lemma cechFace_zero_one (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (h : 1 ≤ 1) :
    cechFace C hf 0 1 h = cechFst C hf 0 :=
  rfl

private lemma cechFace_succ_fst (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n i : Nat) (hi : i + 1 ≤ n + 2) :
    C.cat.comp (cechFst C hf n) (cechFace C hf (n + 1) (i + 1) hi) = cechFst C hf (n + 1) := by
  unfold cechFst cechFace
  rw [cechFacePack]
  exact (C.pb f (cechAug C hf n) hf).fst_lift _ _ _

private lemma cechFace_succ_snd (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n i : Nat) (hi : i + 1 ≤ n + 2) :
    C.cat.comp (cechSnd C hf n) (cechFace C hf (n + 1) (i + 1) hi) =
    C.cat.comp (cechFace C hf n i (Nat.le_of_succ_le_succ hi)) (cechSnd C hf (n + 1)) := by
  unfold cechSnd cechFace
  rw [cechFacePack]
  exact (C.pb f (cechAug C hf n) hf).snd_lift _ _ _

private lemma cechDegen_base_fst (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (h : 0 ≤ 0) :
    C.cat.comp (cechFst C hf 0) (cechDegen C hf 0 0 h) = C.cat.id (cechObj C hf 0) :=
  (C.pb f f hf).fst_lift _ _ _

private lemma cechDegen_base_snd (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (h : 0 ≤ 0) :
    C.cat.comp (cechSnd C hf 0) (cechDegen C hf 0 0 h) = C.cat.id (cechObj C hf 0) :=
  (C.pb f f hf).snd_lift _ _ _

private lemma cechDegen_zero_fst (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n : Nat) (h : 0 ≤ n + 1) :
    C.cat.comp (cechFst C hf (n + 1)) (cechDegen C hf (n + 1) 0 h) = cechFst C hf n :=
  (C.pb f (cechAug C hf (n + 1)) hf).fst_lift _ _ _

private lemma cechDegen_zero_snd (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n : Nat) (h : 0 ≤ n + 1) :
    C.cat.comp (cechSnd C hf (n + 1)) (cechDegen C hf (n + 1) 0 h) =
    C.cat.id (cechObj C hf (n + 1)) :=
  (C.pb f (cechAug C hf (n + 1)) hf).snd_lift _ _ _

private lemma cechDegen_succ_fst (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n j : Nat) (hj : j + 1 ≤ n + 1) :
    C.cat.comp (cechFst C hf (n + 1)) (cechDegen C hf (n + 1) (j + 1) hj) = cechFst C hf n :=
  (C.pb f (cechAug C hf (n + 1)) hf).fst_lift _ _ _

private lemma cechDegen_succ_snd (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n j : Nat) (hj : j + 1 ≤ n + 1) :
    C.cat.comp (cechSnd C hf (n + 1)) (cechDegen C hf (n + 1) (j + 1) hj) =
    C.cat.comp (cechDegen C hf n j (Nat.le_of_succ_le_succ hj)) (cechSnd C hf n) :=
  (C.pb f (cechAug C hf (n + 1)) hf).snd_lift _ _ _

private lemma cechFace_comp (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    ∀ (n i j : Nat) (hj : j ≤ n + 1) (hij : i ≤ j),
      C.cat.comp (cechFace C hf n i (Nat.le_trans hij hj))
        (cechFace C hf (n + 1) (j + 1) (Nat.succ_le_succ hj)) =
      C.cat.comp (cechFace C hf n j hj)
        (cechFace C hf (n + 1) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_succ _)))
  | n, 0, j, _, _ => by
      rw [cechFace_zero C hf n, cechFace_zero C hf (n + 1), cechFace_succ_snd C hf n j]
  | 0, 1, 0, _, hij => False.elim (Nat.not_succ_le_zero _ hij)
  | 0, 1, 1, _, _ => by
      rw [cechFace_zero_one C hf, cechFace_succ_fst C hf 0 1, cechFace_succ_fst C hf 0 0]
  | 0, _ + 2, _, hj, hij =>
      False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_trans hij hj)))
  | 0, 1, _ + 2, hj, _ => False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hj))
  | _ + 1, _ + 1, 0, _, hij => False.elim (Nat.not_succ_le_zero _ hij)
  | n + 1, i + 1, j + 1, hj, hij => by
      apply cechUniq C hf n
      · rw [← C.cat.assoc, cechFace_succ_fst C hf n i, cechFace_succ_fst C hf (n + 1) (j + 1),
            ← C.cat.assoc, cechFace_succ_fst C hf n j, cechFace_succ_fst C hf (n + 1) i]
      · rw [← C.cat.assoc, cechFace_succ_snd C hf n i, C.cat.assoc,
            cechFace_succ_snd C hf (n + 1) (j + 1), ← C.cat.assoc,
            cechFace_comp C hf n i j (Nat.le_of_succ_le_succ hj) (Nat.le_of_succ_le_succ hij),
            C.cat.assoc, ← cechFace_succ_snd C hf (n + 1) i, ← C.cat.assoc,
            ← cechFace_succ_snd C hf n j, C.cat.assoc]

private lemma cechDegen_comp (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    ∀ (n i j : Nat) (hi : i ≤ n) (hj : j ≤ n), i ≤ j →
      C.cat.comp (cechDegen C hf (n + 1) i (Nat.le_trans hi (Nat.le_succ _)))
        (cechDegen C hf n j hj) =
      C.cat.comp (cechDegen C hf (n + 1) (j + 1) (Nat.succ_le_succ hj))
        (cechDegen C hf n i hi)
  | 0, 0, 0, _, _, _ => by
      apply cechUniq C hf 1
      · rw [← C.cat.assoc, cechDegen_zero_fst C hf 0, ← C.cat.assoc, cechDegen_succ_fst C hf 0 0]
      · rw [← C.cat.assoc, cechDegen_zero_snd C hf 0, C.cat.id_comp,
            ← C.cat.assoc, cechDegen_succ_snd C hf 0 0, C.cat.assoc,
            cechDegen_base_snd C hf, C.cat.comp_id]
  | 0, 0, _ + 1, _, hj, _ => False.elim (Nat.not_succ_le_zero _ hj)
  | 0, _ + 1, _, hi, _, _ => False.elim (Nat.not_succ_le_zero _ hi)
  | n + 1, 0, 0, _, _, _ => by
      apply cechUniq C hf (n + 2)
      · rw [← C.cat.assoc, cechDegen_zero_fst C hf (n + 1), ← C.cat.assoc,
            cechDegen_succ_fst C hf (n + 1) 0]
      · rw [← C.cat.assoc, cechDegen_zero_snd C hf (n + 1), C.cat.id_comp,
            ← C.cat.assoc, cechDegen_succ_snd C hf (n + 1) 0, C.cat.assoc,
            cechDegen_zero_snd C hf n, C.cat.comp_id]
  | n + 1, 0, j + 1, _, _, _ => by
      apply cechUniq C hf (n + 2)
      · rw [← C.cat.assoc, cechDegen_zero_fst C hf (n + 1), cechDegen_succ_fst C hf n j,
            ← C.cat.assoc, cechDegen_succ_fst C hf (n + 1) (j + 1), cechDegen_zero_fst C hf n]
      · rw [← C.cat.assoc, cechDegen_zero_snd C hf (n + 1), C.cat.id_comp,
            ← C.cat.assoc, cechDegen_succ_snd C hf (n + 1) (j + 1), C.cat.assoc,
            cechDegen_zero_snd C hf n, C.cat.comp_id]
  | _ + 1, _ + 1, 0, _, _, hij => False.elim (Nat.not_succ_le_zero _ hij)
  | n + 1, i + 1, j + 1, hi, hj, hij => by
      apply cechUniq C hf (n + 2)
      · rw [← C.cat.assoc, cechDegen_succ_fst C hf (n + 1) i, cechDegen_succ_fst C hf n j,
            ← C.cat.assoc, cechDegen_succ_fst C hf (n + 1) (j + 1), cechDegen_succ_fst C hf n i]
      · rw [← C.cat.assoc, cechDegen_succ_snd C hf (n + 1) i, C.cat.assoc,
            cechDegen_succ_snd C hf n j, ← C.cat.assoc,
            cechDegen_comp C hf n i j (Nat.le_of_succ_le_succ hi)
              (Nat.le_of_succ_le_succ hj) (Nat.le_of_succ_le_succ hij),
            C.cat.assoc, ← cechDegen_succ_snd C hf n i, ← C.cat.assoc,
            ← cechDegen_succ_snd C hf (n + 1) (j + 1), C.cat.assoc]

private lemma cechFace_degen_lt (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    ∀ (n i j : Nat) (hj : j ≤ n) (hij : i ≤ j),
      C.cat.comp (cechFace C hf (n + 1) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))))
        (cechDegen C hf (n + 1) (j + 1) (Nat.succ_le_succ hj)) =
      C.cat.comp (cechDegen C hf n j hj)
        (cechFace C hf n i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_succ _)))
  | n, 0, j, _, _ => by
      rw [cechFace_zero C hf (n + 1), cechFace_zero C hf n, cechDegen_succ_snd C hf n j]
  | 0, _ + 1, 0, _, hij => False.elim (Nat.not_succ_le_zero _ hij)
  | 0, _, _ + 1, hj, _ => False.elim (Nat.not_succ_le_zero _ hj)
  | _ + 1, _ + 1, 0, _, hij => False.elim (Nat.not_succ_le_zero _ hij)
  | n + 1, i + 1, j + 1, hj, hij => by
      apply cechUniq C hf (n + 1)
      · rw [← C.cat.assoc, cechFace_succ_fst C hf (n + 1) i,
            cechDegen_succ_fst C hf (n + 1) (j + 1),
            ← C.cat.assoc, cechDegen_succ_fst C hf n j, cechFace_succ_fst C hf n i]
      · rw [← C.cat.assoc, cechFace_succ_snd C hf (n + 1) i, C.cat.assoc,
            cechDegen_succ_snd C hf (n + 1) (j + 1), ← C.cat.assoc,
            cechFace_degen_lt C hf n i j (Nat.le_of_succ_le_succ hj) (Nat.le_of_succ_le_succ hij),
            C.cat.assoc, ← cechFace_succ_snd C hf n i, ← C.cat.assoc,
            ← cechDegen_succ_snd C hf n j, C.cat.assoc]

private lemma cechFace_degen_id (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    ∀ (n j : Nat) (hj : j ≤ n),
      C.cat.comp (cechFace C hf n j (Nat.le_trans hj (Nat.le_succ _)))
        (cechDegen C hf n j hj) = C.cat.id (cechObj C hf n) ∧
      C.cat.comp (cechFace C hf n (j + 1) (Nat.succ_le_succ hj))
        (cechDegen C hf n j hj) = C.cat.id (cechObj C hf n)
  | 0, 0, _ => by
      constructor
      · rw [cechFace_zero C hf 0, cechDegen_base_snd C hf]
      · rw [cechFace_zero_one C hf, cechDegen_base_fst C hf]
  | 0, _ + 1, hj => False.elim (Nat.not_succ_le_zero _ hj)
  | n + 1, 0, _ => by
      constructor
      · rw [cechFace_zero C hf (n + 1), cechDegen_zero_snd C hf n]
      · apply cechUniq C hf n
        · rw [← C.cat.assoc, cechFace_succ_fst C hf n 0, cechDegen_zero_fst C hf n, C.cat.comp_id]
        · rw [← C.cat.assoc, cechFace_succ_snd C hf n 0, C.cat.assoc,
              cechDegen_zero_snd C hf n, C.cat.comp_id, cechFace_zero C hf n, C.cat.comp_id]
  | n + 1, j + 1, hj => by
      have ih := cechFace_degen_id C hf n j (Nat.le_of_succ_le_succ hj)
      constructor
      · apply cechUniq C hf n
        · rw [← C.cat.assoc, cechFace_succ_fst C hf n j, cechDegen_succ_fst C hf n j, C.cat.comp_id]
        · rw [← C.cat.assoc, cechFace_succ_snd C hf n j, C.cat.assoc,
              cechDegen_succ_snd C hf n j, ← C.cat.assoc, ih.1, C.cat.id_comp, C.cat.comp_id]
      · apply cechUniq C hf n
        · rw [← C.cat.assoc, cechFace_succ_fst C hf n (j + 1), cechDegen_succ_fst C hf n j,
              C.cat.comp_id]
        · rw [← C.cat.assoc, cechFace_succ_snd C hf n (j + 1), C.cat.assoc,
              cechDegen_succ_snd C hf n j, ← C.cat.assoc, ih.2, C.cat.id_comp, C.cat.comp_id]

private lemma cechFace_degen_gt (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    ∀ (n i j : Nat) (hi : i ≤ n + 1) (hj : j ≤ n), j < i →
      C.cat.comp (cechFace C hf (n + 1) (i + 1) (Nat.succ_le_succ hi))
        (cechDegen C hf (n + 1) j (Nat.le_trans hj (Nat.le_succ _))) =
      C.cat.comp (cechDegen C hf n j hj)
        (cechFace C hf n i hi)
  | _, 0, _, _, _, hij => False.elim (Nat.not_lt_zero _ hij)
  | 0, 1, 0, _, _, _ => by
      apply cechUniq C hf 0
      · rw [← C.cat.assoc, cechFace_succ_fst C hf 0 1, cechDegen_zero_fst C hf 0,
            ← C.cat.assoc, cechDegen_base_fst C hf, C.cat.id_comp, cechFace_zero_one C hf]
      · rw [← C.cat.assoc, cechFace_succ_snd C hf 0 1, C.cat.assoc, cechDegen_zero_snd C hf 0,
            C.cat.comp_id, ← C.cat.assoc, cechDegen_base_snd C hf, C.cat.id_comp]
  | 0, _ + 2, _, hi, _, _ => False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hi))
  | 0, _, _ + 1, _, hj, _ => False.elim (Nat.not_succ_le_zero _ hj)
  | n + 1, i + 1, 0, _, _, _ => by
      apply cechUniq C hf (n + 1)
      · rw [← C.cat.assoc, cechFace_succ_fst C hf (n + 1) (i + 1), cechDegen_zero_fst C hf (n + 1),
            ← C.cat.assoc, cechDegen_zero_fst C hf n, cechFace_succ_fst C hf n i]
      · rw [← C.cat.assoc, cechFace_succ_snd C hf (n + 1) (i + 1), C.cat.assoc,
            cechDegen_zero_snd C hf (n + 1), C.cat.comp_id,
            ← C.cat.assoc, cechDegen_zero_snd C hf n, C.cat.id_comp]
  | n + 1, i + 1, j + 1, hi, hj, hij => by
      apply cechUniq C hf (n + 1)
      · rw [← C.cat.assoc, cechFace_succ_fst C hf (n + 1) (i + 1),
            cechDegen_succ_fst C hf (n + 1) j,
            ← C.cat.assoc, cechDegen_succ_fst C hf n j, cechFace_succ_fst C hf n i]
      · rw [← C.cat.assoc, cechFace_succ_snd C hf (n + 1) (i + 1), C.cat.assoc,
            cechDegen_succ_snd C hf (n + 1) j, ← C.cat.assoc,
            cechFace_degen_gt C hf n i j (Nat.le_of_succ_le_succ hi)
              (Nat.le_of_succ_le_succ hj) (Nat.lt_of_succ_lt_succ hij),
            C.cat.assoc, ← cechFace_succ_snd C hf n i, ← C.cat.assoc,
            ← cechDegen_succ_snd C hf n j, C.cat.assoc]

/-! ### Part 3: Preservation Conditions under Localization -/

private lemma cechAug_face (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n i : Nat) (hi : i ≤ n + 1) :
    C.cat.comp (cechAug C hf n) (cechFace C hf n i hi) = cechAug C hf (n + 1) :=
  (cechFacePack C hf n i hi).2

private lemma cechAug_degen (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n j : Nat) (hj : j ≤ n) :
    C.cat.comp (cechAug C hf (n + 1)) (cechDegen C hf n j hj) = cechAug C hf n :=
  (cechDegenPack C hf n j hj).2

private def cechExtraDegen (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (s : C.cat.Hom B U) (hs : C.cat.comp f s = C.cat.id B) (n : Nat) :
    C.cat.Hom (cechObj C hf n) (cechObj C hf (n + 1)) :=
  (C.pb f (cechAug C hf n) hf).lift
    (C.cat.comp s (cechAug C hf n))
    (C.cat.id (cechObj C hf n))
    (by rw [← C.cat.assoc, hs, C.cat.id_comp, C.cat.comp_id])

private lemma cechExtraDegen_fst (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (s : C.cat.Hom B U) (hs : C.cat.comp f s = C.cat.id B) (n : Nat) :
    C.cat.comp (cechFst C hf n) (cechExtraDegen C hf s hs n) = C.cat.comp s (cechAug C hf n) :=
  (C.pb f (cechAug C hf n) hf).fst_lift _ _ _

private lemma cechExtraDegen_snd (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (s : C.cat.Hom B U) (hs : C.cat.comp f s = C.cat.id B) (n : Nat) :
    C.cat.comp (cechSnd C hf n) (cechExtraDegen C hf s hs n) = C.cat.id (cechObj C hf n) :=
  (C.pb f (cechAug C hf n) hf).snd_lift _ _ _

private lemma split_cover_preserves (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (s : C.cat.Hom B U) (hs : C.cat.comp f s = C.cat.id B) :
    (∃ ext : ∀ n : Nat, C.cat.Hom (cechObj C hf n) (cechObj C hf (n + 1)),
      (∀ n : Nat, C.cat.comp (cechFace C hf n 0 (Nat.zero_le _)) (ext n) = C.cat.id (cechObj C hf n)) ∧
      (∀ (n i : Nat) (hi : i ≤ n + 1),
        C.cat.comp (cechFace C hf (n + 1) (i + 1) (Nat.succ_le_succ hi)) (ext (n + 1)) =
        C.cat.comp (ext n) (cechFace C hf n i hi))) ∧
    (∀ (D : Cat) (L : Functor C.cat D),
      IsAugSimpColimit D (fun n => L.obj (cechObj C hf n)) (L.obj B)
        (fun n => L.map (cechAug C hf n))
        (fun n i hi => L.map (cechFace C hf n i hi))) := by
  let ext := cechExtraDegen C hf s hs
  have hext0 : ∀ n : Nat, C.cat.comp (cechFace C hf n 0 (Nat.zero_le _)) (ext n) =
      C.cat.id (cechObj C hf n) := by
    intro n
    rw [cechFace_zero C hf n]
    exact cechExtraDegen_snd C hf s hs n
  have hext_shift : ∀ (n i : Nat) (hi : i ≤ n + 1),
      C.cat.comp (cechFace C hf (n + 1) (i + 1) (Nat.succ_le_succ hi)) (ext (n + 1)) =
      C.cat.comp (ext n) (cechFace C hf n i hi) := by
    intro n i hi
    apply cechUniq C hf n
    · rw [← C.cat.assoc, cechFace_succ_fst C hf n i, cechExtraDegen_fst C hf s hs (n + 1),
          ← C.cat.assoc, cechExtraDegen_fst C hf s hs n]
      exact ((C.cat.assoc s (cechAug C hf n) (cechFace C hf n i hi)).trans
        (congrArg (C.cat.comp s) (cechAug_face C hf n i hi))).symm
    · rw [← C.cat.assoc, cechFace_succ_snd C hf n i, C.cat.assoc,
          cechExtraDegen_snd C hf s hs (n + 1), C.cat.comp_id,
          ← C.cat.assoc, cechExtraDegen_snd C hf s hs n, C.cat.id_comp]
  refine ⟨⟨ext, hext0, hext_shift⟩, ?_⟩
  intro D L
  constructor
  · intro n i hi
    rw [← L.map_comp, cechAug_face C hf n i hi]
  · intro Z h hh
    let u : D.Hom (L.obj B) Z := D.comp (h 0) (L.map s)
    have hfac0 : D.comp u (L.map (cechAug C hf 0)) = h 0 := by
      have h1 : C.cat.comp s (cechAug C hf 0) =
          C.cat.comp (cechFace C hf 0 1 (Nat.le_refl _)) (ext 0) :=
        (cechExtraDegen_fst C hf s hs 0).symm
      have h2 : D.comp (L.map s) (L.map (cechAug C hf 0)) =
          D.comp (L.map (cechFace C hf 0 1 (Nat.le_refl _))) (L.map (ext 0)) :=
        (L.map_comp s (cechAug C hf 0)).symm.trans ((congrArg L.map h1).trans (L.map_comp _ _))
      calc D.comp u (L.map (cechAug C hf 0))
          = D.comp (h 0) (D.comp (L.map s) (L.map (cechAug C hf 0))) := D.assoc _ _ _
        _ = D.comp (h 0) (D.comp (L.map (cechFace C hf 0 1 (Nat.le_refl _))) (L.map (ext 0))) :=
            congrArg (D.comp (h 0)) h2
        _ = D.comp (D.comp (h 0) (L.map (cechFace C hf 0 1 (Nat.le_refl _)))) (L.map (ext 0)) :=
            (D.assoc _ _ _).symm
        _ = D.comp (h 1) (L.map (ext 0)) := congrArg (fun k => D.comp k (L.map (ext 0))) (hh 0 1 (Nat.le_refl _))
        _ = D.comp (D.comp (h 0) (L.map (cechFace C hf 0 0 (Nat.zero_le _)))) (L.map (ext 0)) :=
            congrArg (fun k => D.comp k (L.map (ext 0))) (hh 0 0 (Nat.zero_le _)).symm
        _ = D.comp (h 0) (D.comp (L.map (cechFace C hf 0 0 (Nat.zero_le _))) (L.map (ext 0))) :=
            D.assoc _ _ _
        _ = D.comp (h 0) (L.map (C.cat.comp (cechFace C hf 0 0 (Nat.zero_le _)) (ext 0))) :=
            congrArg (D.comp (h 0)) (L.map_comp _ _).symm
        _ = D.comp (h 0) (L.map (C.cat.id (cechObj C hf 0))) := congrArg (fun k => D.comp (h 0) (L.map k)) (hext0 0)
        _ = D.comp (h 0) (D.id (L.obj (cechObj C hf 0))) := congrArg (D.comp (h 0)) (L.map_id _)
        _ = h 0 := D.comp_id _
    have hfac : ∀ n : Nat, D.comp u (L.map (cechAug C hf n)) = h n := by
      intro n
      induction n with
      | zero => exact hfac0
      | succ n ih =>
        rw [← cechAug_face C hf n 0 (Nat.zero_le _), L.map_comp, ← D.assoc, ih, hh n 0 (Nat.zero_le _)]
    refine ⟨u, hfac, ?_⟩
    intro u' hu'
    have h0 : D.comp u' (L.map f) = h 0 := hu' 0
    calc u' = D.comp u' (D.id (L.obj B)) := (D.comp_id _).symm
      _ = D.comp u' (L.map (C.cat.id B)) := congrArg (D.comp u') (L.map_id B).symm
      _ = D.comp u' (L.map (C.cat.comp f s)) := congrArg (fun k => D.comp u' (L.map k)) hs.symm
      _ = D.comp u' (D.comp (L.map f) (L.map s)) := congrArg (D.comp u') (L.map_comp f s)
      _ = D.comp (D.comp u' (L.map f)) (L.map s) := (D.assoc u' (L.map f) (L.map s)).symm
      _ = D.comp (h 0) (L.map s) := congrArg (fun k => D.comp k (L.map s)) h0

private lemma cechAug_W (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (hw : C.W f) : ∀ n : Nat, C.W (cechAug C hf n)
  | 0 => hw
  | n + 1 => C.W_comp (cechAug_W C hf hw n) (C.AF_pb f (cechAug C hf n) hf hw)

private lemma acyclic_cover_preserves (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (hw : C.W f) :
    (∀ n : Nat, C.W (cechAug C hf n)) ∧
    (∀ (n i : Nat) (hi : i ≤ n + 1), C.W (cechFace C hf n i hi)) ∧
    (∀ (n j : Nat) (hj : j ≤ n), C.W (cechDegen C hf n j hj)) ∧
    (∀ (D : Cat) (L : Functor C.cat D), InvertsW C L →
      IsAugSimpColimit D (fun n => L.obj (cechObj C hf n)) (L.obj B)
        (fun n => L.map (cechAug C hf n))
        (fun n i hi => L.map (cechFace C hf n i hi))) := by
  have haug : ∀ n : Nat, C.W (cechAug C hf n) := cechAug_W C hf hw
  have hface : ∀ (n i : Nat) (hi : i ≤ n + 1), C.W (cechFace C hf n i hi) := fun n i hi =>
    C.W_of_comp_left ((cechAug_face C hf n i hi).symm ▸ haug (n + 1)) (haug n)
  have hdegen : ∀ (n j : Nat) (hj : j ≤ n), C.W (cechDegen C hf n j hj) := fun n j hj =>
    C.W_of_comp_left ((cechAug_degen C hf n j hj).symm ▸ haug n) (haug (n + 1))
  refine ⟨haug, hface, hdegen, ?_⟩
  intro D L hL
  constructor
  · intro n i hi
    rw [← L.map_comp, cechAug_face C hf n i hi]
  · intro Z h hh
    rcases hL f hw with ⟨finv, hlinv, hrinv⟩
    let u : D.Hom (L.obj B) Z := D.comp (h 0) finv
    have hfac0 : D.comp u (L.map (cechAug C hf 0)) = h 0 := by
      dsimp only [u]
      exact (D.assoc _ _ _).trans ((congrArg (D.comp (h 0)) hlinv).trans (D.comp_id _))
    have hfac : ∀ n : Nat, D.comp u (L.map (cechAug C hf n)) = h n := by
      intro n
      induction n with
      | zero => exact hfac0
      | succ n ih =>
        rw [← cechAug_face C hf n 0 (Nat.zero_le _), L.map_comp, ← D.assoc, ih, hh n 0 (Nat.zero_le _)]
    refine ⟨u, hfac, ?_⟩
    intro u' hu'
    have h0 : D.comp u' (L.map f) = h 0 := hu' 0
    calc u' = D.comp u' (D.id (L.obj B)) := (D.comp_id _).symm
      _ = D.comp u' (D.comp (L.map f) finv) := congrArg (D.comp u') hrinv.symm
      _ = D.comp (D.comp u' (L.map f)) finv := (D.assoc u' (L.map f) finv).symm
      _ = D.comp (h 0) finv := congrArg (fun k => D.comp k finv) h0

private lemma pbData_isPullback {C : Cat} {X Y Z : C.Obj} {f : C.Hom X Z} {g : C.Hom Y Z}
    (pb : PullbackData C f g) : IsPullback C f g pb.fst pb.snd :=
  ⟨pb.comm, fun _ u v h =>
    ⟨pb.lift u v h, pb.fst_lift u v h, pb.snd_lift u v h, fun _ h1 h2 =>
      pb.uniq (h1.trans (pb.fst_lift u v h).symm) (h2.trans (pb.snd_lift u v h).symm)⟩⟩

private lemma homotopy_split_cover_preserves (C : CFO) {U B B' : C.cat.Obj}
    {f : C.cat.Hom U B} (hf : C.F f)
    (w : C.cat.Hom B' B) (g : C.cat.Hom B' U)
    (hw : C.W w) (hfg : C.cat.comp f g = w)
    (D : Cat) (L : Functor C.cat D) (hL : InvertsW C L) (hPb : PreservesPullbacks L) :
    IsAugSimpColimit D (fun n => L.obj (cechObj C hf n)) (L.obj B)
      (fun n => L.map (cechAug C hf n))
      (fun n i hi => L.map (cechFace C hf n i hi)) := by
  rcases hL w hw with ⟨winv, _, hwr⟩
  let sD : D.Hom (L.obj B) (L.obj U) := D.comp (L.map g) winv
  have hfs : D.comp (L.map f) sD = D.id (L.obj B) := by
    dsimp only [sD]
    rw [← D.assoc, ← L.map_comp, hfg, hwr]
  have hpbD : IsPullback D (L.map f) (L.map f)
      (L.map (cechFace C hf 0 1 (Nat.le_refl _)))
      (L.map (cechFace C hf 0 0 (Nat.zero_le _))) :=
    hPb f f (C.pb f f hf).fst (C.pb f f hf).snd (pbData_isPullback (C.pb f f hf))
  constructor
  · intro n i hi
    rw [← L.map_comp, cechAug_face C hf n i hi]
  · intro Z h hh
    let u : D.Hom (L.obj B) Z := D.comp (h 0) sD
    have hfac0 : D.comp u (L.map (cechAug C hf 0)) = h 0 := by
      have hcomm : D.comp (L.map f) (D.comp sD (L.map f)) = D.comp (L.map f) (D.id (L.obj U)) := by
        rw [← D.assoc, hfs, D.id_comp, D.comp_id]
      rcases hpbD.2 (L.obj U) (D.comp sD (L.map f)) (D.id (L.obj U)) hcomm with ⟨t, ht1, ht0, _⟩
      let h0U : D.Hom (L.obj U) Z := h 0
      calc D.comp (D.comp h0U sD) (L.map f)
          = D.comp h0U (D.comp sD (L.map f)) := D.assoc h0U sD (L.map f)
        _ = D.comp h0U (D.comp (L.map (cechFace C hf 0 1 (Nat.le_refl _))) t) :=
            congrArg (D.comp h0U) ht1.symm
        _ = D.comp (D.comp h0U (L.map (cechFace C hf 0 1 (Nat.le_refl _)))) t :=
            (D.assoc _ _ _).symm
        _ = D.comp (h 1) t := congrArg (fun k => D.comp k t) (hh 0 1 (Nat.le_refl _))
        _ = D.comp (D.comp h0U (L.map (cechFace C hf 0 0 (Nat.zero_le _)))) t :=
            congrArg (fun k => D.comp k t) (hh 0 0 (Nat.zero_le _)).symm
        _ = D.comp h0U (D.comp (L.map (cechFace C hf 0 0 (Nat.zero_le _))) t) :=
            D.assoc _ _ _
        _ = D.comp h0U (D.id (L.obj U)) := congrArg (D.comp h0U) ht0
        _ = h0U := D.comp_id h0U
    have hfac : ∀ n : Nat, D.comp u (L.map (cechAug C hf n)) = h n := by
      intro n
      induction n with
      | zero => exact hfac0
      | succ n ih =>
        rw [← cechAug_face C hf n 0 (Nat.zero_le _), L.map_comp, ← D.assoc, ih, hh n 0 (Nat.zero_le _)]
    refine ⟨u, hfac, ?_⟩
    intro u' hu'
    have h0 : D.comp u' (L.map f) = h 0 := hu' 0
    calc u' = D.comp u' (D.id (L.obj B)) := (D.comp_id _).symm
      _ = D.comp u' (D.comp (L.map f) sD) := congrArg (D.comp u') hfs.symm
      _ = D.comp (D.comp u' (L.map f)) sD := (D.assoc u' (L.map f) sD).symm
      _ = D.comp (h 0) sD := congrArg (fun k => D.comp k sD) h0

/-! ### Part 4: Sharpness Counterexample via `ℤ/2`-Sets and Fixed Points -/

private structure Z2Obj where
  carrier : Type 0
  inv : carrier → carrier
  inv_inv : ∀ x, inv (inv x) = x

private structure Z2Hom (X Y : Z2Obj) where
  toFun : X.carrier → Y.carrier
  map_inv : ∀ x, toFun (X.inv x) = Y.inv (toFun x)

private lemma Z2Hom.ext {X Y : Z2Obj} {f g : Z2Hom X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have hfg : f = g := funext h
      subst hfg
      rfl

private def Z2Cat : Cat where
  Obj := Z2Obj
  Hom := Z2Hom
  id := fun _ => ⟨fun x => x, fun _ => rfl⟩
  comp := fun g f => ⟨fun x => g.toFun (f.toFun x), fun x => by rw [f.map_inv, g.map_inv]⟩
  id_comp := fun _ => Z2Hom.ext (fun _ => rfl)
  comp_id := fun _ => Z2Hom.ext (fun _ => rfl)
  assoc := fun _ _ _ => Z2Hom.ext (fun _ => rfl)

private def Z2Unit : Z2Obj where
  carrier := PUnit
  inv := fun x => x
  inv_inv := fun _ => rfl

private def Z2Bool : Z2Obj where
  carrier := Bool
  inv := Bool.not
  inv_inv := Bool.not_not

private def Z2Prod (X Y : Z2Obj) : ProdData Z2Cat X Y where
  P := ⟨X.carrier × Y.carrier, fun p => (X.inv p.1, Y.inv p.2),
    fun p => by
      cases p with
      | mk a b => exact Prod.ext (X.inv_inv a) (Y.inv_inv b)⟩
  fst := ⟨Prod.fst, fun _ => rfl⟩
  snd := ⟨Prod.snd, fun _ => rfl⟩
  pair := fun u v => ⟨fun w => (u.toFun w, v.toFun w), fun w =>
    Prod.ext (u.map_inv w) (v.map_inv w)⟩
  fst_pair := fun _ _ => Z2Hom.ext (fun _ => rfl)
  snd_pair := fun _ _ => Z2Hom.ext (fun _ => rfl)
  uniq := fun h1 h2 => Z2Hom.ext (fun w =>
    Prod.ext (congrArg (fun k => k.toFun w) h1) (congrArg (fun k => k.toFun w) h2))

private def Z2Pb {X Y Z : Z2Obj} (f : Z2Hom X Z) (g : Z2Hom Y Z) : PullbackData Z2Cat f g where
  P :=
    { carrier := { p : X.carrier × Y.carrier // f.toFun p.1 = g.toFun p.2 }
      inv := fun q => ⟨(X.inv q.1.1, Y.inv q.1.2), by rw [f.map_inv, g.map_inv, q.2]⟩
      inv_inv := fun q => by
        cases q with
        | mk p hp =>
          cases p with
          | mk a b =>
            apply Subtype.ext
            exact Prod.ext (X.inv_inv a) (Y.inv_inv b) }
  fst := ⟨fun q => q.1.1, fun _ => rfl⟩
  snd := ⟨fun q => q.1.2, fun _ => rfl⟩
  comm := Z2Hom.ext (fun q => q.2)
  lift := fun u v h =>
    ⟨fun w => ⟨(u.toFun w, v.toFun w), congrArg (fun k => k.toFun w) h⟩,
     fun w => by
       apply Subtype.ext
       exact Prod.ext (u.map_inv w) (v.map_inv w)⟩
  fst_lift := fun _ _ _ => Z2Hom.ext (fun _ => rfl)
  snd_lift := fun _ _ _ => Z2Hom.ext (fun _ => rfl)
  uniq := fun h1 h2 => Z2Hom.ext (fun w => by
    apply Subtype.ext
    exact Prod.ext (congrArg (fun k => k.toFun w) h1) (congrArg (fun k => k.toFun w) h2))

private def Z2CFO : CFO where
  cat := Z2Cat
  W := fun f => IsIso Z2Cat f
  F := fun _ => True
  term := Z2Unit
  toTerm := fun _ => ⟨fun _ => PUnit.unit, fun _ => rfl⟩
  toTerm_uniq := fun _ => Z2Hom.ext (fun _ => rfl)
  toTerm_fib := fun _ => trivial
  prod := Z2Prod
  iso_W := fun _ h => h
  iso_F := fun _ _ => trivial
  W_id := fun X => ⟨Z2Cat.id X, Z2Cat.id_comp _, Z2Cat.id_comp _⟩
  W_comp := fun {X Y Z g f} ⟨gi, hgi1, hgi2⟩ ⟨fi, hfi1, hfi2⟩ =>
    ⟨Z2Cat.comp fi gi,
     by rw [Z2Cat.assoc, ← Z2Cat.assoc gi g f, hgi1, Z2Cat.id_comp, hfi1],
     by rw [Z2Cat.assoc, ← Z2Cat.assoc f fi gi, hfi2, Z2Cat.id_comp, hgi2]⟩
  W_of_comp_left := fun {X Y Z g f} ⟨hi, h1, h2⟩ ⟨gi, hg1, hg2⟩ =>
    ⟨Z2Cat.comp hi g,
     by rw [Z2Cat.assoc]; exact h1,
     by
       have hf : Z2Cat.comp f (Z2Cat.comp hi g) =
           Z2Cat.comp gi (Z2Cat.comp (Z2Cat.comp g f) (Z2Cat.comp hi g)) := by
         rw [← Z2Cat.assoc gi, ← Z2Cat.assoc gi g f, hg1, Z2Cat.id_comp]
       rw [hf, ← Z2Cat.assoc (Z2Cat.comp g f) hi g, h2, Z2Cat.id_comp, hg1]⟩
  W_of_comp_right := fun {X Y Z g f} ⟨hi, h1, h2⟩ ⟨fi, hf1, hf2⟩ =>
    ⟨Z2Cat.comp f hi,
     by
       have hg : Z2Cat.comp (Z2Cat.comp f hi) g =
           Z2Cat.comp (Z2Cat.comp (Z2Cat.comp f hi) (Z2Cat.comp g f)) fi := by
         rw [Z2Cat.assoc (Z2Cat.comp f hi) (Z2Cat.comp g f) fi, Z2Cat.assoc g f fi, hf2, Z2Cat.comp_id]
       rw [hg, Z2Cat.assoc f hi (Z2Cat.comp g f), h1, Z2Cat.comp_id, hf2],
     by rw [← Z2Cat.assoc]; exact h2⟩
  F_id := fun _ => trivial
  F_comp := fun _ _ => trivial
  pb := fun f g _ => Z2Pb f g
  F_pb := fun _ _ _ => trivial
  AF_pb := fun f g _ ⟨finv, hfl, hfr⟩ => by
    let pb := Z2Pb f g
    have hcomm : Z2Cat.comp f (Z2Cat.comp finv g) = Z2Cat.comp g (Z2Cat.id _) := by
      rw [← Z2Cat.assoc, hfr, Z2Cat.id_comp, Z2Cat.comp_id]
    let invMap : Z2Hom _ pb.P := pb.lift (Z2Cat.comp finv g) (Z2Cat.id _) hcomm
    refine ⟨invMap, ?_, pb.snd_lift _ _ _⟩
    apply pb.uniq
    · rw [← Z2Cat.assoc, pb.fst_lift, Z2Cat.assoc, ← pb.comm, ← Z2Cat.assoc, hfl, Z2Cat.id_comp,
          Z2Cat.comp_id]
    · rw [← Z2Cat.assoc, pb.snd_lift, Z2Cat.id_comp, Z2Cat.comp_id]
  pathObj := fun X => X
  pathConst := fun X => Z2Cat.id X
  pathEv := fun X => (Z2Prod X X).pair (Z2Cat.id X) (Z2Cat.id X)
  pathConst_W := fun X => ⟨Z2Cat.id X, Z2Cat.id_comp _, Z2Cat.id_comp _⟩
  pathEv_F := fun _ => trivial
  pathEv_const := fun X => Z2Cat.comp_id _

private def SetCat : Cat where
  Obj := Type 0
  Hom := fun X Y => X → Y
  id := fun _ x => x
  comp := fun g f x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

private def fixedFunctor : Functor Z2Cat SetCat where
  obj := fun X => { x : X.carrier // X.inv x = x }
  map := fun f x => ⟨f.toFun x.1, by rw [← f.map_inv, x.2]⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private lemma fixedFunctor_invertsW : InvertsW Z2CFO fixedFunctor := by
  intro X Y w ⟨winv, h1, h2⟩
  refine ⟨fixedFunctor.map winv, ?_, ?_⟩
  · exact (fixedFunctor.map_comp winv w).symm.trans ((congrArg fixedFunctor.map h1).trans (fixedFunctor.map_id X))
  · exact (fixedFunctor.map_comp w winv).symm.trans ((congrArg fixedFunctor.map h2).trans (fixedFunctor.map_id Y))

private lemma fixedFunctor_preservesPullbacks : PreservesPullbacks fixedFunctor := by
  intro P X Y Z f g fst snd hpb
  constructor
  · funext x
    apply Subtype.ext
    exact congrArg (fun k => k.toFun x.1) hpb.1
  · intro S u v huv
    let St : Z2Obj := ⟨S, fun s => s, fun _ => rfl⟩
    let uZ : Z2Hom St X := ⟨fun s => (u s).1, fun s => (u s).2.symm⟩
    let vZ : Z2Hom St Y := ⟨fun s => (v s).1, fun s => (v s).2.symm⟩
    have huvZ : Z2Cat.comp f uZ = Z2Cat.comp g vZ :=
      Z2Hom.ext (fun s => congrArg Subtype.val (congrFun huv s))
    rcases hpb.2 St uZ vZ huvZ with ⟨hZ, h1Z, h2Z, huniqZ⟩
    let hS : S → fixedFunctor.obj P := fun s => ⟨hZ.toFun s, (hZ.map_inv s).symm⟩
    refine ⟨hS, ?_, ?_, ?_⟩
    · funext s
      apply Subtype.ext
      exact congrArg (fun k => k.toFun s) h1Z
    · funext s
      apply Subtype.ext
      exact congrArg (fun k => k.toFun s) h2Z
    · intro hS' h1S' h2S'
      let hZ' : Z2Hom St P := ⟨fun s => (hS' s).1, fun s => (hS' s).2.symm⟩
      have h1Z' : Z2Cat.comp fst hZ' = uZ :=
        Z2Hom.ext (fun s => congrArg Subtype.val (congrFun h1S' s))
      have h2Z' : Z2Cat.comp snd hZ' = vZ :=
        Z2Hom.ext (fun s => congrArg Subtype.val (congrFun h2S' s))
      have heqZ := huniqZ hZ' h1Z' h2Z'
      funext s
      apply Subtype.ext
      exact congrArg (fun k => k.toFun s) heqZ

private def z2Cover : Z2Hom Z2Bool Z2Unit :=
  ⟨fun _ => PUnit.unit, fun _ => rfl⟩

private lemma z2Cover_colimit :
    IsAugSimpColimit Z2Cat (cechObj Z2CFO (f := z2Cover) trivial) Z2Unit
      (cechAug Z2CFO (f := z2Cover) trivial)
      (cechFace Z2CFO (f := z2Cover) trivial) := by
  constructor
  · intro n i hi
    exact cechAug_face Z2CFO (f := z2Cover) trivial n i hi
  · intro Z h hh
    have h01 : (h 0).toFun true = (h 0).toFun false := by
      let pt : (cechObj Z2CFO (f := z2Cover) trivial 1).carrier := ⟨(true, false), rfl⟩
      have hd1 := congrArg (fun k => k.toFun pt) (hh 0 1 (Nat.le_refl _))
      have hd0 := congrArg (fun k => k.toFun pt) (hh 0 0 (Nat.zero_le _))
      exact hd1.trans hd0.symm
    have hconst : ∀ b : Bool, (h 0).toFun b = (h 0).toFun true := by
      intro b
      cases b with
      | true => rfl
      | false => exact h01.symm
    have hfix : Z.inv ((h 0).toFun true) = (h 0).toFun true := by
      rw [← (h 0).map_inv true]
      exact h01.symm
    let u : Z2Hom Z2Unit Z := ⟨fun _ => (h 0).toFun true, fun _ => hfix.symm⟩
    have hfac : ∀ n : Nat, Z2Cat.comp u (cechAug Z2CFO (f := z2Cover) trivial n) = h n := by
      intro n
      induction n with
      | zero => exact Z2Hom.ext (fun b => (hconst b).symm)
      | succ n ih =>
        have hstep : Z2Cat.comp u (cechAug Z2CFO (f := z2Cover) trivial (n + 1)) =
            Z2Cat.comp (Z2Cat.comp u (cechAug Z2CFO (f := z2Cover) trivial n))
              (cechFace Z2CFO (f := z2Cover) trivial n 0 (Nat.zero_le _)) := by
          rw [← cechAug_face Z2CFO (f := z2Cover) trivial n 0 (Nat.zero_le _)]
          rfl
        rw [hstep, ih, hh n 0 (Nat.zero_le _)]
    refine ⟨u, hfac, ?_⟩
    intro u' hu'
    apply Z2Hom.ext
    intro x
    cases x with
    | unit => exact congrArg (fun k => k.toFun true) (hu' 0)

private def z2Cover_no_fixed :
    ∀ n : Nat, fixedFunctor.obj (cechObj Z2CFO (f := z2Cover) trivial n) → PEmpty.{1}
  | 0, ⟨b, hb⟩ => by cases b <;> cases hb
  | n + 1, x =>
      z2Cover_no_fixed n
        (fixedFunctor.map (cechFace Z2CFO (f := z2Cover) trivial n 0 (Nat.zero_le _)) x)

private lemma z2Cover_not_preserved :
    ¬ IsAugSimpColimit SetCat
        (fun n => fixedFunctor.obj (cechObj Z2CFO (f := z2Cover) trivial n))
        (fixedFunctor.obj Z2Unit)
        (fun n => fixedFunctor.map (cechAug Z2CFO (f := z2Cover) trivial n))
        (fun n i hi => fixedFunctor.map (cechFace Z2CFO (f := z2Cover) trivial n i hi)) := by
  intro hcolim
  have hcocone : ∀ (n i : Nat) (hi : i ≤ n + 1),
      SetCat.comp (z2Cover_no_fixed n)
        (fixedFunctor.map (cechFace Z2CFO (f := z2Cover) trivial n i hi)) =
      z2Cover_no_fixed (n + 1) := by
    intro n i hi
    funext x
    exact PEmpty.elim (z2Cover_no_fixed (n + 1) x)
  rcases hcolim.2 PEmpty.{1} z2Cover_no_fixed hcocone with ⟨u, _, _⟩
  exact PEmpty.elim (u ⟨PUnit.unit, rfl⟩)

theorem OMA.solution : type_of% @OMA.S_mo_172710.main := by
  refine ⟨brown_factorization, ?_, ?_, ?_⟩
  · intro C U B f hf
    exact ⟨cechFace_comp C hf,
           cechDegen_comp C hf,
           cechFace_degen_lt C hf,
           cechFace_degen_id C hf,
           cechFace_degen_gt C hf⟩
  · intro C U B f hf
    exact ⟨split_cover_preserves C hf,
           acyclic_cover_preserves C hf,
           fun w g hw hfg D L hL hPb => homotopy_split_cover_preserves C hf w g hw hfg D L hL hPb⟩
  · exact ⟨Z2CFO, Z2Bool, Z2Unit, z2Cover, trivial, SetCat, fixedFunctor,
           fixedFunctor_invertsW, fixedFunctor_preservesPullbacks,
           z2Cover_colimit, z2Cover_not_preserved⟩
