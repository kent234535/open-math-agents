import OMAStatements.S_mo_254433

namespace OMA.S_mo_254433.Proof

private theorem galoisAbHom_ext {G : GaloisGroup} {M N : GaloisAbModule G}
    {f g : GaloisAbHom M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

private theorem nsmul_add_right {G : GaloisGroup} (M : GaloisAbModule G)
    (a b : Nat) (x : M.Carrier) :
    nsmul M (a + b) x = M.add (nsmul M a x) (nsmul M b x) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, nsmul]
    rw [M.add_comm, M.zero_add]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [nsmul]
    rw [ih, M.add_assoc]

private theorem nsmul_mul {G : GaloisGroup} (M : GaloisAbModule G)
    (a b : Nat) (x : M.Carrier) :
    nsmul M (a * b) x = nsmul M b (nsmul M a x) := by
  induction b with
  | zero =>
    simp only [Nat.mul_zero, nsmul]
  | succ b ih =>
    rw [Nat.mul_succ]
    simp only [nsmul]
    rw [nsmul_add_right, ih]

private theorem nsmul_tate_val {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p)
    (k : Nat) (x : (tateModule A).Carrier) (n : Nat) :
    (nsmul (tateModule A) k x).1 n = nsmul (A.level n) k (x.1 n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (A.level n).add ((nsmul (tateModule A) k x).1 n) (x.1 n) =
      (A.level n).add (nsmul (A.level n) k (x.1 n)) (x.1 n)
    rw [ih]

private theorem tateMap_id (G : GaloisGroup) (p : Nat) (A : EtalePDivGroup G p) :
    tateMap (PDivHom.id A) = GaloisAbHom.id (tateModule A) := by
  apply galoisAbHom_ext
  intro x
  apply Subtype.ext
  funext n
  rfl

private theorem tateMap_comp (G : GaloisGroup) (p : Nat) {A B C : EtalePDivGroup G p}
    (ψ : PDivHom B C) (φ : PDivHom A B) :
    tateMap (PDivHom.comp ψ φ) = GaloisAbHom.comp (tateMap ψ) (tateMap φ) := by
  apply galoisAbHom_ext
  intro x
  apply Subtype.ext
  funext n
  rfl

private theorem tate_iso (G : GaloisGroup) (p : Nat) {A B : EtalePDivGroup G p}
    (e : PDivIso A B) :
    ∃ iso : GaloisAbIso (tateModule A) (tateModule B),
      iso.toHom = tateMap e.toHom ∧ iso.invHom = tateMap e.invHom := by
  refine ⟨⟨tateMap e.toHom, tateMap e.invHom, ?_, ?_⟩, rfl, rfl⟩
  · intro x
    apply Subtype.ext
    funext n
    exact e.left_inv n (x.1 n)
  · intro y
    apply Subtype.ext
    funext n
    exact e.right_inv n (y.1 n)

private theorem tate_p_torsion_free {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p)
    (x : (tateModule A).Carrier)
    (h : nsmul (tateModule A) p x = (tateModule A).zero) :
    x = (tateModule A).zero := by
  apply Subtype.ext
  funext n
  have h1 : (nsmul (tateModule A) p x).1 (n + 1) = (A.level (n + 1)).zero :=
    congrArg (fun s : (tateModule A).Carrier => s.1 (n + 1)) h
  rw [nsmul_tate_val] at h1
  apply A.incl_inj n
  rw [← x.2 n, A.incl_proj, h1]
  exact (A.incl n).map_zero.symm

private theorem tate_pow_torsion_free (G : GaloisGroup) (p : Nat) (A : EtalePDivGroup G p)
    (m : Nat) (x : (tateModule A).Carrier)
    (h : nsmul (tateModule A) (p ^ m) x = (tateModule A).zero) :
    x = (tateModule A).zero := by
  induction m with
  | zero =>
    rw [Nat.pow_zero] at h
    simp only [nsmul, (tateModule A).zero_add] at h
    exact h
  | succ m ih =>
    rw [Nat.pow_succ, nsmul_mul] at h
    exact ih (tate_p_torsion_free A (nsmul (tateModule A) (p ^ m) x) h)

private theorem tateEval_props (G : GaloisGroup) (p : Nat) {A B : EtalePDivGroup G p}
    (φ : PDivHom A B) (n : Nat) (x : (tateModule A).Carrier) :
    (tateEval A n).toFun (nsmul (tateModule A) (p ^ n) x) = (A.level n).zero ∧
    (φ.atLevel n).toFun ((tateEval A n).toFun x) =
      (tateEval B n).toFun ((tateMap φ).toFun x) := by
  refine ⟨?_, rfl⟩
  change (nsmul (tateModule A) (p ^ n) x).1 n = (A.level n).zero
  rw [nsmul_tate_val]
  exact A.killed_by_pow n (x.1 n)

end OMA.S_mo_254433.Proof

theorem OMA.solution : type_of% @OMA.S_mo_254433.main :=
  ⟨OMA.S_mo_254433.Proof.tateMap_id,
   OMA.S_mo_254433.Proof.tateMap_comp,
   OMA.S_mo_254433.Proof.tate_iso,
   OMA.S_mo_254433.Proof.tate_pow_torsion_free,
   OMA.S_mo_254433.Proof.tateEval_props⟩
