import OMAStatements.S_mo_461255

open OMA.S_mo_461255

namespace OMA.P_mo_461255

private lemma nsmul_two (A : AbGroup) (x : A.G) :
    nsmul A 2 x = A.add x x := by
  simp only [nsmul, A.zero_add]

private lemma nsmul_add (A : AbGroup) (a b : Nat) (x : A.G) :
    nsmul A (a + b) x = A.add (nsmul A a x) (nsmul A b x) := by
  induction b with
  | zero =>
      simp only [Nat.add_zero, nsmul, A.add_zero]
  | succ b ih =>
      rw [Nat.add_succ]
      simp only [nsmul, ih, A.add_assoc]

private lemma nsmul_mul_two (A : AbGroup) (k : Nat) (x : A.G) :
    nsmul A (2 * k) x = nsmul A 2 (nsmul A k x) := by
  have h : 2 * k = k + k := by omega
  rw [h, nsmul_add, nsmul_two]

private lemma map_nsmul {A B : AbGroup} (f : AbHom A B) (k : Nat) (x : A.G) :
    f.toFun (nsmul A k x) = nsmul B k (f.toFun x) := by
  induction k with
  | zero => exact f.map_zero
  | succ k ih =>
      simp only [nsmul, f.map_add, ih]

private lemma nsmul_abInt (k : Nat) (z : Int) :
    nsmul abInt k z = Int.mul (Int.ofNat k) z := by
  induction k with
  | zero =>
      change (0 : Int) = Int.mul 0 z
      exact (Int.zero_mul z).symm
  | succ k ih =>
      change Int.add (nsmul abInt k z) z = Int.mul (Int.ofNat (k + 1)) z
      rw [ih]
      change Int.ofNat k * z + z = (Int.ofNat k + 1) * z
      rw [Int.add_mul, Int.one_mul]

private lemma piKO_cell_two_torsion (d : Nat) (hmod : d % 8 = 1 ∨ d % 8 = 5) :
    ∀ y : (piKO d).G, nsmul (piKO d) 2 y = (piKO d).zero := by
  rcases hmod with h1 | h5
  · unfold piKO
    rw [h1]
    intro y
    cases y <;> rfl
  · unfold piKO
    rw [h5]
    intro y
    cases y
    rfl

private lemma piKO_target_eq (n : Nat) :
    piKO (4 * n + 2 + 6) = abInt := by
  have hmod : (4 * n + 2 + 6) % 8 = 0 ∨ (4 * n + 2 + 6) % 8 = 4 := by omega
  rcases hmod with h0 | h4
  · unfold piKO; rw [h0]
    rfl
  · unfold piKO; rw [h4]
    rfl

private lemma kspSphere_cell_two_torsion (m j : Nat) (D : KSp2Data m) :
    ∀ y : (D.KSpSphere (4 * m + 4 * (j + 1) - 1)).G,
      nsmul (D.KSpSphere (4 * m + 4 * (j + 1) - 1)) 2 y =
        (D.KSpSphere (4 * m + 4 * (j + 1) - 1)).zero := by
  intro y
  let d := 4 * m + 4 * (j + 1) - 1
  let iso := D.sphere_bott d
  have hmod : (d + 6) % 8 = 1 ∨ (d + 6) % 8 = 5 := by
    dsimp only [d]
    omega
  have h_img : nsmul (piKO (d + 6)) 2 (iso.toHom.toFun y) = (piKO (d + 6)).zero :=
    piKO_cell_two_torsion (d + 6) hmod (iso.toHom.toFun y)
  have h_mapped : iso.toHom.toFun (nsmul (D.KSpSphere d) 2 y) = (piKO (d + 6)).zero := by
    rw [map_nsmul]
    exact h_img
  calc
    nsmul (D.KSpSphere d) 2 y
        = iso.invHom.toFun (iso.toHom.toFun (nsmul (D.KSpSphere d) 2 y)) :=
          (iso.left_inv _).symm
    _ = iso.invHom.toFun (piKO (d + 6)).zero := by rw [h_mapped]
    _ = (D.KSpSphere d).zero := iso.invHom.map_zero

private lemma kspQ_torsion (m : Nat) (D : KSp2Data m) :
    ∀ (k : Nat) (x : (D.KSpQ k).G),
      nsmul (D.KSpQ k) (2 ^ k) x = (D.KSpQ k).zero := by
  intro k
  induction k with
  | zero =>
      intro x
      simp only [Nat.pow_zero, nsmul, (D.KSpQ 0).zero_add]
      exact D.base_zero x
  | succ k ih =>
      intro x
      have hi : (D.iMap k).toFun (nsmul (D.KSpQ (k + 1)) (2 ^ k) x) = (D.KSpQ k).zero := by
        rw [map_nsmul]
        exact ih ((D.iMap k).toFun x)
      rcases (D.cofib_exact k).2 _ hi with ⟨y, hy⟩
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, nsmul_mul_two, ← hy, ← map_nsmul]
      rw [kspSphere_cell_two_torsion m k D y]
      exact (D.qMap k).map_zero

private def targetIsoInt (m n : Nat) (D : KSp2Data m) :
    AbIso (D.KSpSphere (4 * n + 2)) abInt :=
  piKO_target_eq n ▸ D.sphere_bott (4 * n + 2)

end OMA.P_mo_461255

theorem OMA.solution : type_of% @OMA.S_mo_461255.main := by
  intro m n _ _ D sigmaThetaStar
  have hTor := OMA.P_mo_461255.kspQ_torsion m D (n - m)
  let iso : AbIso (D.KSpSphere (4 * n + 2)) abInt := OMA.P_mo_461255.targetIsoInt m n D
  refine ⟨hTor, ⟨iso⟩, ?_⟩
  intro x
  let z : Int := iso.toHom.toFun (sigmaThetaStar.toFun x)
  have h0 : nsmul abInt (2 ^ (n - m)) z = (0 : Int) := by
    change nsmul abInt (2 ^ (n - m)) (iso.toHom.toFun (sigmaThetaStar.toFun x)) = abInt.zero
    rw [← OMA.P_mo_461255.map_nsmul, ← OMA.P_mo_461255.map_nsmul, hTor x,
      sigmaThetaStar.map_zero, iso.toHom.map_zero]
  have hmul : Int.ofNat (2 ^ (n - m)) * z = 0 := by
    change Int.mul (Int.ofNat (2 ^ (n - m))) z = 0
    rw [← OMA.P_mo_461255.nsmul_abInt (2 ^ (n - m)) z]
    exact h0
  have hpow_pos : 0 < 2 ^ (n - m) := Nat.pow_pos (by decide)
  have hz : z = 0 := by
    rcases Int.mul_eq_zero.mp hmul with hL | hR
    · exfalso
      have hzero : 2 ^ (n - m) = 0 := Int.ofNat.inj hL
      omega
    · exact hR
  calc
    sigmaThetaStar.toFun x
        = iso.invHom.toFun (iso.toHom.toFun (sigmaThetaStar.toFun x)) :=
          (iso.left_inv _).symm
    _ = iso.invHom.toFun abInt.zero := by exact congrArg iso.invHom.toFun hz
    _ = (D.KSpSphere (4 * n + 2)).zero := iso.invHom.map_zero
