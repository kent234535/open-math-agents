import OMAStatements.S_mo_369606

/-!
# Proof of mo-369606: Finite Groups as Automorphism Groups of Distributive Lattices
-/

namespace OMA.P_mo_369606

open OMA.S_mo_369606

/-! ### Extensionality & basic helpers -/

private theorem downSet_ext {m : Nat} {P : FinPoset m} {A B : DownSet P}
    (h : ∀ x : Fin m, A.mem x = B.mem x) : A = B := by
  cases A; cases B
  congr
  funext x
  exact h x

private theorem posetAut_ext {m : Nat} {P : FinPoset m} {f g : PosetAut P}
    (h : ∀ x : Fin m, f.toFun x = g.toFun x) : f = g := by
  have hto : f.toFun = g.toFun := funext h
  have hinv : f.invFun = g.invFun := by
    funext y
    have h1 : g.toFun (f.invFun y) = y := by
      rw [← h (f.invFun y), f.right_inv]
    calc f.invFun y = g.invFun (g.toFun (f.invFun y)) := (g.left_inv _).symm
      _ = g.invFun y := congrArg g.invFun h1
  cases f; cases g
  simp only at hto hinv
  subst hto; subst hinv
  rfl

private theorem latticeAut_ext {m : Nat} {P : FinPoset m} {f g : LatticeAut P}
    (h : ∀ I : DownSet P, f.toFun I = g.toFun I) : f = g := by
  have hto : f.toFun = g.toFun := funext h
  have hinv : f.invFun = g.invFun := by
    funext J
    have h1 : g.toFun (f.invFun J) = J := by
      rw [← h (f.invFun J), f.right_inv]
    calc f.invFun J = g.invFun (g.toFun (f.invFun J)) := (g.left_inv _).symm
      _ = g.invFun J := congrArg g.invFun h1
  cases f; cases g
  simp only at hto hinv
  subst hto; subst hinv
  rfl

private def dsLe {m : Nat} {P : FinPoset m} (A B : DownSet P) : Prop :=
  ∀ x : Fin m, A.mem x = true → B.mem x = true

private theorem dsLe_iff_join {m : Nat} {P : FinPoset m} (A B : DownSet P) :
    dsLe A B ↔ dsJoin A B = B := by
  constructor
  · intro h
    apply downSet_ext; intro x
    dsimp only [dsJoin]
    cases hA : A.mem x with
    | false => exact Bool.false_or _
    | true => rw [h x hA]; rfl
  · intro h x hA
    have hx := congrArg (fun D : DownSet P => D.mem x) h
    dsimp only [dsJoin] at hx
    rw [hA, Bool.true_or] at hx
    exact hx.symm

private theorem principal_le_iff {m : Nat} (P : FinPoset m) (p : Fin m) (I : DownSet P) :
    dsLe (principal P p) I ↔ I.mem p = true := by
  constructor
  · intro h
    exact h p (P.le_refl p)
  · intro hp x hxp
    exact I.closed x p hxp hp

private theorem principal_inj {m : Nat} (P : FinPoset m) {p q : Fin m}
    (h : principal P p = principal P q) : p = q := by
  have h1 := congrArg (fun D : DownSet P => D.mem p) h
  have h2 := congrArg (fun D : DownSet P => D.mem q) h
  dsimp only [principal] at h1 h2
  rw [P.le_refl p] at h1
  rw [P.le_refl q] at h2
  exact P.le_antisymm p q h1.symm h2

private theorem latticeAut_inv_map_join {m : Nat} {P : FinPoset m} (Ψ : LatticeAut P)
    (A B : DownSet P) :
    Ψ.invFun (dsJoin A B) = dsJoin (Ψ.invFun A) (Ψ.invFun B) := by
  have h : Ψ.toFun (dsJoin (Ψ.invFun A) (Ψ.invFun B)) = dsJoin A B := by
    rw [Ψ.map_join, Ψ.right_inv, Ψ.right_inv]
  calc Ψ.invFun (dsJoin A B)
      = Ψ.invFun (Ψ.toFun (dsJoin (Ψ.invFun A) (Ψ.invFun B))) := congrArg Ψ.invFun h.symm
    _ = dsJoin (Ψ.invFun A) (Ψ.invFun B) := Ψ.left_inv _

private theorem latticeAut_map_le {m : Nat} {P : FinPoset m} (Ψ : LatticeAut P)
    {A B : DownSet P} : dsLe (Ψ.toFun A) (Ψ.toFun B) ↔ dsLe A B := by
  rw [dsLe_iff_join, dsLe_iff_join, ← Ψ.map_join]
  constructor
  · intro h
    have h1 := congrArg Ψ.invFun h
    rw [Ψ.left_inv, Ψ.left_inv] at h1
    exact h1
  · intro h
    exact congrArg Ψ.toFun h

private theorem latticeAut_inv_map_le {m : Nat} {P : FinPoset m} (Ψ : LatticeAut P)
    {A B : DownSet P} : dsLe (Ψ.invFun A) (Ψ.invFun B) ↔ dsLe A B := by
  rw [← latticeAut_map_le Ψ, Ψ.right_inv, Ψ.right_inv]

private theorem latticeAut_map_bot {m : Nat} {P : FinPoset m} (Ψ : LatticeAut P) :
    Ψ.toFun (dsBot P) = dsBot P := by
  have h1 : dsLe (dsBot P) (Ψ.invFun (dsBot P)) := fun _ h => Bool.noConfusion h
  have h2 : dsLe (Ψ.toFun (dsBot P)) (dsBot P) := by
    have h := (latticeAut_map_le Ψ).mpr h1
    rw [Ψ.right_inv] at h
    exact h
  apply downSet_ext; intro x
  cases h : (Ψ.toFun (dsBot P)).mem x with
  | false => rfl
  | true => exact False.elim (Bool.noConfusion (h2 x h))

private theorem latticeAut_inv_map_bot {m : Nat} {P : FinPoset m} (Ψ : LatticeAut P) :
    Ψ.invFun (dsBot P) = dsBot P := by
  calc Ψ.invFun (dsBot P) = Ψ.invFun (Ψ.toFun (dsBot P)) :=
        congrArg Ψ.invFun (latticeAut_map_bot Ψ).symm
    _ = dsBot P := Ψ.left_inv _

/-! ### Part 1: Bounded distributive lattice laws -/

private theorem part1 (m : Nat) (P : FinPoset m) (A B C : DownSet P) :
    dsJoin A B = dsJoin B A ∧
    dsJoin (dsJoin A B) C = dsJoin A (dsJoin B C) ∧
    dsMeet A B = dsMeet B A ∧
    dsMeet (dsMeet A B) C = dsMeet A (dsMeet B C) ∧
    dsJoin A (dsBot P) = A ∧
    dsMeet A (dsTop P) = A ∧
    dsMeet A (dsJoin A B) = A ∧
    dsMeet A (dsJoin B C) = dsJoin (dsMeet A B) (dsMeet A C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply downSet_ext; intro x; dsimp only [dsJoin]; exact Bool.or_comm _ _
  · apply downSet_ext; intro x; dsimp only [dsJoin]; exact Bool.or_assoc _ _ _
  · apply downSet_ext; intro x; dsimp only [dsMeet]; exact Bool.and_comm _ _
  · apply downSet_ext; intro x; dsimp only [dsMeet]; exact Bool.and_assoc _ _ _
  · apply downSet_ext; intro x; dsimp only [dsJoin, dsBot]; exact Bool.or_false _
  · apply downSet_ext; intro x; dsimp only [dsMeet, dsTop]; exact Bool.and_true _
  · apply downSet_ext; intro x; dsimp only [dsMeet, dsJoin]
    cases A.mem x <;> cases B.mem x <;> rfl
  · apply downSet_ext; intro x; dsimp only [dsMeet, dsJoin]
    cases A.mem x <;> cases B.mem x <;> cases C.mem x <;> rfl

/-! ### Part 2: Birkhoff automorphism duality -/

private def prefixJoin {m : Nat} {P : FinPoset m} (I : DownSet P) : Nat → DownSet P
  | 0 => dsBot P
  | k + 1 =>
    if hk : k < m then
      if I.mem ⟨k, hk⟩ = true then
        dsJoin (prefixJoin I k) (principal P ⟨k, hk⟩)
      else
        prefixJoin I k
    else
      prefixJoin I k

private theorem prefixJoin_mem {m : Nat} {P : FinPoset m} (I : DownSet P) (k : Nat) (x : Fin m) :
    (prefixJoin I k).mem x = true ↔
      ∃ y : Fin m, y.val < k ∧ I.mem y = true ∧ P.le x y = true := by
  induction k with
  | zero =>
    dsimp only [prefixJoin, dsBot]
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨y, hy, _, _⟩; exact absurd hy (Nat.not_lt_zero _)
  | succ k ih =>
    dsimp only [prefixJoin]
    split
    · rename_i hk
      split
      · rename_i hIk
        dsimp only [dsJoin, principal]
        constructor
        · intro h
          cases h1 : (prefixJoin I k).mem x with
          | true =>
            have ⟨y, hyk, hyI, hxy⟩ := ih.mp h1
            exact ⟨y, Nat.lt_succ_of_lt hyk, hyI, hxy⟩
          | false =>
            rw [h1, Bool.false_or] at h
            exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hIk, h⟩
        · rintro ⟨y, hyk, hyI, hxy⟩
          by_cases hlt : y.val < k
          · rw [ih.mpr ⟨y, hlt, hyI, hxy⟩]; rfl
          · have heq : y = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
            rw [heq] at hxy
            rw [hxy, Bool.or_true]
      · rename_i hIk
        rw [ih]
        constructor
        · rintro ⟨y, hyk, hyI, hxy⟩
          exact ⟨y, Nat.lt_succ_of_lt hyk, hyI, hxy⟩
        · rintro ⟨y, hyk, hyI, hxy⟩
          by_cases hlt : y.val < k
          · exact ⟨y, hlt, hyI, hxy⟩
          · have heq : y = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
            rw [heq] at hyI
            exact absurd hyI hIk
    · rename_i hk
      rw [ih]
      constructor
      · rintro ⟨y, hyk, hyI, hxy⟩
        exact ⟨y, Nat.lt_succ_of_lt hyk, hyI, hxy⟩
      · rintro ⟨y, _, hyI, hxy⟩
        exact ⟨y, by omega, hyI, hxy⟩

private theorem prefixJoin_full {m : Nat} {P : FinPoset m} (I : DownSet P) :
    prefixJoin I m = I := by
  apply downSet_ext; intro x
  cases h : I.mem x with
  | true =>
    exact (prefixJoin_mem I m x).mpr ⟨x, x.isLt, h, P.le_refl x⟩
  | false =>
    cases hp : (prefixJoin I m).mem x with
    | false => rfl
    | true =>
      have ⟨y, _, hyI, hxy⟩ := (prefixJoin_mem I m x).mp hp
      have hxI := I.closed x y hxy hyI
      rw [h] at hxI
      exact Bool.noConfusion hxI

private theorem joinIrred_of_eq_prefixJoin {m : Nat} {P : FinPoset m} {I : DownSet P}
    (hI : IsJoinIrred P I) : ∀ k : Nat, I = prefixJoin I k → ∃ p : Fin m, I = principal P p := by
  intro k
  induction k with
  | zero =>
    intro h
    exact absurd h hI.1
  | succ k ih =>
    intro h
    dsimp only [prefixJoin] at h
    split at h
    · rename_i hk
      split at h
      · cases hI.2 (prefixJoin I k) (principal P ⟨k, hk⟩) h with
        | inl h1 => exact ih h1
        | inr h2 => exact ⟨⟨k, hk⟩, h2⟩
      · exact ih h
    · exact ih h

private theorem isJoinIrred_iff {m : Nat} (P : FinPoset m) (I : DownSet P) :
    IsJoinIrred P I ↔ ∃ p : Fin m, I = principal P p := by
  constructor
  · intro hI
    exact joinIrred_of_eq_prefixJoin hI m (prefixJoin_full I).symm
  · rintro ⟨p, rfl⟩
    refine ⟨?_, ?_⟩
    · intro hbot
      have hp := congrArg (fun D : DownSet P => D.mem p) hbot
      dsimp only [principal, dsBot] at hp
      rw [P.le_refl p] at hp
      exact Bool.noConfusion hp
    · intro A B hAB
      have hp := congrArg (fun D : DownSet P => D.mem p) hAB
      dsimp only [principal, dsJoin] at hp
      rw [P.le_refl p] at hp
      cases hA : A.mem p with
      | true =>
        left
        apply downSet_ext; intro x
        cases hx : (principal P p).mem x with
        | true => exact (A.closed x p hx hA).symm
        | false =>
          have hABx := congrArg (fun D : DownSet P => D.mem x) hAB
          dsimp only [dsJoin] at hABx
          rw [hx] at hABx
          cases hAx : A.mem x with
          | false => rfl
          | true => rw [hAx, Bool.true_or] at hABx; exact Bool.noConfusion hABx
      | false =>
        rw [hA, Bool.false_or] at hp
        right
        apply downSet_ext; intro x
        cases hx : (principal P p).mem x with
        | true => exact (B.closed x p hx hp.symm).symm
        | false =>
          have hABx := congrArg (fun D : DownSet P => D.mem x) hAB
          dsimp only [dsJoin] at hABx
          rw [hx] at hABx
          cases hBx : B.mem x with
          | false => rfl
          | true => rw [hBx, Bool.or_true] at hABx; exact Bool.noConfusion hABx

private def autToLattice {m : Nat} (P : FinPoset m) (f : PosetAut P) : LatticeAut P :=
  ⟨fun I => ⟨fun x => I.mem (f.invFun x), fun x y hxy hy => by
      have h1 : P.le (f.invFun x) (f.invFun y) = true := by
        rw [← f.map_le, f.right_inv, f.right_inv]; exact hxy
      exact I.closed _ _ h1 hy⟩,
   fun I => ⟨fun x => I.mem (f.toFun x), fun x y hxy hy => by
      have h1 : P.le (f.toFun x) (f.toFun y) = true := by
        rw [f.map_le]; exact hxy
      exact I.closed _ _ h1 hy⟩,
   fun I => downSet_ext (fun x => by dsimp only; rw [f.left_inv]),
   fun I => downSet_ext (fun x => by dsimp only; rw [f.right_inv]),
   fun A B => downSet_ext (fun x => rfl),
   fun A B => downSet_ext (fun x => rfl)⟩

private theorem autToLattice_principal {m : Nat} (P : FinPoset m) (f : PosetAut P) (p : Fin m) :
    (autToLattice P f).toFun (principal P p) = principal P (f.toFun p) := by
  apply downSet_ext; intro x
  dsimp only [autToLattice, principal]
  rw [← f.map_le, f.right_inv]

/-- Decidable equality check for `DownSet P`. -/
private def dsEqBool {m : Nat} {P : FinPoset m} (A B : DownSet P) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if hk : k < m then
      (A.mem ⟨k, hk⟩ == B.mem ⟨k, hk⟩) && dsEqBool A B k
    else
      dsEqBool A B k

private theorem dsEqBool_iff {m : Nat} {P : FinPoset m} (A B : DownSet P) (k : Nat) :
    dsEqBool A B k = true ↔ ∀ x : Fin m, x.val < k → A.mem x = B.mem x := by
  induction k with
  | zero =>
    dsimp only [dsEqBool]
    exact ⟨fun _ x hx => absurd hx (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ k ih =>
    dsimp only [dsEqBool]
    split
    · rename_i hk
      rw [Bool.and_eq_true, beq_iff_eq, ih]
      constructor
      · rintro ⟨heq, hprev⟩ x hx
        by_cases hlt : x.val < k
        · exact hprev x hlt
        · have hx' : x = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          rw [hx']; exact heq
      · intro hall
        exact ⟨hall ⟨k, hk⟩ (Nat.lt_succ_self k),
               fun x hx => hall x (Nat.lt_succ_of_lt hx)⟩
    · rename_i hk
      rw [ih]
      exact ⟨fun h x _ => h x (by omega), fun h x hx => h x (Nat.lt_succ_of_lt hx)⟩

private theorem dsEqBool_full {m : Nat} {P : FinPoset m} (A B : DownSet P) :
    dsEqBool A B m = true ↔ A = B := by
  rw [dsEqBool_iff]
  exact ⟨fun h => downSet_ext (fun x => h x x.isLt),
         fun h x _ => congrArg (fun D : DownSet P => D.mem x) h⟩

/-- Constructively extract the unique `q : Fin m` with `I = principal P q`
whenever `∃ q, I = principal P q`. -/
private def findPrincipalAux {m : Nat} (P : FinPoset m) (I : DownSet P) : Nat → Option (Fin m)
  | 0 => none
  | k + 1 =>
    if hk : k < m then
      if dsEqBool I (principal P ⟨k, hk⟩) m = true then
        some ⟨k, hk⟩
      else
        findPrincipalAux P I k
    else
      findPrincipalAux P I k

private theorem findPrincipalAux_sound {m : Nat} (P : FinPoset m) (I : DownSet P) :
    ∀ (k : Nat) (q : Fin m), findPrincipalAux P I k = some q → I = principal P q := by
  intro k
  induction k with
  | zero => intro _ h; exact nomatch h
  | succ k ih =>
    intro q h
    dsimp only [findPrincipalAux] at h
    split at h
    · rename_i hk
      split at h
      · rename_i heq
        have hq : q = ⟨k, hk⟩ := Option.some.inj h.symm
        rw [hq]
        exact (dsEqBool_full I (principal P ⟨k, hk⟩)).mp heq
      · exact ih q h
    · exact ih q h

private theorem findPrincipalAux_complete {m : Nat} (P : FinPoset m) (I : DownSet P) :
    ∀ (k : Nat) (p : Fin m), p.val < k → I = principal P p →
      ∃ q : Fin m, findPrincipalAux P I k = some q := by
  intro k
  induction k with
  | zero => intro p hp _; exact absurd hp (Nat.not_lt_zero _)
  | succ k ih =>
    intro p hp hIp
    dsimp only [findPrincipalAux]
    split
    · rename_i hk
      split
      · exact ⟨⟨k, hk⟩, rfl⟩
      · rename_i hne
        by_cases hlt : p.val < k
        · exact ih p hlt hIp
        · have heq : p = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at hIp
          exact absurd ((dsEqBool_full I (principal P ⟨k, hk⟩)).mpr hIp) hne
    · rename_i hk
      exact ih p (by omega) hIp

private theorem latticeAut_preserves_joinIrred {m : Nat} {P : FinPoset m} (Ψ : LatticeAut P)
    {I : DownSet P} (hI : IsJoinIrred P I) : IsJoinIrred P (Ψ.toFun I) := by
  refine ⟨?_, ?_⟩
  · intro hbot
    apply hI.1
    have h1 := congrArg Ψ.invFun hbot
    rw [Ψ.left_inv, latticeAut_inv_map_bot] at h1
    exact h1
  · intro A B hAB
    have h1 := congrArg Ψ.invFun hAB
    rw [Ψ.left_inv, latticeAut_inv_map_join] at h1
    cases hI.2 (Ψ.invFun A) (Ψ.invFun B) h1 with
    | inl hA =>
      left
      calc Ψ.toFun I = Ψ.toFun (Ψ.invFun A) := congrArg Ψ.toFun hA
        _ = A := Ψ.right_inv A
    | inr hB =>
      right
      calc Ψ.toFun I = Ψ.toFun (Ψ.invFun B) := congrArg Ψ.toFun hB
        _ = B := Ψ.right_inv B

private def latticeAutInv {m : Nat} {P : FinPoset m} (Ψ : LatticeAut P) : LatticeAut P :=
  ⟨Ψ.invFun, Ψ.toFun, Ψ.right_inv, Ψ.left_inv,
   latticeAut_inv_map_join Ψ,
   fun A B => by
     have h : Ψ.toFun (dsMeet (Ψ.invFun A) (Ψ.invFun B)) = dsMeet A B := by
       rw [Ψ.map_meet, Ψ.right_inv, Ψ.right_inv]
     calc Ψ.invFun (dsMeet A B)
         = Ψ.invFun (Ψ.toFun (dsMeet (Ψ.invFun A) (Ψ.invFun B))) := congrArg Ψ.invFun h.symm
       _ = dsMeet (Ψ.invFun A) (Ψ.invFun B) := Ψ.left_inv _⟩

/-- Constructively recover the underlying poset automorphism from a lattice automorphism. -/
private def latticeToAutFun {m : Nat} (P : FinPoset m) (Ψ : LatticeAut P) (p : Fin m) : Fin m :=
  match findPrincipalAux P (Ψ.toFun (principal P p)) m with
  | some q => q
  | none => p

private theorem latticeToAutFun_spec {m : Nat} (P : FinPoset m) (Ψ : LatticeAut P) (p : Fin m) :
    Ψ.toFun (principal P p) = principal P (latticeToAutFun P Ψ p) := by
  have hJ : IsJoinIrred P (Ψ.toFun (principal P p)) :=
    latticeAut_preserves_joinIrred Ψ ((isJoinIrred_iff P _).mpr ⟨p, rfl⟩)
  have ⟨r, hr⟩ := (isJoinIrred_iff P _).mp hJ
  have ⟨q, hq⟩ := findPrincipalAux_complete P (Ψ.toFun (principal P p)) m r r.isLt hr
  dsimp only [latticeToAutFun]
  rw [hq]
  exact findPrincipalAux_sound P (Ψ.toFun (principal P p)) m q hq

private def latticeToAut {m : Nat} (P : FinPoset m) (Ψ : LatticeAut P) : PosetAut P :=
  ⟨latticeToAutFun P Ψ,
   latticeToAutFun P (latticeAutInv Ψ),
   fun x => by
     apply principal_inj P
     rw [← latticeToAutFun_spec P (latticeAutInv Ψ), ← latticeToAutFun_spec P Ψ]
     exact Ψ.left_inv (principal P x),
   fun x => by
     apply principal_inj P
     rw [← latticeToAutFun_spec P Ψ, ← latticeToAutFun_spec P (latticeAutInv Ψ)]
     exact Ψ.right_inv (principal P x),
   fun x y => by
     cases h1 : P.le x y with
     | true =>
       have hle : dsLe (principal P x) (principal P y) :=
         (principal_le_iff P x (principal P y)).mpr h1
       have hle' := (latticeAut_map_le Ψ).mpr hle
       rw [latticeToAutFun_spec P Ψ x, latticeToAutFun_spec P Ψ y, principal_le_iff] at hle'
       exact hle'
     | false =>
       cases h2 : P.le (latticeToAutFun P Ψ x) (latticeToAutFun P Ψ y) with
       | false => rfl
       | true =>
         have hle' : dsLe (principal P (latticeToAutFun P Ψ x))
             (principal P (latticeToAutFun P Ψ y)) :=
           (principal_le_iff P _ _).mpr h2
         rw [← latticeToAutFun_spec P Ψ x, ← latticeToAutFun_spec P Ψ y,
           latticeAut_map_le Ψ, principal_le_iff] at hle'
         dsimp only [principal] at hle'
         rw [h1] at hle'
         exact Bool.noConfusion hle'⟩

private theorem autToLattice_latticeToAut {m : Nat} (P : FinPoset m) (Ψ : LatticeAut P) :
    autToLattice P (latticeToAut P Ψ) = Ψ := by
  apply latticeAut_ext; intro I
  apply downSet_ext; intro x
  dsimp only [autToLattice, latticeToAut]
  cases h1 : (Ψ.toFun I).mem x with
  | true =>
    have hle : dsLe (principal P x) (Ψ.toFun I) := (principal_le_iff P x _).mpr h1
    have hle' := (latticeAut_inv_map_le Ψ).mpr hle
    rw [Ψ.left_inv] at hle'
    have hspec := latticeToAutFun_spec P (latticeAutInv Ψ) x
    dsimp only [latticeAutInv] at hspec
    rw [hspec, principal_le_iff] at hle'
    exact hle'
  | false =>
    cases h2 : I.mem (latticeToAutFun P (latticeAutInv Ψ) x) with
    | false => rfl
    | true =>
      have hle : dsLe (principal P (latticeToAutFun P (latticeAutInv Ψ) x)) I :=
        (principal_le_iff P _ I).mpr h2
      have hspec : Ψ.invFun (principal P x) =
          principal P (latticeToAutFun P (latticeAutInv Ψ) x) :=
        latticeToAutFun_spec P (latticeAutInv Ψ) x
      rw [← hspec] at hle
      have hle' := (latticeAut_map_le Ψ).mpr hle
      rw [Ψ.right_inv, principal_le_iff] at hle'
      rw [h1] at hle'
      exact Bool.noConfusion hle'

private theorem part2 (m : Nat) (P : FinPoset m) :
    (∀ I : DownSet P, IsJoinIrred P I ↔ ∃ p : Fin m, I = principal P p) ∧
    (∃ Φ : PosetAut P → LatticeAut P,
      IsBijective Φ ∧
      Φ (posetAutId P) = latticeAutId P ∧
      ∀ f g : PosetAut P, Φ (posetAutComp f g) = latticeAutComp (Φ f) (Φ g)) := by
  refine ⟨isJoinIrred_iff P, autToLattice P, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro f g hfg
    apply posetAut_ext; intro p
    apply principal_inj P
    rw [← autToLattice_principal P f p, ← autToLattice_principal P g p, hfg]
  · intro Ψ
    exact ⟨latticeToAut P Ψ, autToLattice_latticeToAut P Ψ⟩
  · apply latticeAut_ext; intro I; apply downSet_ext; intro x; rfl
  · intro f g
    apply latticeAut_ext; intro I; apply downSet_ext; intro x; rfl

/-! ### Part 3: Orbit-antichain theorem and exponential lower bound -/

/-- Pigeonhole principle on `Fin m`: any `m + 1` elements have a duplicate. -/
private theorem pigeonhole_fin :
    ∀ (m : Nat) (f : Fin (m + 1) → Fin m),
      ∃ i j : Fin (m + 1), i.val < j.val ∧ f i = f j := by
  intro m
  induction m with
  | zero =>
    intro f
    exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | succ m ih =>
    intro f
    -- Direct scan for first occurrence of value `m`
    let rec findFirst (k : Nat) (hk : k ≤ m + 2) :
        (∃ i : Fin (m + 2), i.val < k ∧ (f i).val = m) ∨
        (∀ i : Fin (m + 2), i.val < k → (f i).val < m) :=
      match k with
      | 0 => Or.inr (fun i hi => absurd hi (Nat.not_lt_zero _))
      | k + 1 =>
        match findFirst k (Nat.le_of_succ_le hk) with
        | Or.inl ⟨i, hi, hfi⟩ => Or.inl ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
        | Or.inr hprev =>
          if hEq : (f ⟨k, hk⟩).val = m then
            Or.inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, hEq⟩
          else
            Or.inr (fun i hi => by
              by_cases hlt : i.val < k
              · exact hprev i hlt
              · have hieq : i = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
                rw [hieq]
                have hltm := (f ⟨k, hk⟩).isLt
                omega)
    match findFirst (m + 2) (Nat.le_refl _) with
    | Or.inr hall =>
      -- All values are < m, restrict to Fin (m + 1) → Fin m
      let g : Fin (m + 1) → Fin m :=
        fun i => ⟨(f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val,
                  hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (Nat.lt_succ_of_lt i.isLt)⟩
      have ⟨i, j, hij, hgij⟩ := ih g
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, ?_⟩
      have hv : (g i).val = (g j).val := congrArg Fin.val hgij
      exact Fin.ext hv
    | Or.inl ⟨i₀, _, hfi₀⟩ =>
      -- Check if another index j ≠ i₀ also maps to m
      let rec findOther (k : Nat) (hk : k ≤ m + 2) :
          (∃ j : Fin (m + 2), j.val < k ∧ j ≠ i₀ ∧ (f j).val = m) ∨
          (∀ j : Fin (m + 2), j.val < k → j ≠ i₀ → (f j).val < m) :=
        match k with
        | 0 => Or.inr (fun j hj _ => absurd hj (Nat.not_lt_zero _))
        | k + 1 =>
          match findOther k (Nat.le_of_succ_le hk) with
          | Or.inl ⟨j, hj, hne, hfj⟩ => Or.inl ⟨j, Nat.lt_succ_of_lt hj, hne, hfj⟩
          | Or.inr hprev =>
            if hne : (⟨k, hk⟩ : Fin (m + 2)) = i₀ then
              Or.inr (fun j hj hne' => by
                by_cases hlt : j.val < k
                · exact hprev j hlt hne'
                · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
                  exact absurd (hjeq.trans hne) hne')
            else if hEq : (f ⟨k, hk⟩).val = m then
              Or.inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, hne, hEq⟩
            else
              Or.inr (fun j hj hne' => by
                by_cases hlt : j.val < k
                · exact hprev j hlt hne'
                · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
                  rw [hjeq]
                  have hltm := (f ⟨k, hk⟩).isLt
                  omega)
      match findOther (m + 2) (Nat.le_refl _) with
      | Or.inl ⟨j₀, _, hne, hfj₀⟩ =>
        have hfeq : f i₀ = f j₀ := Fin.ext (hfi₀.trans hfj₀.symm)
        by_cases hlt : i₀.val < j₀.val
        · exact ⟨i₀, j₀, hlt, hfeq⟩
        · have hgt : j₀.val < i₀.val := by
            have hne' : i₀.val ≠ j₀.val := fun hv => hne (Fin.ext hv.symm)
            omega
          exact ⟨j₀, i₀, hgt, hfeq.symm⟩
      | Or.inr hall =>
        -- Skip index i₀ to get Fin (m + 1) → Fin m
        let skip (i : Fin (m + 1)) : Fin (m + 2) :=
          if i.val < i₀.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        have hskip_ne : ∀ i : Fin (m + 1), skip i ≠ i₀ := by
          intro i heq
          dsimp only [skip] at heq
          split at heq
          · rename_i hlt; have hv := congrArg Fin.val heq; dsimp only at hv; omega
          · rename_i hge; have hv := congrArg Fin.val heq; dsimp only at hv; omega
        have hskip_lt : ∀ i j : Fin (m + 1), i.val < j.val → (skip i).val < (skip j).val := by
          intro i j hij
          dsimp only [skip]
          split <;> split <;> dsimp only <;> omega
        let g : Fin (m + 1) → Fin m :=
          fun i => ⟨(f (skip i)).val, hall (skip i) (skip i).isLt (hskip_ne i)⟩
        have ⟨i, j, hij, hgij⟩ := ih g
        have hv : (g i).val = (g j).val := congrArg Fin.val hgij
        exact ⟨skip i, skip j, hskip_lt i j hij, Fin.ext hv⟩

private def iterFun {α : Type _} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFun f k x)

private theorem iterFun_add {α : Type _} (f : α → α) (a b : Nat) (x : α) :
    iterFun f (a + b) x = iterFun f a (iterFun f b x) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    dsimp only [iterFun]
    rw [ih]

private theorem posetAut_iter_cancel {m : Nat} {P : FinPoset m} (f : PosetAut P)
    (k : Nat) {x y : Fin m} (h : iterFun f.toFun k x = iterFun f.toFun k y) : x = y := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih
    have h1 := congrArg f.invFun h
    dsimp only [iterFun] at h1
    rw [f.left_inv, f.left_inv] at h1
    exact h1

private theorem posetAut_le_iter {m : Nat} {P : FinPoset m} (f : PosetAut P)
    (x : Fin m) (hx : P.le x (f.toFun x) = true) :
    ∀ k : Nat, P.le x (iterFun f.toFun k x) = true := by
  intro k
  induction k with
  | zero => exact P.le_refl x
  | succ k ih =>
    dsimp only [iterFun]
    have hstep : P.le (f.toFun x) (f.toFun (iterFun f.toFun k x)) = true := by
      rw [f.map_le]; exact ih
    exact P.le_trans x (f.toFun x) _ hx hstep

private theorem orbit_antichain_step {m : Nat} (P : FinPoset m) (f : PosetAut P) (x : Fin m)
    (hle : P.le x (f.toFun x) = true) : f.toFun x = x := by
  have ⟨i, j, hij, hEq⟩ := pigeonhole_fin m (fun k : Fin (m + 1) => iterFun f.toFun k.val x)
  have hsplit : j.val = i.val + (j.val - i.val) := by omega
  rw [hsplit, iterFun_add] at hEq
  have hcyc : x = iterFun f.toFun (j.val - i.val) x := posetAut_iter_cancel f i.val hEq
  have hd : j.val - i.val = (j.val - i.val - 1) + 1 := by omega
  rw [hd, iterFun_add] at hcyc
  dsimp only [iterFun] at hcyc
  have hle_back : P.le (f.toFun x) x = true := by
    have h1 : P.le (f.toFun x) (iterFun f.toFun (j.val - i.val - 1) (f.toFun x)) = true := by
      apply posetAut_le_iter f (f.toFun x)
      rw [f.map_le]; exact hle
    rw [← hcyc] at h1
    exact h1
  exact P.le_antisymm (f.toFun x) x hle_back hle

/-- Downward closure of a subset `S : Fin k → Bool` along `e : Fin k → Fin m`. -/
private def downClosureBool {m k : Nat} (P : FinPoset m) (e : Fin k → Fin m)
    (S : Fin k → Bool) (x : Fin m) : Nat → Bool
  | 0 => false
  | r + 1 =>
    if hr : r < k then
      (S ⟨r, hr⟩ && P.le x (e ⟨r, hr⟩)) || downClosureBool P e S x r
    else
      downClosureBool P e S x r

private theorem downClosureBool_iff {m k : Nat} (P : FinPoset m) (e : Fin k → Fin m)
    (S : Fin k → Bool) (x : Fin m) (r : Nat) :
    downClosureBool P e S x r = true ↔
      ∃ i : Fin k, i.val < r ∧ S i = true ∧ P.le x (e i) = true := by
  induction r with
  | zero =>
    dsimp only [downClosureBool]
    exact ⟨fun h => Bool.noConfusion h, fun ⟨i, hi, _, _⟩ => absurd hi (Nat.not_lt_zero _)⟩
  | succ r ih =>
    dsimp only [downClosureBool]
    split
    · rename_i hr
      rw [Bool.or_eq_true, Bool.and_eq_true, ih]
      constructor
      · rintro (⟨hS, hle⟩ | ⟨i, hir, hS, hle⟩)
        · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, hS, hle⟩
        · exact ⟨i, Nat.lt_succ_of_lt hir, hS, hle⟩
      · rintro ⟨i, hir, hS, hle⟩
        by_cases hlt : i.val < r
        · exact Or.inr ⟨i, hlt, hS, hle⟩
        · have hieq : i = ⟨r, hr⟩ := Fin.ext (by dsimp only; omega)
          rw [hieq] at hS hle
          exact Or.inl ⟨hS, hle⟩
    · rename_i hr
      rw [ih]
      exact ⟨fun ⟨i, hir, hS, hle⟩ => ⟨i, Nat.lt_succ_of_lt hir, hS, hle⟩,
             fun ⟨i, _, hS, hle⟩ => ⟨i, by omega, hS, hle⟩⟩

private def antichainEmbed {m k : Nat} (P : FinPoset m) (e : Fin k → Fin m)
    (S : Fin k → Bool) : DownSet P :=
  ⟨fun x => downClosureBool P e S x k, fun x y hxy hy => by
    have ⟨i, hi, hS, hyi⟩ := (downClosureBool_iff P e S y k).mp hy
    exact (downClosureBool_iff P e S x k).mpr ⟨i, hi, hS, P.le_trans x y (e i) hxy hyi⟩⟩

private theorem antichainEmbed_inj {m k : Nat} (P : FinPoset m) (e : Fin k → Fin m)
    (he : IsAntichain P e) : Function.Injective (antichainEmbed P e) := by
  intro S₁ S₂ hEq
  funext i
  have h1 : (antichainEmbed P e S₁).mem (e i) = S₁ i := by
    dsimp only [antichainEmbed]
    cases hS : S₁ i with
    | true =>
      exact (downClosureBool_iff P e S₁ (e i) k).mpr ⟨i, i.isLt, hS, P.le_refl (e i)⟩
    | false =>
      cases hd : downClosureBool P e S₁ (e i) k with
      | false => rfl
      | true =>
        have ⟨j, _, hSj, hle⟩ := (downClosureBool_iff P e S₁ (e i) k).mp hd
        have hij := he.2 i j hle
        rw [← hij, hS] at hSj
        exact Bool.noConfusion hSj
  have h2 : (antichainEmbed P e S₂).mem (e i) = S₂ i := by
    dsimp only [antichainEmbed]
    cases hS : S₂ i with
    | true =>
      exact (downClosureBool_iff P e S₂ (e i) k).mpr ⟨i, i.isLt, hS, P.le_refl (e i)⟩
    | false =>
      cases hd : downClosureBool P e S₂ (e i) k with
      | false => rfl
      | true =>
        have ⟨j, _, hSj, hle⟩ := (downClosureBool_iff P e S₂ (e i) k).mp hd
        have hij := he.2 i j hle
        rw [← hij, hS] at hSj
        exact Bool.noConfusion hSj
  rw [← h1, ← h2, hEq]

private theorem find_nonfixed {m : Nat} (f : Fin m → Fin m)
    (hne : ¬ ∀ x : Fin m, f x = x) : ∃ x : Fin m, f x ≠ x := by
  let rec scan (k : Nat) (hk : k ≤ m) :
      (∃ x : Fin m, x.val < k ∧ f x ≠ x) ∨ (∀ x : Fin m, x.val < k → f x = x) :=
    match k with
    | 0 => Or.inr (fun x hx => absurd hx (Nat.not_lt_zero _))
    | k + 1 =>
      match scan k (Nat.le_of_succ_le hk) with
      | Or.inl ⟨x, hx, hne'⟩ => Or.inl ⟨x, Nat.lt_succ_of_lt hx, hne'⟩
      | Or.inr hprev =>
        if hfx : f ⟨k, hk⟩ = ⟨k, hk⟩ then
          Or.inr (fun x hx => by
            by_cases hlt : x.val < k
            · exact hprev x hlt
            · have hxeq : x = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
              rw [hxeq]; exact hfx)
        else
          Or.inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, hfx⟩
  match scan m (Nat.le_refl m) with
  | Or.inl ⟨x, _, hne'⟩ => exact ⟨x, hne'⟩
  | Or.inr hall => exact absurd (fun x => hall x x.isLt) hne

private theorem part3 (m : Nat) (P : FinPoset m) :
    (∀ (f : PosetAut P) (x : Fin m), P.le x (f.toFun x) = true → f.toFun x = x) ∧
    (∀ (k : Nat) (e : Fin k → Fin m),
      IsAntichain P e → ∃ ι : (Fin k → Bool) → DownSet P, Function.Injective ι) ∧
    (∀ (n μ : Nat) (G : FinGroup n) (φ : Fin n → LatticeAut P),
      2 ≤ n →
      (∀ g h : Fin n, φ (G.mul g h) = latticeAutComp (φ g) (φ h)) →
      (∀ g : Fin n, φ g = latticeAutId P → g = G.one) →
      (∀ (act : Fin n → PosetAut P),
        (∀ g : Fin n, ∀ p : Fin m,
          (φ g).toFun (principal P p) = principal P ((act g).toFun p)) →
        (∀ p : Fin m,
          (∃ g : Fin n, (act g).toFun p ≠ p) →
          ∃ e : Fin μ → Fin m, Function.Injective e ∧
            ∀ i : Fin μ, ∃ g : Fin n, e i = (act g).toFun p)) →
      ∃ ι : (Fin μ → Bool) → DownSet P, Function.Injective ι) := by
  refine ⟨orbit_antichain_step P, fun k e he => ⟨antichainEmbed P e, antichainEmbed_inj P e he⟩, ?_⟩
  intro n μ G φ hn2 hmul hfaith horbit
  let act : Fin n → PosetAut P := fun g => latticeToAut P (φ g)
  have hact_spec : ∀ g : Fin n, ∀ p : Fin m,
      (φ g).toFun (principal P p) = principal P ((act g).toFun p) :=
    fun g p => latticeToAutFun_spec P (φ g) p
  have hact_mul : ∀ g h : Fin n, act (G.mul g h) = posetAutComp (act g) (act h) := by
    intro g h
    apply posetAut_ext; intro p
    apply principal_inj P
    dsimp only [posetAutComp]
    rw [← hact_spec (G.mul g h) p, hmul g h]
    dsimp only [latticeAutComp]
    rw [hact_spec h p, hact_spec g ((act h).toFun p)]
  have hact_one : act G.one = posetAutId P := by
    apply posetAut_ext; intro p
    have h1 : act (G.mul G.one G.one) = posetAutComp (act G.one) (act G.one) :=
      hact_mul G.one G.one
    rw [G.one_mul] at h1
    have hp := congrArg (fun f : PosetAut P => f.toFun p) h1
    dsimp only [posetAutComp] at hp
    have hp' := congrArg (act G.one).invFun hp
    rw [(act G.one).left_inv, (act G.one).left_inv] at hp'
    exact hp'.symm
  -- Pick g₀ ≠ G.one using 2 ≤ n
  let g₀ : Fin n :=
    if G.one.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hg₀_ne : g₀ ≠ G.one := by
    dsimp only [g₀]
    split
    · rename_i h0
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    · rename_i h0
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact h0 hv.symm
  have hact_g₀_ne : ¬ ∀ p : Fin m, (act g₀).toFun p = p := by
    intro hall
    have hid : act g₀ = posetAutId P := posetAut_ext hall
    have hφid : φ g₀ = latticeAutId P := by
      rw [← autToLattice_latticeToAut P (φ g₀)]
      change autToLattice P (act g₀) = latticeAutId P
      rw [hid]
      apply latticeAut_ext; intro I; apply downSet_ext; intro x; rfl
    exact hg₀_ne (hfaith g₀ hφid)
  have ⟨p, hp⟩ := find_nonfixed (act g₀).toFun hact_g₀_ne
  have ⟨e, he_inj, he_orb⟩ := horbit act hact_spec p ⟨g₀, hp⟩
  have he_anti : IsAntichain P e := by
    refine ⟨he_inj, ?_⟩
    intro i j hle
    have ⟨g₁, hg₁⟩ := he_orb i
    have ⟨g₂, hg₂⟩ := he_orb j
    have hmap : (act (G.mul g₂ (G.inv g₁))).toFun (e i) = e j := by
      rw [hg₁, hg₂]
      have h1 := congrArg (fun f : PosetAut P => f.toFun p)
        (hact_mul (G.mul g₂ (G.inv g₁)) g₁)
      dsimp only [posetAutComp] at h1
      rw [G.mul_assoc, G.inv_mul, G.mul_one] at h1
      exact h1.symm
    have hle' : P.le (e i) ((act (G.mul g₂ (G.inv g₁))).toFun (e i)) = true := by
      rw [hmap]; exact hle
    have heq := orbit_antichain_step P (act (G.mul g₂ (G.inv g₁))) (e i) hle'
    rw [hmap] at heq
    exact he_inj heq.symm
  exact ⟨antichainEmbed P e, antichainEmbed_inj P e he_anti⟩

/-! ### Part 4: Birkhoff's realization theorem (explicit poset of size `n² + 3n`) -/

private inductive BNode (n : Nat) where
  | a (g : Fin n)
  | a' (g : Fin n)
  | c (k : Fin n)
  | b (g h : Fin n)

private def bEncode {n : Nat} : BNode n → Fin (n * n + 3 * n)
  | BNode.a g => ⟨g.val, by have := g.isLt; omega⟩
  | BNode.a' g => ⟨n + g.val, by have := g.isLt; omega⟩
  | BNode.c k => ⟨2 * n + k.val, by have := k.isLt; omega⟩
  | BNode.b g h =>
    ⟨3 * n + g.val * n + h.val, by
      have hg := g.isLt
      have hh := h.isLt
      have hmul : (g.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hg
      have hmul2 : g.val * n + n = (g.val + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]
      omega⟩

private def bDecode {n : Nat} (hn : 1 ≤ n) (x : Fin (n * n + 3 * n)) : BNode n :=
  if h1 : x.val < n then
    BNode.a ⟨x.val, h1⟩
  else if h2 : x.val < 2 * n then
    BNode.a' ⟨x.val - n, by omega⟩
  else if h3 : x.val < 3 * n then
    BNode.c ⟨x.val - 2 * n, by omega⟩
  else
    let t := x.val - 3 * n
    have ht : t < n * n := by omega
    have hq : t / n < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr ht
    have hr : t % n < n := Nat.mod_lt t (by omega)
    BNode.b ⟨t / n, hq⟩ ⟨t % n, hr⟩

private theorem bDecode_bEncode {n : Nat} (hn : 1 ≤ n) (u : BNode n) :
    bDecode hn (bEncode u) = u := by
  cases u with
  | a g =>
    dsimp only [bDecode, bEncode]
    rw [dif_pos g.isLt]
  | a' g =>
    dsimp only [bDecode, bEncode]
    have hg := g.isLt
    rw [dif_neg (by omega), dif_pos (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  | c k =>
    dsimp only [bDecode, bEncode]
    have hk := k.isLt
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  | b g h =>
    dsimp only [bDecode, bEncode]
    have hg := g.isLt
    have hh := h.isLt
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    have hsub : 3 * n + g.val * n + h.val - 3 * n = g.val * n + h.val := by omega
    have hdiv : (g.val * n + h.val) / n = g.val := by
      rw [Nat.mul_comm g.val n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hh, Nat.add_zero]
    have hmod : (g.val * n + h.val) % n = h.val := by
      rw [Nat.mul_comm g.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt hh]
    congr 1
    · exact Fin.ext (by simp only [hsub, hdiv])
    · exact Fin.ext (by simp only [hsub, hmod])

private theorem bEncode_bDecode {n : Nat} (hn : 1 ≤ n) (x : Fin (n * n + 3 * n)) :
    bEncode (bDecode hn x) = x := by
  dsimp only [bDecode]
  split
  · exact Fin.ext rfl
  · split
    · rename_i h1 h2
      exact Fin.ext (by dsimp only [bEncode]; omega)
    · split
      · rename_i h1 h2 h3
        exact Fin.ext (by dsimp only [bEncode]; omega)
      · rename_i h1 h2 h3
        apply Fin.ext
        dsimp only [bEncode]
        have hdm := Nat.div_add_mod (x.val - 3 * n) n
        rw [Nat.mul_comm ((x.val - 3 * n) / n) n]
        omega

private def bLe {n : Nat} (G : FinGroup n) : BNode n → BNode n → Bool
  | BNode.a g₁, BNode.a g₂ => decide (g₁ = g₂)
  | BNode.a g₁, BNode.a' g₂ => decide (g₁ = g₂)
  | BNode.a g₁, BNode.b g₂ h => decide (g₁ = g₂ ∨ g₁ = G.mul g₂ h)
  | BNode.a _, BNode.c _ => true
  | BNode.a' _, BNode.a _ => false
  | BNode.a' g₁, BNode.a' g₂ => decide (g₁ = g₂)
  | BNode.a' g₁, BNode.b g₂ _ => decide (g₁ = g₂)
  | BNode.a' _, BNode.c _ => true
  | BNode.b _ _, BNode.a _ => false
  | BNode.b _ _, BNode.a' _ => false
  | BNode.b g₁ h₁, BNode.b g₂ h₂ => decide (g₁ = g₂ ∧ h₁ = h₂)
  | BNode.b _ h, BNode.c k => decide (h.val ≤ k.val)
  | BNode.c _, BNode.a _ => false
  | BNode.c _, BNode.a' _ => false
  | BNode.c _, BNode.b _ _ => false
  | BNode.c j, BNode.c k => decide (j.val ≤ k.val)

private theorem bLe_refl {n : Nat} (G : FinGroup n) (u : BNode n) : bLe G u u = true := by
  cases u with
  | a g => simp [bLe]
  | a' g => simp [bLe]
  | b g h => simp [bLe]
  | c k => simp [bLe]

private theorem bLe_antisymm {n : Nat} (G : FinGroup n) (u v : BNode n)
    (h1 : bLe G u v = true) (h2 : bLe G v u = true) : u = v := by
  cases u <;> cases v <;> dsimp only [bLe] at h1 h2
  · rw [of_decide_eq_true h1]
  · exact Bool.noConfusion h2
  · exact Bool.noConfusion h2
  · exact Bool.noConfusion h2
  · exact Bool.noConfusion h1
  · rw [of_decide_eq_true h1]
  · exact Bool.noConfusion h2
  · exact Bool.noConfusion h2
  · exact Bool.noConfusion h1
  · exact Bool.noConfusion h1
  · congr 1; exact Fin.ext (Nat.le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2))
  · exact Bool.noConfusion h1
  · exact Bool.noConfusion h1
  · exact Bool.noConfusion h1
  · exact Bool.noConfusion h2
  · have ⟨e1, e2⟩ := of_decide_eq_true h1; rw [e1, e2]

private theorem bLe_trans {n : Nat} (G : FinGroup n) (u v w : BNode n)
    (h1 : bLe G u v = true) (h2 : bLe G v w = true) : bLe G u w = true := by
  cases u <;> cases v <;> cases w <;> dsimp only [bLe] at h1 h2 ⊢
  all_goals first
    | exact Bool.noConfusion h1
    | exact Bool.noConfusion h2
    | rfl
    | (rw [of_decide_eq_true h1]; exact h2)
    | (exact decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
    | (exact decide_eq_true (Or.inl ((of_decide_eq_true h1).trans (of_decide_eq_true h2))))
    | (have ⟨_, e2⟩ := of_decide_eq_true h1; rw [e2]; exact h2)
    | (have ⟨e1, e2⟩ := of_decide_eq_true h1; rw [e1, e2]; exact h2)
    | (have ⟨e1, _⟩ := of_decide_eq_true h2; rw [← e1]; exact h1)
    | (have ⟨e1, e2⟩ := of_decide_eq_true h2; rw [← e1, ← e2]; exact h1)
    | (exact decide_eq_true (Nat.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))

private def birkhoffPoset {n : Nat} (hn : 1 ≤ n) (G : FinGroup n) :
    FinPoset (n * n + 3 * n) :=
  ⟨fun x y => bLe G (bDecode hn x) (bDecode hn y),
   fun x => bLe_refl G (bDecode hn x),
   fun x y h1 h2 => by
     have heq := bLe_antisymm G (bDecode hn x) (bDecode hn y) h1 h2
     calc x = bEncode (bDecode hn x) := (bEncode_bDecode hn x).symm
       _ = bEncode (bDecode hn y) := congrArg bEncode heq
       _ = y := bEncode_bDecode hn y,
   fun x y z h1 h2 => bLe_trans G (bDecode hn x) (bDecode hn y) (bDecode hn z) h1 h2⟩

/-- Left-multiplication action of `x : Fin n` on `BNode n`. -/
private def bLeftNode {n : Nat} (G : FinGroup n) (x : Fin n) : BNode n → BNode n
  | BNode.a g => BNode.a (G.mul x g)
  | BNode.a' g => BNode.a' (G.mul x g)
  | BNode.c k => BNode.c k
  | BNode.b g h => BNode.b (G.mul x g) h

private theorem bLeftNode_mul {n : Nat} (G : FinGroup n) (x y : Fin n) (u : BNode n) :
    bLeftNode G (G.mul x y) u = bLeftNode G x (bLeftNode G y u) := by
  cases u with
  | a g => dsimp only [bLeftNode]; rw [G.mul_assoc]
  | a' g => dsimp only [bLeftNode]; rw [G.mul_assoc]
  | c k => rfl
  | b g h => dsimp only [bLeftNode]; rw [G.mul_assoc]

private theorem bLeftNode_one {n : Nat} (G : FinGroup n) (u : BNode n) :
    bLeftNode G G.one u = u := by
  cases u with
  | a g => dsimp only [bLeftNode]; rw [G.one_mul]
  | a' g => dsimp only [bLeftNode]; rw [G.one_mul]
  | c k => rfl
  | b g h => dsimp only [bLeftNode]; rw [G.one_mul]

private theorem mul_left_inj {n : Nat} (G : FinGroup n) (x : Fin n) {a b : Fin n}
    (h : G.mul x a = G.mul x b) : a = b := by
  have h1 := congrArg (G.mul (G.inv x)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem bLeftNode_le {n : Nat} (G : FinGroup n) (x : Fin n) (u v : BNode n) :
    bLe G (bLeftNode G x u) (bLeftNode G x v) = bLe G u v := by
  cases u <;> cases v <;> dsimp only [bLeftNode, bLe]
  all_goals first
    | rfl
    | (apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, decide_eq_true_eq]
       exact ⟨fun h => mul_left_inj G x h, fun h => by rw [h]⟩)
    | (apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, decide_eq_true_eq]
       constructor
       · rintro (h | h)
         · exact Or.inl (mul_left_inj G x h)
         · rw [G.mul_assoc] at h; exact Or.inr (mul_left_inj G x h)
       · rintro (h | h)
         · exact Or.inl (by rw [h])
         · rw [h, G.mul_assoc]; exact Or.inr rfl)
    | (apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, decide_eq_true_eq]
       exact ⟨fun ⟨h1, h2⟩ => ⟨mul_left_inj G x h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by rw [h1], h2⟩⟩)

private def bLeftAut {n : Nat} (hn : 1 ≤ n) (G : FinGroup n) (x : Fin n) :
    PosetAut (birkhoffPoset hn G) :=
  ⟨fun u => bEncode (bLeftNode G x (bDecode hn u)),
   fun u => bEncode (bLeftNode G (G.inv x) (bDecode hn u)),
   fun u => by
     rw [bDecode_bEncode, ← bLeftNode_mul, G.inv_mul, bLeftNode_one, bEncode_bDecode],
   fun u => by
     rw [bDecode_bEncode, ← bLeftNode_mul, G.mul_inv, bLeftNode_one, bEncode_bDecode],
   fun u v => by
     dsimp only [birkhoffPoset]
     rw [bDecode_bEncode, bDecode_bEncode, bLeftNode_le]⟩

/-- Strict order on `BNode n`. -/
private def bLt {n : Nat} (G : FinGroup n) (u v : BNode n) : Prop :=
  bLe G u v = true ∧ u ≠ v

private def isMinB {n : Nat} (G : FinGroup n) (u : BNode n) : Prop :=
  ∀ y : BNode n, ¬ bLt G y u

private def isL1B {n : Nat} (G : FinGroup n) (u : BNode n) : Prop :=
  (∃ y : BNode n, bLt G y u) ∧ ∀ y : BNode n, bLt G y u → isMinB G y

private def isL2B {n : Nat} (G : FinGroup n) (u : BNode n) : Prop :=
  (∃ y : BNode n, bLt G y u ∧ isL1B G y) ∧
  ∀ y : BNode n, bLt G y u → isMinB G y ∨ isL1B G y

private def isSpineB {n : Nat} (G : FinGroup n) (u : BNode n) : Prop :=
  ∃ y : BNode n, bLt G y u ∧ isL2B G y

private theorem isMinB_iff {n : Nat} (hn : 1 ≤ n) (G : FinGroup n) (u : BNode n) :
    isMinB G u ↔ ∃ g : Fin n, u = BNode.a g := by
  cases u with
  | a g =>
    constructor
    · intro _; exact ⟨g, rfl⟩
    · intro _ y ⟨hle, hne⟩
      cases y <;> dsimp only [bLe] at hle
      · exact hne (congrArg BNode.a (of_decide_eq_true hle))
      · exact Bool.noConfusion hle
      · exact Bool.noConfusion hle
      · exact Bool.noConfusion hle
  | a' g =>
    constructor
    · intro h
      exact False.elim (h (BNode.a g) ⟨by simp [bLe], fun heq => nomatch heq⟩)
    · rintro ⟨_, h⟩; exact nomatch h
  | b g h =>
    constructor
    · intro hm
      exact False.elim (hm (BNode.a' g) ⟨by simp [bLe], fun heq => nomatch heq⟩)
    · rintro ⟨_, h⟩; exact nomatch h
  | c k =>
    constructor
    · intro hm
      exact False.elim (hm (BNode.a ⟨0, hn⟩) ⟨rfl, fun heq => nomatch heq⟩)
    · rintro ⟨_, h⟩; exact nomatch h

private theorem isL1B_iff {n : Nat} (hn : 1 ≤ n) (G : FinGroup n) (u : BNode n) :
    isL1B G u ↔ ∃ g : Fin n, u = BNode.a' g := by
  cases u with
  | a g =>
    constructor
    · rintro ⟨⟨y, hy⟩, _⟩
      exact False.elim (((isMinB_iff hn G (BNode.a g)).mpr ⟨g, rfl⟩) y hy)
    · rintro ⟨_, h⟩; exact nomatch h
  | a' g =>
    constructor
    · intro _; exact ⟨g, rfl⟩
    · intro _
      refine ⟨⟨BNode.a g, by simp [bLe], fun h => nomatch h⟩, ?_⟩
      intro y ⟨hle, hne⟩
      cases y <;> dsimp only [bLe] at hle
      · exact (isMinB_iff hn G _).mpr ⟨_, rfl⟩
      · exact absurd (congrArg BNode.a' (of_decide_eq_true hle)) hne
      · exact Bool.noConfusion hle
      · exact Bool.noConfusion hle
  | b g h =>
    constructor
    · rintro ⟨_, hall⟩
      have hmin := hall (BNode.a' g) ⟨by simp [bLe], fun heq => nomatch heq⟩
      have ⟨_, heq⟩ := (isMinB_iff hn G _).mp hmin
      exact nomatch heq
    · rintro ⟨_, h⟩; exact nomatch h
  | c k =>
    constructor
    · rintro ⟨_, hall⟩
      have hmin := hall (BNode.a' ⟨0, hn⟩) ⟨rfl, fun heq => nomatch heq⟩
      have ⟨_, heq⟩ := (isMinB_iff hn G _).mp hmin
      exact nomatch heq
    · rintro ⟨_, h⟩; exact nomatch h

private theorem isL2B_iff {n : Nat} (hn : 1 ≤ n) (G : FinGroup n) (u : BNode n) :
    isL2B G u ↔ ∃ g h : Fin n, u = BNode.b g h := by
  cases u with
  | a g =>
    constructor
    · rintro ⟨⟨y, hy, _⟩, _⟩
      exact False.elim (((isMinB_iff hn G (BNode.a g)).mpr ⟨g, rfl⟩) y hy)
    · rintro ⟨_, _, h⟩; exact nomatch h
  | a' g =>
    constructor
    · rintro ⟨⟨y, hy, hy1⟩, _⟩
      have hmin := ((isL1B_iff hn G (BNode.a' g)).mpr ⟨g, rfl⟩).2 y hy
      have ⟨_, heq1⟩ := (isMinB_iff hn G y).mp hmin
      have ⟨_, heq2⟩ := (isL1B_iff hn G y).mp hy1
      rw [heq1] at heq2; exact nomatch heq2
    · rintro ⟨_, _, h⟩; exact nomatch h
  | b g h =>
    constructor
    · intro _; exact ⟨g, h, rfl⟩
    · intro _
      refine ⟨⟨BNode.a' g, ⟨by simp [bLe], fun heq => nomatch heq⟩,
        (isL1B_iff hn G _).mpr ⟨g, rfl⟩⟩, ?_⟩
      intro y ⟨hle, hne⟩
      cases y <;> dsimp only [bLe] at hle
      · exact Or.inl ((isMinB_iff hn G _).mpr ⟨_, rfl⟩)
      · exact Or.inr ((isL1B_iff hn G _).mpr ⟨_, rfl⟩)
      · exact Bool.noConfusion hle
      · have ⟨e1, e2⟩ := of_decide_eq_true hle
        exact absurd (by rw [e1, e2]) hne
  | c k =>
    constructor
    · rintro ⟨_, hall⟩
      have hlt : bLt G (BNode.b ⟨0, hn⟩ ⟨0, hn⟩) (BNode.c k) :=
        ⟨decide_eq_true (Nat.zero_le k.val), fun heq => nomatch heq⟩
      cases hall _ hlt with
      | inl hm => have ⟨_, heq⟩ := (isMinB_iff hn G _).mp hm; exact nomatch heq
      | inr h1 => have ⟨_, heq⟩ := (isL1B_iff hn G _).mp h1; exact nomatch heq
    · rintro ⟨_, _, h⟩; exact nomatch h

private theorem isSpineB_iff {n : Nat} (hn : 1 ≤ n) (G : FinGroup n) (u : BNode n) :
    isSpineB G u ↔ ∃ k : Fin n, u = BNode.c k := by
  cases u with
  | a g =>
    constructor
    · rintro ⟨y, hy, _⟩; exact False.elim (((isMinB_iff hn G _).mpr ⟨g, rfl⟩) y hy)
    · rintro ⟨_, h⟩; exact nomatch h
  | a' g =>
    constructor
    · rintro ⟨y, hy, hy2⟩
      have hmin := ((isL1B_iff hn G _).mpr ⟨g, rfl⟩).2 y hy
      have ⟨_, h1⟩ := (isMinB_iff hn G y).mp hmin
      have ⟨_, _, h2⟩ := (isL2B_iff hn G y).mp hy2
      rw [h1] at h2; exact nomatch h2
    · rintro ⟨_, h⟩; exact nomatch h
  | b g h =>
    constructor
    · rintro ⟨y, hy, hy2⟩
      have hor := ((isL2B_iff hn G _).mpr ⟨g, h, rfl⟩).2 y hy
      have ⟨_, _, h2⟩ := (isL2B_iff hn G y).mp hy2
      cases hor with
      | inl hm => have ⟨_, h1⟩ := (isMinB_iff hn G y).mp hm; rw [h1] at h2; exact nomatch h2
      | inr h1 => have ⟨_, h1'⟩ := (isL1B_iff hn G y).mp h1; rw [h1'] at h2; exact nomatch h2
    · rintro ⟨_, h⟩; exact nomatch h
  | c k =>
    constructor
    · intro _; exact ⟨k, rfl⟩
    · intro _
      exact ⟨BNode.b ⟨0, hn⟩ ⟨0, hn⟩,
        ⟨decide_eq_true (Nat.zero_le k.val), fun heq => nomatch heq⟩,
        (isL2B_iff hn G _).mpr ⟨⟨0, hn⟩, ⟨0, hn⟩, rfl⟩⟩

private theorem birkhoff_aut_surj {n : Nat} (hn : 1 ≤ n) (G : FinGroup n)
    (f : PosetAut (birkhoffPoset hn G)) :
    ∃ x : Fin n, bLeftAut hn G x = f := by
  let fn : BNode n → BNode n := fun u => bDecode hn (f.toFun (bEncode u))
  let fnInv : BNode n → BNode n := fun u => bDecode hn (f.invFun (bEncode u))
  have hfn_left : ∀ u, fnInv (fn u) = u := fun u => by
    dsimp only [fn, fnInv]; rw [bEncode_bDecode, f.left_inv, bDecode_bEncode]
  have hfn_right : ∀ u, fn (fnInv u) = u := fun u => by
    dsimp only [fn, fnInv]; rw [bEncode_bDecode, f.right_inv, bDecode_bEncode]
  have hfn_le : ∀ u v, bLe G (fn u) (fn v) = bLe G u v := fun u v => by
    dsimp only [fn]
    have h := f.map_le (bEncode u) (bEncode v)
    dsimp only [birkhoffPoset] at h
    rw [bDecode_bEncode, bDecode_bEncode] at h
    exact h
  have hfn_lt : ∀ u v, bLt G (fn u) (fn v) ↔ bLt G u v := fun u v => by
    dsimp only [bLt]
    rw [hfn_le]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 (congrArg fn h)⟩,
           fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 (by
             have h' := congrArg fnInv h; rw [hfn_left, hfn_left] at h'; exact h')⟩⟩
  have hfn_min : ∀ u, isMinB G (fn u) ↔ isMinB G u := fun u => by
    dsimp only [isMinB]
    exact ⟨fun h y hy => h (fn y) ((hfn_lt y u).mpr hy),
           fun h y hy => h (fnInv y) ((hfn_lt (fnInv y) u).mp (by rw [hfn_right]; exact hy))⟩
  have hfn_L1 : ∀ u, isL1B G (fn u) ↔ isL1B G u := fun u => by
    dsimp only [isL1B]
    constructor
    · rintro ⟨⟨y, hy⟩, hall⟩
      refine ⟨⟨fnInv y, (hfn_lt (fnInv y) u).mp (by rw [hfn_right]; exact hy)⟩, ?_⟩
      intro z hz
      exact (hfn_min z).mp (hall (fn z) ((hfn_lt z u).mpr hz))
    · rintro ⟨⟨y, hy⟩, hall⟩
      refine ⟨⟨fn y, (hfn_lt y u).mpr hy⟩, ?_⟩
      intro z hz
      have hz' := (hfn_lt (fnInv z) u).mp (by rw [hfn_right]; exact hz)
      have hmin := (hfn_min (fnInv z)).mpr (hall (fnInv z) hz')
      rw [hfn_right] at hmin
      exact hmin
  have hfn_L2 : ∀ u, isL2B G (fn u) ↔ isL2B G u := fun u => by
    dsimp only [isL2B]
    constructor
    · rintro ⟨⟨y, hy, hy1⟩, hall⟩
      refine ⟨⟨fnInv y, (hfn_lt (fnInv y) u).mp (by rw [hfn_right]; exact hy),
        (hfn_L1 (fnInv y)).mp (by rw [hfn_right]; exact hy1)⟩, ?_⟩
      intro z hz
      cases hall (fn z) ((hfn_lt z u).mpr hz) with
      | inl hm => exact Or.inl ((hfn_min z).mp hm)
      | inr h1 => exact Or.inr ((hfn_L1 z).mp h1)
    · rintro ⟨⟨y, hy, hy1⟩, hall⟩
      refine ⟨⟨fn y, (hfn_lt y u).mpr hy, (hfn_L1 y).mpr hy1⟩, ?_⟩
      intro z hz
      have hz' := (hfn_lt (fnInv z) u).mp (by rw [hfn_right]; exact hz)
      cases hall (fnInv z) hz' with
      | inl hm =>
        have h := (hfn_min (fnInv z)).mpr hm; rw [hfn_right] at h; exact Or.inl h
      | inr h1 =>
        have h := (hfn_L1 (fnInv z)).mpr h1; rw [hfn_right] at h; exact Or.inr h
  have hfn_spine : ∀ u, isSpineB G (fn u) ↔ isSpineB G u := fun u => by
    dsimp only [isSpineB]
    constructor
    · rintro ⟨y, hy, hy2⟩
      exact ⟨fnInv y, (hfn_lt (fnInv y) u).mp (by rw [hfn_right]; exact hy),
        (hfn_L2 (fnInv y)).mp (by rw [hfn_right]; exact hy2)⟩
    · rintro ⟨y, hy, hy2⟩
      exact ⟨fn y, (hfn_lt y u).mpr hy, (hfn_L2 y).mpr hy2⟩
  -- 1. Spine is fixed pointwise by strong induction on k.val
  have hfix_c : ∀ (k : Nat) (hk : k < n), fn (BNode.c ⟨k, hk⟩) = BNode.c ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have ⟨j, hj⟩ := (isSpineB_iff hn G _).mp
        ((hfn_spine (BNode.c ⟨0, hk⟩)).mpr ((isSpineB_iff hn G _).mpr ⟨⟨0, hk⟩, rfl⟩))
      rw [hj]
      congr 1; apply Fin.ext
      cases hval : j.val with
      | zero => rfl
      | succ r =>
        exfalso
        have hlt : bLt G (BNode.c ⟨0, hk⟩) (fn (BNode.c ⟨0, hk⟩)) := by
          rw [hj]
          exact ⟨decide_eq_true (Nat.zero_le j.val),
            fun heq => by
              have hv := congrArg (fun u => match u with | BNode.c m => m.val | _ => 0) heq
              dsimp only at hv; omega⟩
        have hlt' := (hfn_lt (fnInv (BNode.c ⟨0, hk⟩)) (BNode.c ⟨0, hk⟩)).mp
          (by rw [hfn_right]; exact hlt)
        have ⟨m, hm⟩ := (isSpineB_iff hn G _).mp
          ((hfn_spine (fnInv (BNode.c ⟨0, hk⟩))).mp (by
            rw [hfn_right]; exact (isSpineB_iff hn G _).mpr ⟨⟨0, hk⟩, rfl⟩))
        rw [hm] at hlt'
        have hle : m.val ≤ 0 := of_decide_eq_true hlt'.1
        have hne := hlt'.2
        have hm0 : m = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega)
        exact hne (congrArg BNode.c hm0)
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hprev := ih hk'
      have ⟨j, hj⟩ := (isSpineB_iff hn G _).mp
        ((hfn_spine (BNode.c ⟨k + 1, hk⟩)).mpr ((isSpineB_iff hn G _).mpr ⟨⟨k + 1, hk⟩, rfl⟩))
      rw [hj]
      congr 1; apply Fin.ext
      have hgt : k < j.val := by
        have hlt1 : bLt G (BNode.c ⟨k, hk'⟩) (BNode.c ⟨k + 1, hk⟩) :=
          ⟨decide_eq_true (Nat.le_succ k), fun heq => by
            have hv := congrArg (fun u => match u with | BNode.c m => m.val | _ => 0) heq
            dsimp only at hv; omega⟩
        have hlt2 := (hfn_lt _ _).mpr hlt1
        rw [hprev, hj] at hlt2
        have hle : k ≤ j.val := of_decide_eq_true hlt2.1
        have hne : k ≠ j.val := fun heq => hlt2.2 (congrArg BNode.c (Fin.ext heq))
        omega
      by_cases heq : j.val = k + 1
      · exact heq
      · exfalso
        have hlt_mid : bLt G (BNode.c ⟨k + 1, hk⟩) (fn (BNode.c ⟨k + 1, hk⟩)) := by
          rw [hj]
          exact ⟨decide_eq_true (show k + 1 ≤ j.val by omega),
            fun h => heq (congrArg (fun u => match u with | BNode.c m => m.val | _ => 0) h).symm⟩
        have hlt_inv := (hfn_lt (fnInv (BNode.c ⟨k + 1, hk⟩)) (BNode.c ⟨k + 1, hk⟩)).mp
          (by rw [hfn_right]; exact hlt_mid)
        have ⟨m, hm⟩ := (isSpineB_iff hn G _).mp
          ((hfn_spine (fnInv (BNode.c ⟨k + 1, hk⟩))).mp (by
            rw [hfn_right]; exact (isSpineB_iff hn G _).mpr ⟨⟨k + 1, hk⟩, rfl⟩))
        have hgt_inv : bLt G (BNode.c ⟨k, hk'⟩) (BNode.c ⟨k + 1, hk⟩) :=
          ⟨decide_eq_true (Nat.le_succ k), fun h => by
            have hv := congrArg (fun u => match u with | BNode.c m => m.val | _ => 0) h
            dsimp only at hv; omega⟩
        have hgt_inv2 := (hfn_lt (BNode.c ⟨k, hk'⟩) (fnInv (BNode.c ⟨k + 1, hk⟩))).mp
          (by rw [hprev, hfn_right]; exact hgt_inv)
        rw [hm] at hlt_inv hgt_inv2
        have hle1 : m.val ≤ k + 1 := of_decide_eq_true hlt_inv.1
        have hne1 : m.val ≠ k + 1 := fun h => hlt_inv.2 (congrArg BNode.c (Fin.ext h))
        have hle2 : k ≤ m.val := of_decide_eq_true hgt_inv2.1
        have hne2 : k ≠ m.val := fun h => hgt_inv2.2 (congrArg BNode.c (Fin.ext h))
        omega
  -- 2. Extract permutation σ on Layer A
  have hA : ∀ g : Fin n, ∃ g' : Fin n, fn (BNode.a g) = BNode.a g' := fun g =>
    (isMinB_iff hn G _).mp ((hfn_min (BNode.a g)).mpr ((isMinB_iff hn G _).mpr ⟨g, rfl⟩))
  -- 3. Layer A' follows σ
  have hA' : ∀ g g' : Fin n, fn (BNode.a g) = BNode.a g' → fn (BNode.a' g) = BNode.a' g' := by
    intro g g' hgg'
    have ⟨g'', hg''⟩ := (isL1B_iff hn G _).mp
      ((hfn_L1 (BNode.a' g)).mpr ((isL1B_iff hn G _).mpr ⟨g, rfl⟩))
    have hle := hfn_le (BNode.a g) (BNode.a' g)
    rw [hgg', hg''] at hle
    dsimp only [bLe] at hle
    simp only [decide_true] at hle
    rw [hg'', of_decide_eq_true hle]
  -- 4. Layer B maps (g, h) to (g', h) where fn (a g) = a g'
  have hB : ∀ g g' h : Fin n, fn (BNode.a g) = BNode.a g' →
      fn (BNode.b g h) = BNode.b g' h := by
    intro g g' h hgg'
    have ⟨g₂, h₂, hgh⟩ := (isL2B_iff hn G _).mp
      ((hfn_L2 (BNode.b g h)).mpr ((isL2B_iff hn G _).mpr ⟨g, h, rfl⟩))
    have hle1 := hfn_le (BNode.a' g) (BNode.b g h)
    rw [hA' g g' hgg', hgh] at hle1
    dsimp only [bLe] at hle1
    simp only [decide_true] at hle1
    have hg2 : g' = g₂ := of_decide_eq_true hle1
    have hle2 := hfn_le (BNode.b g h) (BNode.c h)
    rw [hgh, hfix_c h.val h.isLt] at hle2
    dsimp only [bLe] at hle2
    have hh2_le : h₂.val ≤ h.val := by
      have ht : decide (h.val ≤ h.val) = true := decide_eq_true (Nat.le_refl _)
      rw [ht] at hle2
      exact of_decide_eq_true hle2
    have hle3 := hfn_le (BNode.b g h) (BNode.c h₂)
    rw [hgh, hfix_c h₂.val h₂.isLt] at hle3
    dsimp only [bLe] at hle3
    have hh_le : h.val ≤ h₂.val := by
      have ht : decide (h₂.val ≤ h₂.val) = true := decide_eq_true (Nat.le_refl _)
      rw [ht] at hle3
      exact of_decide_eq_true hle3.symm
    have hh2 : h₂ = h := Fin.ext (Nat.le_antisymm hh2_le hh_le)
    rw [hgh, ← hg2, hh2]
  -- 5. Take x := σ(1), show fn (a h) = a (x * h) for all h
  have ⟨x, hx⟩ := hA G.one
  have hσ_mul : ∀ h : Fin n, fn (BNode.a h) = BNode.a (G.mul x h) := by
    intro h
    by_cases h1 : h = G.one
    · rw [h1, G.mul_one]; exact hx
    · have ⟨y, hy⟩ := hA h
      have hle := hfn_le (BNode.a h) (BNode.b G.one h)
      rw [hy, hB G.one x h hx] at hle
      dsimp only [bLe] at hle
      have hrhs : decide (h = G.one ∨ h = G.mul G.one h) = true :=
        decide_eq_true (Or.inr (G.one_mul h).symm)
      rw [hrhs] at hle
      cases of_decide_eq_true hle with
      | inl hyx =>
        exfalso
        have heq : fn (BNode.a h) = fn (BNode.a G.one) := by rw [hy, hx, hyx]
        have heq' := congrArg fnInv heq
        rw [hfn_left, hfn_left] at heq'
        exact h1 (BNode.a.inj heq')
      | inr hyxh =>
        rw [hy, hyxh]
  -- 6. Conclude bLeftAut hn G x = f
  refine ⟨x, ?_⟩
  apply posetAut_ext; intro u
  have hnode : bLeftNode G x (bDecode hn u) = fn (bDecode hn u) := by
    cases hdu : bDecode hn u with
    | a g => dsimp only [bLeftNode]; exact (hσ_mul g).symm
    | a' g => dsimp only [bLeftNode]; exact (hA' g (G.mul x g) (hσ_mul g)).symm
    | c k => dsimp only [bLeftNode]; exact (hfix_c k.val k.isLt).symm
    | b g h => dsimp only [bLeftNode]; exact (hB g (G.mul x g) h (hσ_mul g)).symm
  dsimp only [bLeftAut]
  rw [hnode]
  dsimp only [fn]
  rw [bEncode_bDecode, bEncode_bDecode]

private theorem part4 (n : Nat) (G : FinGroup n) (hn : 1 ≤ n) :
    ∃ (P : FinPoset (n * n + 3 * n)) (ψ : Fin n → LatticeAut P),
      IsBijective ψ ∧
      ψ G.one = latticeAutId P ∧
      ∀ g h : Fin n, ψ (G.mul g h) = latticeAutComp (ψ g) (ψ h) := by
  let P := birkhoffPoset hn G
  let ψ : Fin n → LatticeAut P := fun g => autToLattice P (bLeftAut hn G g)
  refine ⟨P, ψ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro g₁ g₂ hEq
    have hp := congrArg (fun Ψ : LatticeAut P => Ψ.toFun (principal P (bEncode (BNode.a G.one)))) hEq
    dsimp only [ψ] at hp
    rw [autToLattice_principal, autToLattice_principal] at hp
    have h1 := principal_inj P hp
    dsimp only [bLeftAut] at h1
    rw [bDecode_bEncode] at h1
    dsimp only [bLeftNode] at h1
    have h2 := congrArg (bDecode hn) h1
    rw [bDecode_bEncode, bDecode_bEncode] at h2
    have h3 := BNode.a.inj h2
    rw [G.mul_one, G.mul_one] at h3
    exact h3
  · intro Ψ
    have ⟨x, hx⟩ := birkhoff_aut_surj hn G (latticeToAut P Ψ)
    refine ⟨x, ?_⟩
    dsimp only [ψ]
    rw [hx, autToLattice_latticeToAut]
  · dsimp only [ψ]
    have hid : bLeftAut hn G G.one = posetAutId P := by
      apply posetAut_ext; intro u
      dsimp only [bLeftAut, posetAutId]
      rw [bLeftNode_one, bEncode_bDecode]
    rw [hid]
    apply latticeAut_ext; intro I; apply downSet_ext; intro u; rfl
  · intro g h
    dsimp only [ψ]
    have hcomp : bLeftAut hn G (G.mul g h) = posetAutComp (bLeftAut hn G g) (bLeftAut hn G h) := by
      apply posetAut_ext; intro u
      dsimp only [bLeftAut, posetAutComp]
      rw [bDecode_bEncode, bLeftNode_mul]
    rw [hcomp]
    apply latticeAut_ext; intro I; apply downSet_ext; intro u; rfl

/-! ### Part 5: Sharpness on the `k`-element antichain -/

private theorem part5 (k : Nat) :
    (∃ α : DownSet (antichainPoset k) → (Fin k → Bool), IsBijective α) ∧
    (∃ β : PosetAut (antichainPoset k) → LatticeAut (antichainPoset k),
      IsBijective β) := by
  have ⟨Φ, hΦ, _, _⟩ := (part2 k (antichainPoset k)).2
  refine ⟨⟨fun I => I.mem, ?_, ?_⟩, Φ, hΦ⟩
  · intro A B hAB
    exact downSet_ext (fun x => congrFun hAB x)
  · intro f
    refine ⟨⟨f, fun x y hxy hy => ?_⟩, rfl⟩
    dsimp only [antichainPoset] at hxy
    rw [of_decide_eq_true hxy]
    exact hy

theorem main_proof : type_of% @OMA.S_mo_369606.main :=
  ⟨part1, part2, part3, part4, part5⟩

end OMA.P_mo_369606

theorem OMA.solution : type_of% @OMA.S_mo_369606.main :=
  OMA.P_mo_369606.main_proof
