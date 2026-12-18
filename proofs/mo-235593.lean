import OMAStatements.S_mo_235593

/-!
# Proof of MathOverflow 235593: The homotopy type of `Map_{Bρ}(BS¹, BG)`

First-principles constructive proof (zero `Classical.choice`, zero `Quot.sound`) of
`OMA.S_mo_235593.main`.
-/

namespace OMA.P_mo_235593

open OMA.S_mo_235593

universe u

/-! ## 1. Universal Classifying-Groupoid Adjoint Equivalence -/

private theorem part1_gpd_equiv (H G : Grp.{u}) (ρ : GrpHom H G) :
    IsGpdEquiv (adjEvalFun ρ) ∧
    (∀ (c : (centralizerGrp ρ).Car) (h : H.Car),
      (centMulHom ρ).fn (c, h) =
        G.mul (@GpdFunctor.map _ _ (adjEvalFun ρ) PUnit.unit PUnit.unit c).1
              (@GpdFunctor.map _ _ (deloopFun ρ) PUnit.unit PUnit.unit h)) ∧
    Nonempty (GrpIso (centralizerGrp ρ) (autGrp (mapGpd H G) ρ)) ∧
    (∀ φ ψ : GrpHom H G, Nonempty ((mapGpd H G).Hom φ ψ) ↔ AreConjugateHoms φ ψ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- IsGpdEquiv (adjEvalFun ρ)
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ f g hfg
      exact Subtype.ext (congrArg (fun x : (mapGpd H G).Hom ρ ρ => x.1) hfg)
    · intro _ _ k
      exact ⟨⟨k.1, fun h => (k.2 h).symm⟩, Subtype.ext rfl⟩
    · intro Y
      exact ⟨PUnit.unit, Y.2⟩
  · -- Compatibility with centMulHom
    intro _ _
    rfl
  · -- Group isomorphism C_G(ρ) ≅ Aut_{Map(BH, BG)}(ρ)
    exact ⟨{
      toHom := { fn := fun c => ⟨c.1, fun h => (c.2 h).symm⟩, map_mul := fun _ _ => rfl }
      invHom := { fn := fun α => ⟨α.1, fun h => (α.2 h).symm⟩, map_mul := fun _ _ => rfl }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩
  · -- Connectedness in Map(BH, BG) iff conjugate homomorphisms
    intro φ ψ
    exact ⟨fun ⟨⟨g, hg⟩⟩ => ⟨g, hg⟩, fun ⟨g, hg⟩ => ⟨⟨g, hg⟩⟩⟩

/-! ## 2. Canonical Inclusion `K× ↪ GL₂(K)` (`U(1) ↪ U(2)` Algebraic Model) -/

private theorem k_add_zero {K : Type} (F : KField K) (x : K) : F.add x F.zero = x :=
  (F.add_comm x F.zero).trans (F.zero_add x)

private theorem k_neg_add {K : Type} (F : KField K) (x : K) : F.add (F.neg x) x = F.zero :=
  (F.add_comm (F.neg x) x).trans (F.add_neg x)

private theorem k_add_left_cancel {K : Type} (F : KField K) {a b c : K}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, k_neg_add F a, F.zero_add, F.zero_add] at h1
  exact h1

private theorem k_mul_zero {K : Type} (F : KField K) (x : K) : F.mul x F.zero = F.zero := by
  have h : F.add (F.mul x F.zero) (F.mul x F.zero) = F.add (F.mul x F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, k_add_zero]
  exact k_add_left_cancel F h

private theorem k_zero_mul {K : Type} (F : KField K) (x : K) : F.mul F.zero x = F.zero :=
  (F.mul_comm F.zero x).trans (k_mul_zero F x)

private theorem k_mul_one {K : Type} (F : KField K) (x : K) : F.mul x F.one = x :=
  (F.mul_comm x F.one).trans (F.one_mul x)

private theorem k_inv_mul {K : Type} (F : KField K) (x : K) (hx : x ≠ F.zero) :
    F.mul (F.inv x) x = F.one :=
  (F.mul_comm (F.inv x) x).trans (F.mul_inv x hx)

private theorem k_right_distrib {K : Type} (F : KField K) (x y z : K) :
    F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]

private theorem k_mul_neg {K : Type} (F : KField K) (x y : K) :
    F.mul x (F.neg y) = F.neg (F.mul x y) := by
  have h : F.add (F.mul x y) (F.mul x (F.neg y)) = F.add (F.mul x y) (F.neg (F.mul x y)) := by
    rw [← F.left_distrib, F.add_neg, k_mul_zero, F.add_neg]
  exact k_add_left_cancel F h

private theorem k_neg_mul {K : Type} (F : KField K) (x y : K) :
    F.mul (F.neg x) y = F.neg (F.mul x y) := by
  rw [F.mul_comm, k_mul_neg, F.mul_comm]

private theorem k_mul_eq_self_zero {K : Type} (F : KField K) {u x : K}
    (hu1 : u ≠ F.one) (h : F.mul u x = x) : x = F.zero := by
  have hd_ne : F.add u (F.neg F.one) ≠ F.zero := by
    intro hz
    have h1 := congrArg (fun z => F.add z F.one) hz
    rw [F.add_assoc, k_neg_add, k_add_zero, F.zero_add] at h1
    exact hu1 h1
  have hprod : F.mul (F.add u (F.neg F.one)) x = F.zero := by
    rw [k_right_distrib, h, k_neg_mul, F.one_mul, F.add_neg]
  calc x = F.mul F.one x := (F.one_mul x).symm
    _ = F.mul (F.mul (F.inv (F.add u (F.neg F.one))) (F.add u (F.neg F.one))) x := by
          rw [k_inv_mul F _ hd_ne]
    _ = F.mul (F.inv (F.add u (F.neg F.one))) (F.mul (F.add u (F.neg F.one)) x) := F.mul_assoc _ _ _
    _ = F.mul (F.inv (F.add u (F.neg F.one))) F.zero := by rw [hprod]
    _ = F.zero := k_mul_zero F _

private theorem k_ne_zero_of_mul_one {K : Type} (F : KField K) {x y : K}
    (h : F.mul x y = F.one) : x ≠ F.zero := by
  intro hx
  rw [hx, k_zero_mul] at h
  exact F.zero_ne_one h

private theorem mat2_assoc {K : Type} (F : KField K) (A B C : Mat2 K) :
    mat2Mul F (mat2Mul F A B) C = mat2Mul F A (mat2Mul F B C) := by
  have entry : ∀ p q r s t u v w : K,
      F.add (F.mul (F.add (F.mul p q) (F.mul r s)) t) (F.mul (F.add (F.mul p u) (F.mul r v)) w) =
      F.add (F.mul p (F.add (F.mul q t) (F.mul u w))) (F.mul r (F.add (F.mul s t) (F.mul v w))) := by
    intro p q r s t u v w
    rw [k_right_distrib, k_right_distrib, F.left_distrib, F.left_distrib,
        F.mul_assoc, F.mul_assoc, F.mul_assoc, F.mul_assoc,
        F.add_assoc, F.add_assoc]
    congr 1
    rw [← F.add_assoc (F.mul r (F.mul s t)), F.add_comm (F.mul r (F.mul s t)), F.add_assoc]
  cases A; cases B; cases C
  dsimp only [mat2Mul]
  exact congr (congr (congr (congrArg Mat2.mk (entry _ _ _ _ _ _ _ _)) (entry _ _ _ _ _ _ _ _))
    (entry _ _ _ _ _ _ _ _)) (entry _ _ _ _ _ _ _ _)

private theorem mat2_one_mul {K : Type} (F : KField K) (A : Mat2 K) :
    mat2Mul F (mat2One F) A = A := by
  cases A
  simp only [mat2Mul, mat2One, F.one_mul, k_zero_mul, k_add_zero, F.zero_add]

private theorem mat2_mul_one {K : Type} (F : KField K) (A : Mat2 K) :
    mat2Mul F A (mat2One F) = A := by
  cases A
  simp only [mat2Mul, mat2One, k_mul_one, k_mul_zero, k_add_zero, F.zero_add]

private theorem gl2_ext {K : Type} (F : KField K) {x y : GL2Elem F} (hm : x.mat = y.mat) :
    x = y := by
  have hi : x.invMat = y.invMat := by
    calc x.invMat = mat2Mul F x.invMat (mat2One F) := (mat2_mul_one F x.invMat).symm
      _ = mat2Mul F x.invMat (mat2Mul F y.mat y.invMat) := by rw [y.mul_inv_eq]
      _ = mat2Mul F (mat2Mul F x.invMat x.mat) y.invMat := by rw [← mat2_assoc, ← hm]
      _ = mat2Mul F (mat2One F) y.invMat := by rw [x.inv_mul_eq]
      _ = y.invMat := mat2_one_mul F y.invMat
  cases x; cases y; dsimp only at hm hi; subst hm; subst hi; rfl

private theorem centralizer_diag_entries {K : Type} (F : KField K) {u : K}
    (hu0 : u ≠ F.zero) (hu1 : u ≠ F.one) (M : (centralizerGrp (diagIncl F)).Car) :
    M.1.mat.b = F.zero ∧ M.1.mat.c = F.zero ∧ M.1.mat.a ≠ F.zero ∧ M.1.mat.d ≠ F.zero := by
  have hcomm := congrArg GL2Elem.mat (M.2 ⟨u, hu0⟩)
  change mat2Mul F M.1.mat ⟨u, F.zero, F.zero, F.one⟩ =
    mat2Mul F ⟨u, F.zero, F.zero, F.one⟩ M.1.mat at hcomm
  have hb_eq : M.1.mat.b = F.mul u M.1.mat.b := by
    have h1 := congrArg Mat2.b hcomm
    simp only [mat2Mul, k_mul_zero, k_zero_mul, k_mul_one, F.zero_add, k_add_zero] at h1
    exact h1
  have hc_eq : F.mul u M.1.mat.c = M.1.mat.c := by
    have h1 := congrArg Mat2.c hcomm
    simp only [mat2Mul, k_mul_zero, k_zero_mul, F.one_mul, F.zero_add, k_add_zero] at h1
    rw [F.mul_comm u M.1.mat.c]
    exact h1
  have hb : M.1.mat.b = F.zero := k_mul_eq_self_zero F hu1 hb_eq.symm
  have hc : M.1.mat.c = F.zero := k_mul_eq_self_zero F hu1 hc_eq
  have ha : M.1.mat.a ≠ F.zero := by
    have h1 := congrArg Mat2.a M.1.mul_inv_eq
    simp only [mat2Mul, mat2One, hb, k_zero_mul, k_add_zero] at h1
    exact k_ne_zero_of_mul_one F h1
  have hd : M.1.mat.d ≠ F.zero := by
    have h1 := congrArg Mat2.d M.1.mul_inv_eq
    simp only [mat2Mul, mat2One, hc, k_zero_mul, F.zero_add] at h1
    exact k_ne_zero_of_mul_one F h1
  exact ⟨hb, hc, ha, hd⟩

private def diagToTorusIso {K : Type} (F : KField K) {u : K}
    (hu0 : u ≠ F.zero) (hu1 : u ≠ F.one) :
    GrpIso (centralizerGrp (diagIncl F)) (prodGrp (unitGrp F) (unitGrp F)) where
  toHom :=
    { fn := fun M =>
        let h := centralizer_diag_entries F hu0 hu1 M
        (⟨M.1.mat.a, h.2.2.1⟩, ⟨M.1.mat.d, h.2.2.2⟩)
      map_mul := fun M N => by
        have hM := centralizer_diag_entries F hu0 hu1 M
        have hN := centralizer_diag_entries F hu0 hu1 N
        apply Prod.ext
        · apply Subtype.ext
          change F.add (F.mul M.1.mat.a N.1.mat.a) (F.mul M.1.mat.b N.1.mat.c) =
            F.mul M.1.mat.a N.1.mat.a
          rw [hM.1, k_zero_mul, k_add_zero]
        · apply Subtype.ext
          change F.add (F.mul M.1.mat.c N.1.mat.b) (F.mul M.1.mat.d N.1.mat.d) =
            F.mul M.1.mat.d N.1.mat.d
          rw [hM.2.1, k_zero_mul, F.zero_add] }
  invHom :=
    { fn := fun p =>
        ⟨{ mat := ⟨p.1.1, F.zero, F.zero, p.2.1⟩
           invMat := ⟨F.inv p.1.1, F.zero, F.zero, F.inv p.2.1⟩
           mul_inv_eq := by
             simp only [mat2Mul, mat2One, F.mul_inv p.1.1 p.1.2, F.mul_inv p.2.1 p.2.2,
               k_zero_mul, k_mul_zero, k_add_zero, F.zero_add]
           inv_mul_eq := by
             simp only [mat2Mul, mat2One, k_inv_mul F p.1.1 p.1.2, k_inv_mul F p.2.1 p.2.2,
               k_zero_mul, k_mul_zero, k_add_zero, F.zero_add] },
         fun z => by
           apply gl2_ext F
           change mat2Mul F ⟨p.1.1, F.zero, F.zero, p.2.1⟩ ⟨z.1, F.zero, F.zero, F.one⟩ =
             mat2Mul F ⟨z.1, F.zero, F.zero, F.one⟩ ⟨p.1.1, F.zero, F.zero, p.2.1⟩
           simp only [mat2Mul, k_zero_mul, k_mul_zero, k_mul_one, F.one_mul,
             k_add_zero, F.zero_add]
           rw [F.mul_comm p.1.1 z.1]⟩
      map_mul := fun p q => by
        apply Subtype.ext
        apply gl2_ext F
        change Mat2.mk (F.mul p.1.1 q.1.1) F.zero F.zero (F.mul p.2.1 q.2.1) =
          mat2Mul F ⟨p.1.1, F.zero, F.zero, p.2.1⟩ ⟨q.1.1, F.zero, F.zero, q.2.1⟩
        simp only [mat2Mul, k_zero_mul, k_mul_zero, k_add_zero, F.zero_add] }
  left_inv := fun M => by
    have hM := centralizer_diag_entries F hu0 hu1 M
    apply Subtype.ext
    apply gl2_ext F
    cases hmat : M.1.mat with
    | mk a b c d =>
      dsimp only
      rw [hmat] at hM
      dsimp only at hM
      rw [hmat, hM.1, hM.2.1]
  right_inv := fun p => by
    apply Prod.ext <;> apply Subtype.ext <;> rfl

private theorem abelian_of_iso {H G : Grp.{u}} (e : GrpIso H G) (hG : IsAbelian G) :
    IsAbelian H := by
  intro a b
  have h1 : e.toHom.fn (H.mul a b) = e.toHom.fn (H.mul b a) := by
    rw [e.toHom.map_mul, e.toHom.map_mul, hG]
  have h2 := congrArg e.invHom.fn h1
  rw [e.left_inv, e.left_inv] at h2
  exact h2

private theorem part2_gl2_centralizer {K : Type} (F : KField K)
    (hu : ∃ u : K, u ≠ F.zero ∧ u ≠ F.one) :
    Nonempty (GrpIso (centralizerGrp (diagIncl F)) (prodGrp (unitGrp F) (unitGrp F))) ∧
    IsAbelian (centralizerGrp (diagIncl F)) ∧
    Nonempty (GrpIso (centralizerGrp (trivIncl F)) (gl2Grp F)) ∧
    ¬ IsAbelian (centralizerGrp (trivIncl F)) ∧
    ¬ Nonempty (GrpIso (centralizerGrp (diagIncl F)) (centralizerGrp (trivIncl F))) := by
  rcases hu with ⟨u, hu0, hu1⟩
  let isoDiag := diagToTorusIso F hu0 hu1
  have hTorusAb : IsAbelian (prodGrp (unitGrp F) (unitGrp F)) := by
    intro x y
    apply Prod.ext <;> apply Subtype.ext <;> exact F.mul_comm _ _
  have hDiagAb : IsAbelian (centralizerGrp (diagIncl F)) := abelian_of_iso isoDiag hTorusAb
  let isoTriv : GrpIso (centralizerGrp (trivIncl F)) (gl2Grp F) :=
    { toHom := { fn := Subtype.val, map_mul := fun _ _ => rfl }
      invHom :=
        { fn := fun M => ⟨M, fun _ => ((gl2Grp F).mul_one M).trans ((gl2Grp F).one_mul M).symm⟩
          map_mul := fun _ _ => rfl }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hTrivNotAb : ¬ IsAbelian (centralizerGrp (trivIncl F)) := by
    intro hAb
    let A : GL2Elem F := (diagIncl F).fn ⟨u, hu0⟩
    let B : GL2Elem F :=
      { mat := ⟨F.one, F.one, F.zero, F.one⟩
        invMat := ⟨F.one, F.neg F.one, F.zero, F.one⟩
        mul_inv_eq := by
          simp only [mat2Mul, mat2One, F.one_mul, k_mul_one, k_zero_mul,
            k_add_zero, F.zero_add, k_neg_add]
        inv_mul_eq := by
          simp only [mat2Mul, mat2One, F.one_mul, k_mul_one, k_mul_zero,
            k_add_zero, F.zero_add, F.add_neg] }
    have hcomm := congrArg (fun x => x.1.mat.b) (hAb (isoTriv.invHom.fn A) (isoTriv.invHom.fn B))
    change F.add (F.mul u F.one) (F.mul F.zero F.one) =
      F.add (F.mul F.one F.zero) (F.mul F.one F.one) at hcomm
    simp only [k_mul_one, k_mul_zero, k_add_zero, F.zero_add] at hcomm
    exact hu1 hcomm
  refine ⟨⟨isoDiag⟩, hDiagAb, ⟨isoTriv⟩, hTrivNotAb, ?_⟩
  rintro ⟨e⟩
  have eSym : GrpIso (centralizerGrp (trivIncl F)) (centralizerGrp (diagIncl F)) :=
    { toHom := e.invHom, invHom := e.toHom, left_inv := e.right_inv, right_inv := e.left_inv }
  exact hTrivNotAb (abelian_of_iso eSym hDiagAb)

/-! ## 3. Thom's Mapping-Space Homotopy-Dimension Theorem -/

private theorem thom_odd (ns : List Nat) (d : Nat) (hodd : d % 2 = 1) :
    thomDim ns d = 0 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    dsimp only [thomDim, thomSingleDim, bs1CohDim]
    rw [ih, Nat.add_zero]
    split
    · rename_i h
      have hne : (2 * n - d) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
    · rfl

private theorem thom_even (ns : List Nat) (m : Nat) (hm : 1 ≤ m) :
    thomDim ns (2 * m) = countGe m ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    dsimp only [thomDim, thomSingleDim, bs1CohDim, countGe]
    rw [ih]
    congr 1
    by_cases hle : m ≤ n
    · have h1 : 1 ≤ 2 * m ∧ 2 * m ≤ 2 * n := ⟨by omega, by omega⟩
      have h2 : (2 * n - 2 * m) % 2 = 0 := by omega
      simp only [hle, h1.1, h1.2, h2, and_self, ↓reduceIte]
    · have h1 : ¬ (1 ≤ 2 * m ∧ 2 * m ≤ 2 * n) := by omega
      simp only [hle, h1, ↓reduceIte]

private theorem sumPos_add (f g : Nat → Nat) (N : Nat) :
    sumPos (fun d => f d + g d) N = sumPos f N + sumPos g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    dsimp only [sumPos]
    rw [ih]
    omega

private theorem sumPos_thomSingle (n M : Nat) :
    sumPos (thomSingleDim n) (2 * M) = min n M := by
  induction M with
  | zero =>
    dsimp only [sumPos]
    omega
  | succ M ih =>
    have hstep : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [hstep]
    dsimp only [sumPos]
    rw [ih]
    have hodd : thomSingleDim n (2 * M + 1) = 0 := by
      dsimp only [thomSingleDim, bs1CohDim]
      split
      · rename_i h
        have hne : (2 * n - (2 * M + 1)) % 2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
      · rfl
    have heven : thomSingleDim n (2 * M + 2) = if M + 1 ≤ n then 1 else 0 := by
      dsimp only [thomSingleDim, bs1CohDim]
      by_cases hle : M + 1 ≤ n
      · have h1 : 1 ≤ 2 * M + 2 ∧ 2 * M + 2 ≤ 2 * n := ⟨by omega, by omega⟩
        have h2 : (2 * n - (2 * M + 2)) % 2 = 0 := by omega
        simp only [hle, h1.1, h1.2, h2, and_self, ↓reduceIte]
      · have h1 : ¬ (1 ≤ 2 * M + 2 ∧ 2 * M + 2 ≤ 2 * n) := by omega
        simp only [hle, h1, ↓reduceIte]
    rw [hodd, heven]
    by_cases hle : M + 1 ≤ n
    · simp only [hle, ↓reduceIte]; omega
    · simp only [hle, ↓reduceIte]; omega

private theorem sumPos_thomDim_ge (ns : List Nat) (M : Nat) (hM : maxList ns ≤ M) :
    sumPos (thomDim ns) (2 * M) = sumList ns := by
  induction ns with
  | nil =>
    have hzero : ∀ N : Nat, sumPos (thomDim []) N = 0 := by
      intro N
      induction N with
      | zero => rfl
      | succ N ih => dsimp only [sumPos]; rw [ih]; rfl
    exact hzero (2 * M)
  | cons n ns ih =>
    dsimp only [maxList] at hM
    have h1 : sumPos (thomDim (n :: ns)) (2 * M) =
        sumPos (thomSingleDim n) (2 * M) + sumPos (thomDim ns) (2 * M) :=
      sumPos_add (thomSingleDim n) (thomDim ns) (2 * M)
    rw [h1, sumPos_thomSingle n M, ih (by omega)]
    dsimp only [sumList]
    omega

private theorem thom_total_rank (ns : List Nat) :
    sumPos (thomDim ns) (2 * maxList ns) = sumList ns :=
  sumPos_thomDim_ge ns (maxList ns) (Nat.le_refl _)

private theorem bu2_ne_bt : thomDim [1, 2] ≠ emDim [1, 1] := by
  intro h
  have h4 : thomDim [1, 2] 4 = emDim [1, 1] 4 := congrFun h 4
  exact (by decide : thomDim [1, 2] 4 ≠ emDim [1, 1] 4) h4

end OMA.P_mo_235593

/-! ## 4. Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_235593.main :=
  ⟨fun H G ρ => OMA.P_mo_235593.part1_gpd_equiv H G ρ,
   ⟨fun F hu => OMA.P_mo_235593.part2_gl2_centralizer F hu,
    ⟨⟨2, by decide⟩, by decide, by decide⟩⟩,
   ⟨OMA.P_mo_235593.thom_odd,
    OMA.P_mo_235593.thom_even,
    OMA.P_mo_235593.thom_total_rank,
    ⟨by decide, by decide, by decide, by decide, OMA.P_mo_235593.bu2_ne_bt⟩⟩⟩
