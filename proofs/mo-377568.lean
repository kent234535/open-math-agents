import OMAStatements.S_mo_377568

namespace OMA.P_mo_377568

open OMA.S_mo_377568

/-! ### 1. Algebraic `𝔸¹`-Invariance of `𝔾_m` (`R^× ≃ R[T]^×`) -/

private theorem domain_mul_zero (R : IntDomain) (x : R.carrier) : R.mul x R.zero = R.zero := by
  have hz : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add (R.mul x R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, R.add_zero]
  have hneg := congrArg (R.add (R.neg (R.mul x R.zero))) hz
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at hneg
  exact hneg

private theorem domain_zero_mul (R : IntDomain) (x : R.carrier) : R.mul R.zero x = R.zero := by
  rw [R.mul_comm]
  exact domain_mul_zero R x

private theorem finSum_zero_of_all_zero (R : IntDomain) (n : Nat) (t : Nat → R.carrier)
    (h : ∀ i : Nat, i < n → t i = R.zero) :
    finSum R n t = R.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change R.add (finSum R k t) (t k) = R.zero
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), R.zero_add]

private theorem finSum_single_nonzero (R : IntDomain) (n j : Nat) (t : Nat → R.carrier)
    (hj : j < n) (h : ∀ i : Nat, i < n → i ≠ j → t i = R.zero) :
    finSum R n t = t j := by
  induction n with
  | zero => omega
  | succ k ih =>
    change R.add (finSum R k t) (t k) = t j
    by_cases hkj : k = j
    · subst hkj
      rw [finSum_zero_of_all_zero R k t (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)),
          R.zero_add]
    · have hjlt : j < k := by omega
      rw [ih hjlt (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne),
          h k (Nat.lt_succ_self k) hkj, R.add_zero]

private theorem exists_max_nonzero (R : IntDomain) (f : Nat → R.carrier) (N : Nat)
    (hex : ∃ k : Nat, k ≤ N ∧ f k ≠ R.zero) :
    ∃ d : Nat, d ≤ N ∧ f d ≠ R.zero ∧ ∀ k : Nat, d < k → k ≤ N → f k = R.zero := by
  induction N with
  | zero =>
    obtain ⟨k, hk, hne⟩ := hex
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨0, Nat.le_refl 0, hne, fun m hm1 hm2 => by omega⟩
  | succ M ih =>
    by_cases htop : f (M + 1) = R.zero
    · have hexM : ∃ k : Nat, k ≤ M ∧ f k ≠ R.zero := by
        obtain ⟨k, hk, hne⟩ := hex
        by_cases hkm : k = M + 1
        · subst hkm; exact False.elim (hne htop)
        · exact ⟨k, by omega, hne⟩
      obtain ⟨d, hdM, hdne, hdmax⟩ := ih hexM
      refine ⟨d, Nat.le_succ_of_le hdM, hdne, fun k hdk hkM => ?_⟩
      by_cases hkm : k = M + 1
      · subst hkm; exact htop
      · exact hdmax k hdk (by omega)
    · exact ⟨M + 1, Nat.le_refl (M + 1), htop, fun k hk1 hk2 => by omega⟩

private theorem polyUnit_eq_const (R : IntDomain) (u : PolyUnit R) :
    ∃ c : Units R, PolyEq u.val (constPolyUnit R c).val := by
  have h0 : R.mul (u.val.coeff 0) (u.inv.coeff 0) = R.one := by
    have hv0 := u.val_inv 0
    change R.add R.zero (R.mul (u.val.coeff 0) (u.inv.coeff 0)) = R.one at hv0
    rw [R.zero_add] at hv0
    exact hv0
  refine ⟨⟨u.val.coeff 0, u.inv.coeff 0, h0⟩, fun k => ?_⟩
  cases k with
  | zero => rfl
  | succ m =>
    change u.val.coeff (m + 1) = R.zero
    by_cases hne : u.val.coeff (m + 1) = R.zero
    · exact hne
    · exfalso
      obtain ⟨Nf, hNf⟩ := u.val.finite_support
      obtain ⟨Ng, hNg⟩ := u.inv.finite_support
      have hfm : m + 1 < Nf := by
        by_cases hlt : m + 1 < Nf
        · exact hlt
        · exact False.elim (hne (hNf (m + 1) (by omega)))
      have hg0ne : u.inv.coeff 0 ≠ R.zero := by
        intro hg0
        rw [hg0, domain_mul_zero] at h0
        exact R.zero_ne_one h0
      have hNg0 : 0 < Ng := by
        by_cases hlt : 0 < Ng
        · exact hlt
        · exact False.elim (hg0ne (hNg 0 (by omega)))
      obtain ⟨d, hdle, hdne, hdmax⟩ :=
        exists_max_nonzero R u.val.coeff Nf ⟨m + 1, Nat.le_of_lt hfm, hne⟩
      obtain ⟨e, hele, hene, hemax⟩ :=
        exists_max_nonzero R u.inv.coeff Ng ⟨0, Nat.le_of_lt hNg0, hg0ne⟩
      have hdpos : 1 ≤ d := by
        by_cases hd0 : d = 0
        · subst hd0
          exact False.elim (hne (hdmax (m + 1) (Nat.zero_lt_succ m) (Nat.le_of_lt hfm)))
        · omega
      have hfd_zero : ∀ i : Nat, d < i → u.val.coeff i = R.zero := by
        intro i hi
        by_cases hle : i ≤ Nf
        · exact hdmax i hi hle
        · exact hNf i (by omega)
      have hge_zero : ∀ j : Nat, e < j → u.inv.coeff j = R.zero := by
        intro j hj
        by_cases hle : j ≤ Ng
        · exact hemax j hj hle
        · exact hNg j (by omega)
      have hprod : polyMulCoeff u.val u.inv (d + e) = R.mul (u.val.coeff d) (u.inv.coeff e) := by
        unfold polyMulCoeff
        have hsingle := finSum_single_nonzero R (d + e + 1) d
          (fun i => R.mul (u.val.coeff i) (u.inv.coeff (d + e - i)))
          (by omega) (by
            intro i hi hne_id
            by_cases hgt : d < i
            · rw [hfd_zero i hgt, domain_zero_mul]
            · have hlt : i < d := by omega
              rw [hge_zero (d + e - i) (by omega), domain_mul_zero])
        rw [hsingle]
        have hsub : d + e - d = e := by omega
        rw [hsub]
      have hvde := u.val_inv (d + e)
      have hde_pos : d + e = (d + e - 1) + 1 := by omega
      have hconst0 : (polyConst R R.one).coeff (d + e) = R.zero := by
        rw [hde_pos]; rfl
      rw [hprod, hconst0] at hvde
      cases R.mul_eq_zero _ _ hvde with
      | inl h => exact hdne h
      | inr h => exact hene h

private theorem constPolyUnit_inj (R : IntDomain) (c₁ c₂ : Units R)
    (h : PolyEq (constPolyUnit R c₁).val (constPolyUnit R c₂).val) :
    c₁.val = c₂.val :=
  h 0

/-! ### 2. Motivic Homotopy Fiber Sequence `* → * → 𝔾_m` -/

private theorem constPt_constKan (A : Type) (a₀ : A) (n : Nat) :
    constPt (constKan A a₀) n = a₀ := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

private theorem pi0_ptKan_subsingleton (a b : Pi0 ptKan) : a = b := by
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y =>
      cases x; cases y; rfl

private theorem mot_fiber_seq_Gm :
    IsMotHomotopyFiberSeq (MotMap.id ptMot) gmBasepointMap := by
  intro R
  have hcomp : ∀ (n : Nat) (x : (ptMot.eval R).obj n),
      (gmBasepointMap.app R).toFun n (((MotMap.id ptMot).app R).toFun n x) =
        constPt (GmMot.eval R) n := by
    intro n _
    exact (constPt_constKan (Units R) (Units.one R) n).symm
  let comp : Pi0 (ptMot.eval R) → Pi0Hofib (gmBasepointMap.app R) :=
    fun _ => Quot.mk (HofibRel (gmBasepointMap.app R))
      ⟨(), Units.one R, rfl, rfl⟩
  refine ⟨hcomp, comp, ?_, ?_, ?_⟩
  · intro x
    cases x
    rfl
  · intro a b _
    exact pi0_ptKan_subsingleton a b
  · intro y
    induction y using Quot.ind with
    | _ obj =>
      refine ⟨Quot.mk (PathRel ptKan) (), ?_⟩
      cases obj with | mk ptE pathB srcE tgtE =>
      cases ptE
      change pathB = Units.one R at tgtE
      subst tgtE
      rfl

/-! ### 3. Topological Realization Obstruction (`π₁(Bℤ) ≅ ℤ` vs. Contractible Fiber/Total) -/

private def bzEdgeVal (e : BZ.obj 1) : Int :=
  e.val ⟨1, by omega⟩

private theorem bzFace_add_law (σ : BZ.obj 2) :
    bzEdgeVal (BZ.face ⟨2, by omega⟩ σ) + bzEdgeVal (BZ.face ⟨0, by omega⟩ σ) =
      bzEdgeVal (BZ.face ⟨1, by omega⟩ σ) := by
  simp only [bzEdgeVal, BZ, bzFace, coface]
  have h0 : σ.val ⟨0, by omega⟩ = 0 := σ.zero_eq
  change (σ.val ⟨1, by omega⟩ - σ.val ⟨0, by omega⟩) +
      (σ.val ⟨2, by omega⟩ - σ.val ⟨1, by omega⟩) =
      σ.val ⟨2, by omega⟩ - σ.val ⟨0, by omega⟩
  rw [h0]
  omega

private theorem bzDegen_pt_val :
    bzEdgeVal (BZ.degen ⟨0, by omega⟩ BZ.pt) = 0 := by
  rfl

private def pi1BZToInt : Pi1 BZ → Int :=
  Quot.lift (fun γ => bzEdgeVal γ.edge) (by
    intro γ₁ γ₂ ⟨σ, h2, h1, h0⟩
    have hadd := bzFace_add_law σ
    rw [h2, h1, h0, bzDegen_pt_val] at hadd
    omega)

private def bzLoopOfInt (n : Int) : Loop BZ where
  edge := ⟨fun k => if k.val = 0 then 0 else n, rfl⟩
  src_eq := by
    have hmk : ∀ (a b : BZSimplex 0), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    apply hmk; funext k; match k with
    | ⟨0, _⟩ => simp [BZ, bzFace, coface]
  tgt_eq := by
    have hmk : ∀ (a b : BZSimplex 0), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    apply hmk; funext k; match k with
    | ⟨0, _⟩ => simp [BZ, bzFace, coface]

private def constLoop (K : PointedKan) : Loop K where
  edge := K.degen ⟨0, by omega⟩ K.pt
  src_eq := K.face_degen_succ ⟨0, by omega⟩ K.pt
  tgt_eq := K.face_degen_eq ⟨0, by omega⟩ K.pt

private theorem pathRel_refl (K : PointedKan) (x : K.obj 0) : PathRel K x x :=
  ⟨K.degen ⟨0, by omega⟩ x, K.face_degen_succ ⟨0, by omega⟩ x, K.face_degen_eq ⟨0, by omega⟩ x⟩

private theorem pathRel_symm (K : PointedKan) {x y : K.obj 0} (h : PathRel K x y) :
    PathRel K y x := by
  obtain ⟨e, h1, h0⟩ := h
  have hcompat : K.face ⟨1, by omega⟩ (K.degen ⟨0, by omega⟩ x) = K.face ⟨1, by omega⟩ e := by
    rw [K.face_degen_succ ⟨0, by omega⟩ x, h1]
  obtain ⟨σ, hσ1, hσ2⟩ := K.fill2_0 (K.degen ⟨0, by omega⟩ x) e hcompat
  refine ⟨K.face ⟨0, by omega⟩ σ, ?_, ?_⟩
  · have hff := K.face_face ⟨0, by omega⟩ ⟨1, by omega⟩ σ (Nat.zero_le 1)
    have hff' : K.face ⟨0, by omega⟩ (K.face ⟨2, by omega⟩ σ) =
        K.face ⟨1, by omega⟩ (K.face ⟨0, by omega⟩ σ) := hff
    rw [← hff', hσ2, h0]
  · have hff := K.face_face ⟨0, by omega⟩ ⟨0, by omega⟩ σ (by omega)
    have hff' : K.face ⟨0, by omega⟩ (K.face ⟨1, by omega⟩ σ) =
        K.face ⟨0, by omega⟩ (K.face ⟨0, by omega⟩ σ) := hff
    rw [← hff', hσ1, K.face_degen_eq ⟨0, by omega⟩ x]

private theorem pathRel_trans (K : PointedKan) {x y z : K.obj 0}
    (h1 : PathRel K x y) (h2 : PathRel K y z) : PathRel K x z := by
  obtain ⟨e1, h1s, h1t⟩ := h1
  obtain ⟨e2, h2s, h2t⟩ := h2
  have hcompat : K.face ⟨1, by omega⟩ e2 = K.face ⟨0, by omega⟩ e1 := by
    rw [h2s, h1t]
  obtain ⟨σ, hσ0, hσ2⟩ := K.fill2_1 e2 e1 hcompat
  refine ⟨K.face ⟨1, by omega⟩ σ, ?_, ?_⟩
  · have hff := K.face_face ⟨1, by omega⟩ ⟨1, by omega⟩ σ (by omega)
    have hff' : K.face ⟨1, by omega⟩ (K.face ⟨2, by omega⟩ σ) =
        K.face ⟨1, by omega⟩ (K.face ⟨1, by omega⟩ σ) := hff
    rw [← hff', hσ2, h1s]
  · have hff := K.face_face ⟨0, by omega⟩ ⟨0, by omega⟩ σ (by omega)
    have hff' : K.face ⟨0, by omega⟩ (K.face ⟨1, by omega⟩ σ) =
        K.face ⟨0, by omega⟩ (K.face ⟨0, by omega⟩ σ) := hff
    rw [hff', hσ0, h2t]

private theorem pathRel_of_pi0_eq (K : PointedKan) (hconn : ∀ a b : Pi0 K, a = b) (e : K.obj 0) :
    PathRel K K.pt e := by
  let P : Pi0 K → Prop :=
    Quot.lift (PathRel K K.pt) (by
      intro x y hxy
      exact propext ⟨fun h => pathRel_trans K h hxy, fun h => pathRel_trans K h (pathRel_symm K hxy)⟩)
  have hpt : P (Quot.mk (PathRel K) K.pt) := pathRel_refl K K.pt
  rw [hconn (Quot.mk (PathRel K) K.pt) (Quot.mk (PathRel K) e)] at hpt
  exact hpt

private theorem map_loop_zero_of_contractible {E : PointedKan} (q : PointedMap E BZ)
    (hE : IsContractible E) (ω : Loop E) :
    bzEdgeVal (q.toFun 1 ω.edge) = 0 := by
  have heq : Quot.mk (LoopRel E) ω = Quot.mk (LoopRel E) (constLoop E) :=
    hE.2 _ _
  have hmap := congrArg (fun a => pi1BZToInt (mapPi1 q a)) heq
  change bzEdgeVal (q.toFun 1 ω.edge) = bzEdgeVal (q.toFun 1 (E.degen ⟨0, by omega⟩ E.pt)) at hmap
  rw [q.map_degen, q.map_pt, bzDegen_pt_val] at hmap
  exact hmap

private theorem not_fiber_seq_of_realization (T : ComplexRealization) :
    ¬ IsHomotopyFiberSeq (T.realizeMap (MotMap.id ptMot)) (T.realizeMap gmBasepointMap) := by
  intro hfib
  let E := T.realizeObj ptMot
  let B := T.realizeObj GmMot
  let p := T.realizeMap gmBasepointMap
  let r := T.realize_Gm_to_BZ
  let q := PointedMap.comp r p
  have hE : IsContractible E := T.realize_pt
  obtain ⟨_, comp, _, _, hsurj⟩ := hfib
  have hhofib_sub : ∀ x y : Pi0Hofib p, x = y := by
    intro x y
    obtain ⟨ax, hax⟩ := hsurj x
    obtain ⟨ay, hay⟩ := hsurj y
    rw [← hax, ← hay, hE.1 ax ay]
  let θ : E.obj 0 → E.obj 1 := fun e =>
    Classical.choose (pathRel_of_pi0_eq E hE.1 e)
  have hθ_src : ∀ e : E.obj 0, E.face ⟨1, by omega⟩ (θ e) = E.pt :=
    fun e => (Classical.choose_spec (pathRel_of_pi0_eq E hE.1 e)).1
  have hθ_tgt : ∀ e : E.obj 0, E.face ⟨0, by omega⟩ (θ e) = e :=
    fun e => (Classical.choose_spec (pathRel_of_pi0_eq E hE.1 e)).2
  let hofibInv : Pi0Hofib p → Int :=
    Quot.lift (fun x : HofibObj p => bzEdgeVal (q.toFun 1 (θ x.ptE)) + bzEdgeVal (r.toFun 1 x.pathB)) (by
      intro x y ⟨α, σ, hα1, hα0, hσ2, hσ0, hσ1⟩
      have hBadd : bzEdgeVal (q.toFun 1 α) + bzEdgeVal (r.toFun 1 y.pathB) =
          bzEdgeVal (r.toFun 1 x.pathB) := by
        have h := bzFace_add_law (r.toFun 2 σ)
        rw [← r.map_face, ← r.map_face, ← r.map_face, hσ2, hσ0, hσ1] at h
        exact h
      have hcompat1 : E.face ⟨1, by omega⟩ α = E.face ⟨0, by omega⟩ (θ x.ptE) := by
        rw [hα1, hθ_tgt]
      obtain ⟨τ₁, hτ₁0, hτ₁2⟩ := E.fill2_1 α (θ x.ptE) hcompat1
      let β := E.face ⟨1, by omega⟩ τ₁
      have hβ_src : E.face ⟨1, by omega⟩ β = E.pt := by
        have hff := E.face_face ⟨1, by omega⟩ ⟨1, by omega⟩ τ₁ (by omega)
        change E.face ⟨1, by omega⟩ (E.face ⟨2, by omega⟩ τ₁) = E.face ⟨1, by omega⟩ β at hff
        rw [← hff, hτ₁2, hθ_src]
      have hβ_tgt : E.face ⟨0, by omega⟩ β = y.ptE := by
        have hff := E.face_face ⟨0, by omega⟩ ⟨0, by omega⟩ τ₁ (by omega)
        change E.face ⟨0, by omega⟩ β = E.face ⟨0, by omega⟩ (E.face ⟨0, by omega⟩ τ₁) at hff
        rw [hff, hτ₁0, hα0]
      have hadd1 : bzEdgeVal (q.toFun 1 (θ x.ptE)) + bzEdgeVal (q.toFun 1 α) =
          bzEdgeVal (q.toFun 1 β) := by
        have h := bzFace_add_law (q.toFun 2 τ₁)
        rw [← q.map_face, ← q.map_face, ← q.map_face, hτ₁2, hτ₁0] at h
        exact h
      have hcompat2 : E.face ⟨0, by omega⟩ (θ y.ptE) = E.face ⟨0, by omega⟩ β := by
        rw [hθ_tgt, hβ_tgt]
      obtain ⟨τ₂, hτ₂0, hτ₂1⟩ := E.fill2_2 (θ y.ptE) β hcompat2
      let ωe := E.face ⟨2, by omega⟩ τ₂
      have hω_src : E.face ⟨1, by omega⟩ ωe = E.pt := by
        have hff := E.face_face ⟨1, by omega⟩ ⟨1, by omega⟩ τ₂ (by omega)
        change E.face ⟨1, by omega⟩ ωe = E.face ⟨1, by omega⟩ (E.face ⟨1, by omega⟩ τ₂) at hff
        rw [hff, hτ₂1, hβ_src]
      have hω_tgt : E.face ⟨0, by omega⟩ ωe = E.pt := by
        have hff := E.face_face ⟨0, by omega⟩ ⟨1, by omega⟩ τ₂ (Nat.zero_le 1)
        change E.face ⟨0, by omega⟩ ωe = E.face ⟨1, by omega⟩ (E.face ⟨0, by omega⟩ τ₂) at hff
        rw [hff, hτ₂0, hθ_src]
      have hω_zero : bzEdgeVal (q.toFun 1 ωe) = 0 :=
        map_loop_zero_of_contractible q hE ⟨ωe, hω_src, hω_tgt⟩
      have hadd2 : bzEdgeVal (q.toFun 1 ωe) + bzEdgeVal (q.toFun 1 (θ y.ptE)) =
          bzEdgeVal (q.toFun 1 β) := by
        have h := bzFace_add_law (q.toFun 2 τ₂)
        rw [← q.map_face, ← q.map_face, ← q.map_face, hτ₂0, hτ₂1] at h
        exact h
      omega)
  obtain ⟨g0, hg0⟩ := T.realize_Gm_pi1_surj (Quot.mk (LoopRel BZ) (bzLoopOfInt 0))
  obtain ⟨g1, hg1⟩ := T.realize_Gm_pi1_surj (Quot.mk (LoopRel BZ) (bzLoopOfInt 1))
  induction g0 using Quot.ind with
  | _ γ0 =>
    induction g1 using Quot.ind with
    | _ γ1 =>
      have hv0 : bzEdgeVal (r.toFun 1 γ0.edge) = 0 := by
        have h := congrArg pi1BZToInt hg0
        exact h
      have hv1 : bzEdgeVal (r.toFun 1 γ1.edge) = 1 := by
        have h := congrArg pi1BZToInt hg1
        exact h
      let obj0 : HofibObj p :=
        ⟨E.pt, γ0.edge, by rw [γ0.src_eq, p.map_pt], γ0.tgt_eq⟩
      let obj1 : HofibObj p :=
        ⟨E.pt, γ1.edge, by rw [γ1.src_eq, p.map_pt], γ1.tgt_eq⟩
      have heq := congrArg hofibInv (hhofib_sub (Quot.mk (HofibRel p) obj0) (Quot.mk (HofibRel p) obj1))
      change bzEdgeVal (q.toFun 1 (θ E.pt)) + bzEdgeVal (r.toFun 1 γ0.edge) =
          bzEdgeVal (q.toFun 1 (θ E.pt)) + bzEdgeVal (r.toFun 1 γ1.edge) at heq
      rw [hv0, hv1] at heq
      omega

/-! ### 4. Non-Vacuity: Concrete Functorial `ComplexRealization` -/

private def intDomainZ : IntDomain where
  carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  zero_ne_one := by omega
  mul_eq_zero := fun a b h => Int.mul_eq_zero.mp h

private structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c : carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : carrier, add zero a = a
  add_zero : ∀ a : carrier, add a zero = a
  add_left_neg : ∀ a : carrier, add (neg a) a = zero
  add_comm : ∀ a b : carrier, add a b = add b a

private def AbGrp.sub (G : AbGrp) (a b : G.carrier) : G.carrier :=
  G.add a (G.neg b)

private theorem ab_sub_self (G : AbGrp) (a : G.carrier) : G.sub a a = G.zero := by
  unfold AbGrp.sub
  rw [G.add_comm, G.add_left_neg]

private theorem ab_sub_zero (G : AbGrp) (a : G.carrier) : G.sub a G.zero = a := by
  unfold AbGrp.sub
  have hneg0 : G.neg G.zero = G.zero := by
    have h := G.add_left_neg G.zero
    rw [G.add_zero] at h
    exact h
  rw [hneg0, G.add_zero]

private theorem ab_sub_sub_cancel (G : AbGrp) (a b c : G.carrier) :
    G.sub (G.sub a c) (G.sub b c) = G.sub a b := by
  unfold AbGrp.sub
  have hneg_add : ∀ x y : G.carrier, G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
    intro x y
    have hsum : G.add (G.add (G.neg x) (G.neg y)) (G.add x y) = G.zero := by
      rw [G.add_assoc, ← G.add_assoc (G.neg y) x y, G.add_comm (G.neg y) x,
          G.add_assoc x (G.neg y) y, G.add_left_neg, G.add_zero, G.add_left_neg]
    have h0 := congrArg (fun z => G.add z (G.neg (G.add x y))) hsum
    rw [G.add_assoc, G.add_comm (G.add x y), G.add_left_neg, G.add_zero, G.zero_add] at h0
    exact h0.symm
  have hneg_neg : ∀ x : G.carrier, G.neg (G.neg x) = x := by
    intro x
    have h := congrArg (fun z => G.add (G.neg (G.neg x)) z) (G.add_left_neg x)
    rw [← G.add_assoc, G.add_left_neg, G.zero_add, G.add_zero] at h
    exact h.symm
  rw [hneg_add, hneg_neg, G.add_assoc, ← G.add_assoc (G.neg c) (G.neg b) c,
      G.add_comm (G.neg c) (G.neg b), G.add_assoc (G.neg b) (G.neg c) c,
      G.add_left_neg, G.add_zero]

private theorem ab_add_sub_cancel (G : AbGrp) (a b : G.carrier) :
    G.sub (G.add a b) a = b := by
  unfold AbGrp.sub
  rw [G.add_comm a b, G.add_assoc, G.add_comm a (G.neg a), G.add_left_neg, G.add_zero]

private theorem ab_sub_sub_self (G : AbGrp) (a b : G.carrier) :
    G.sub a (G.sub a b) = b := by
  have h := ab_sub_sub_cancel G a b a
  rw [ab_sub_self] at h
  unfold AbGrp.sub at h ⊢
  have hneg_add : ∀ x y : G.carrier, G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
    intro x y
    have hsum : G.add (G.add (G.neg x) (G.neg y)) (G.add x y) = G.zero := by
      rw [G.add_assoc, ← G.add_assoc (G.neg y) x y, G.add_comm (G.neg y) x,
          G.add_assoc x (G.neg y) y, G.add_left_neg, G.add_zero, G.add_left_neg]
    have h0 := congrArg (fun z => G.add z (G.neg (G.add x y))) hsum
    rw [G.add_assoc, G.add_comm (G.add x y), G.add_left_neg, G.add_zero, G.zero_add] at h0
    exact h0.symm
  have hneg_neg : ∀ x : G.carrier, G.neg (G.neg x) = x := by
    intro x
    have h1 := congrArg (fun z => G.add (G.neg (G.neg x)) z) (G.add_left_neg x)
    rw [← G.add_assoc, G.add_left_neg, G.zero_add, G.add_zero] at h1
    exact h1.symm
  rw [hneg_add, hneg_neg, ← G.add_assoc, G.add_comm a (G.neg a), G.add_left_neg, G.zero_add]

private structure AbHom (G H : AbGrp) where
  toFun : G.carrier → H.carrier
  map_zero : toFun G.zero = H.zero
  map_add : ∀ a b : G.carrier, toFun (G.add a b) = H.add (toFun a) (toFun b)

private theorem abHom_map_neg {G H : AbGrp} (f : AbHom G H) (a : G.carrier) :
    f.toFun (G.neg a) = H.neg (f.toFun a) := by
  have h : H.add (f.toFun (G.neg a)) (f.toFun a) = H.zero := by
    rw [← f.map_add, G.add_left_neg, f.map_zero]
  have h2 := congrArg (fun z => H.add z (H.neg (f.toFun a))) h
  rw [H.add_assoc, H.add_comm (f.toFun a), H.add_left_neg, H.add_zero, H.zero_add] at h2
  exact h2

private theorem abHom_map_sub {G H : AbGrp} (f : AbHom G H) (a b : G.carrier) :
    f.toFun (G.sub a b) = H.sub (f.toFun a) (f.toFun b) := by
  unfold AbGrp.sub
  rw [f.map_add, abHom_map_neg]

private structure NerveSimplex (G : AbGrp) (n : Nat) where
  val : Fin (n + 1) → G.carrier
  zero_eq : val ⟨0, Nat.zero_lt_succ n⟩ = G.zero

private def nerveFace (G : AbGrp) {n : Nat} (i : Fin (n + 2)) (x : NerveSimplex G (n + 1)) :
    NerveSimplex G n where
  val := fun k => G.sub (x.val (coface i k)) (x.val (coface i ⟨0, Nat.zero_lt_succ n⟩))
  zero_eq := ab_sub_self G _

private def nerveDegen (G : AbGrp) {n : Nat} (i : Fin (n + 1)) (x : NerveSimplex G n) :
    NerveSimplex G (n + 1) where
  val := fun k => x.val (codegen i k)
  zero_eq := by
    change x.val (codegen i ⟨0, Nat.zero_lt_succ (n + 1)⟩) = G.zero
    have h0 : codegen i ⟨0, Nat.zero_lt_succ (n + 1)⟩ = ⟨0, Nat.zero_lt_succ n⟩ := by
      simp [codegen]
    rw [h0, x.zero_eq]

private def NerveAb (G : AbGrp) : PointedKan where
  obj := NerveSimplex G
  face := nerveFace G
  degen := nerveDegen G
  face_face := by
    intro n i j x hij
    have hmk : ∀ (a b : NerveSimplex G n), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    apply hmk
    have hco : ∀ k : Fin (n + 1),
        coface ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (coface i k) =
        coface ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ (coface j k) := by
      intro k
      apply Fin.ext
      simp only [coface]
      by_cases h1 : k.val < i.val <;> by_cases h2 : k.val < j.val
      · simp [h1, h2, show k.val < j.val + 1 by omega]
      · omega
      · simp [h1, h2, show k.val + 1 < j.val + 1 by omega]
      · simp [h1, h2, show ¬(k.val + 1 < j.val + 1) by omega, show ¬(k.val + 1 < i.val) by omega]
    funext k
    simp only [nerveFace]
    rw [ab_sub_sub_cancel, ab_sub_sub_cancel, hco k, hco ⟨0, Nat.zero_lt_succ n⟩]
  face_degen_eq := by
    intro n i x
    have hmk : ∀ (a b : NerveSimplex G n), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    apply hmk
    funext k
    have hcd : codegen i (coface ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ k) = k := by
      apply Fin.ext
      simp only [coface, codegen]
      by_cases hk : k.val < i.val
      · simp [hk, Nat.le_of_lt hk]
      · simp [hk, show ¬(k.val + 1 ≤ i.val) by omega]
    have hcd0 : codegen i (coface ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ ⟨0, Nat.zero_lt_succ n⟩) =
        ⟨0, Nat.zero_lt_succ n⟩ := by
      apply Fin.ext
      simp only [coface, codegen]
      by_cases h0i : 0 < i.val
      · simp [h0i]
      · have hi0 : i.val = 0 := by omega
        simp [hi0]
    simp only [nerveFace, nerveDegen]
    rw [hcd, hcd0, x.zero_eq, ab_sub_zero]
  face_degen_succ := by
    intro n i x
    have hmk : ∀ (a b : NerveSimplex G n), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    apply hmk
    funext k
    have hcd : codegen i (coface ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ k) = k := by
      apply Fin.ext
      simp only [coface, codegen]
      by_cases hk : k.val < i.val + 1
      · simp [hk, Nat.le_of_lt_succ hk]
      · simp [hk, show ¬(k.val + 1 ≤ i.val) by omega]
    have hcd0 : codegen i (coface ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ n⟩) =
        ⟨0, Nat.zero_lt_succ n⟩ := by
      apply Fin.ext
      simp only [coface, codegen]
      simp [Nat.zero_lt_succ]
    simp only [nerveFace, nerveDegen]
    rw [hcd, hcd0, x.zero_eq, ab_sub_zero]
  pt := ⟨fun _ => G.zero, rfl⟩
  fill2_0 := by
    intro e1 e2 _
    have hmk : ∀ (a b : NerveSimplex G 1), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    refine ⟨⟨fun k => if k.val = 0 then G.zero else if k.val = 1 then e2.val ⟨1, by omega⟩ else e1.val ⟨1, by omega⟩, rfl⟩, ?_, ?_⟩
    · apply hmk; funext k; match k with
      | ⟨0, _⟩ => simp only [nerveFace, coface]; rw [ab_sub_self, e1.zero_eq]
      | ⟨1, _⟩ => simp only [nerveFace, coface]; exact ab_sub_zero G _
    · apply hmk; funext k; match k with
      | ⟨0, _⟩ => simp only [nerveFace, coface]; rw [ab_sub_self, e2.zero_eq]
      | ⟨1, _⟩ => simp only [nerveFace, coface]; exact ab_sub_zero G _
  fill2_1 := by
    intro e0 e2 _
    have hmk : ∀ (a b : NerveSimplex G 1), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    refine ⟨⟨fun k => if k.val = 0 then G.zero else if k.val = 1 then e2.val ⟨1, by omega⟩ else G.add (e2.val ⟨1, by omega⟩) (e0.val ⟨1, by omega⟩), rfl⟩, ?_, ?_⟩
    · apply hmk; funext k; match k with
      | ⟨0, _⟩ => simp only [nerveFace, coface]; rw [ab_sub_self, e0.zero_eq]
      | ⟨1, _⟩ => simp only [nerveFace, coface]; exact ab_add_sub_cancel G _ _
    · apply hmk; funext k; match k with
      | ⟨0, _⟩ => simp only [nerveFace, coface]; rw [ab_sub_self, e2.zero_eq]
      | ⟨1, _⟩ => simp only [nerveFace, coface]; exact ab_sub_zero G _
  fill2_2 := by
    intro e0 e1 _
    have hmk : ∀ (a b : NerveSimplex G 1), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    refine ⟨⟨fun k => if k.val = 0 then G.zero else if k.val = 1 then G.sub (e1.val ⟨1, by omega⟩) (e0.val ⟨1, by omega⟩) else e1.val ⟨1, by omega⟩, rfl⟩, ?_, ?_⟩
    · apply hmk; funext k; match k with
      | ⟨0, _⟩ => simp only [nerveFace, coface]; rw [ab_sub_self, e0.zero_eq]
      | ⟨1, _⟩ => simp only [nerveFace, coface]; exact ab_sub_sub_self G _ _
    · apply hmk; funext k; match k with
      | ⟨0, _⟩ => simp only [nerveFace, coface]; rw [ab_sub_self, e1.zero_eq]
      | ⟨1, _⟩ => simp only [nerveFace, coface]; exact ab_sub_zero G _

private def mapNerveAb {G H : AbGrp} (f : AbHom G H) : PointedMap (NerveAb G) (NerveAb H) where
  toFun := fun _ x => ⟨fun k => f.toFun (x.val k), by rw [x.zero_eq, f.map_zero]⟩
  map_face := by
    intro n i x
    have hmk : ∀ (a b : NerveSimplex H n), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    apply hmk; funext k
    simp only [NerveAb, nerveFace]
    exact abHom_map_sub f _ _
  map_degen := fun _ _ => rfl
  map_pt := by
    have hmk : ∀ (a b : NerveSimplex H 0), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    apply hmk; funext k
    exact f.map_zero

private def evalZ {A : Type} (h : A → Int) : List (A × Int) → Int
  | [] => 0
  | (a, c) :: xs => c * h a + evalZ h xs

private theorem evalZ_append {A : Type} (h : A → Int) (l₁ l₂ : List (A × Int)) :
    evalZ h (l₁ ++ l₂) = evalZ h l₁ + evalZ h l₂ := by
  induction l₁ with
  | nil => simp [evalZ]
  | cons p xs ih =>
    cases p with | mk a c =>
    simp only [List.cons_append, evalZ, ih]
    omega

private theorem evalZ_neg {A : Type} (h : A → Int) (l : List (A × Int)) :
    evalZ h (l.map (fun p => (p.1, -p.2))) = -evalZ h l := by
  induction l with
  | nil => rfl
  | cons p xs ih =>
    cases p with | mk a c =>
    simp only [List.map, evalZ, ih, Int.neg_mul]
    omega

private theorem evalZ_map {A B : Type} (f : A → B) (h : B → Int) (l : List (A × Int)) :
    evalZ h (l.map (fun p => (f p.1, p.2))) = evalZ (fun a => h (f a)) l := by
  induction l with
  | nil => rfl
  | cons p xs ih =>
    cases p with | mk a c =>
    simp only [List.map, evalZ, ih]

private def FreeAbRel (A : Type) (a₀ : A) (l₁ l₂ : List (A × Int)) : Prop :=
  ∀ h : A → Int, h a₀ = 0 → evalZ h l₁ = evalZ h l₂

private def freeAbAdd (A : Type) (a₀ : A) :
    Quot (FreeAbRel A a₀) → Quot (FreeAbRel A a₀) → Quot (FreeAbRel A a₀) :=
  Quot.lift
    (fun l₁ => Quot.lift (fun l₂ => Quot.mk (FreeAbRel A a₀) (l₁ ++ l₂)) (by
      intro l₂ l₂' h2
      apply Quot.sound
      intro h hh0
      rw [evalZ_append, evalZ_append, h2 h hh0]))
    (by
      intro l₁ l₁' h1
      funext y
      induction y using Quot.ind with | _ l₂ =>
      apply Quot.sound
      intro h hh0
      rw [evalZ_append, evalZ_append, h1 h hh0])

private def FreeAb (A : Type) (a₀ : A) : AbGrp where
  carrier := Quot (FreeAbRel A a₀)
  zero := Quot.mk (FreeAbRel A a₀) []
  add := freeAbAdd A a₀
  neg := Quot.lift (fun l => Quot.mk (FreeAbRel A a₀) (l.map (fun p => (p.1, -p.2)))) (by
    intro l₁ l₂ h12
    apply Quot.sound
    intro h hh0
    rw [evalZ_neg, evalZ_neg, h12 h hh0])
  add_assoc := by
    intro a b c
    induction a using Quot.ind with | _ l1 =>
    induction b using Quot.ind with | _ l2 =>
    induction c using Quot.ind with | _ l3 =>
    apply Quot.sound
    intro h _
    simp only [evalZ_append]
    omega
  zero_add := by
    intro a
    induction a using Quot.ind with | _ l =>
    rfl
  add_zero := by
    intro a
    induction a using Quot.ind with | _ l =>
    apply Quot.sound
    intro h _
    rw [evalZ_append]
    simp [evalZ]
  add_left_neg := by
    intro a
    induction a using Quot.ind with | _ l =>
    apply Quot.sound
    intro h _
    rw [evalZ_append, evalZ_neg]
    simp [evalZ]; omega
  add_comm := by
    intro a b
    induction a using Quot.ind with | _ l1 =>
    induction b using Quot.ind with | _ l2 =>
    apply Quot.sound
    intro h _
    rw [evalZ_append, evalZ_append]
    omega

private def freeAbMap {A B : Type} {a₀ : A} {b₀ : B} (f : A → B) (hf : f a₀ = b₀) :
    AbHom (FreeAb A a₀) (FreeAb B b₀) where
  toFun := Quot.lift (fun l => Quot.mk (FreeAbRel B b₀) (l.map (fun p => (f p.1, p.2)))) (by
    intro l₁ l₂ h12
    apply Quot.sound
    intro h hh0
    rw [evalZ_map, evalZ_map]
    exact h12 (fun a => h (f a)) (by rw [hf, hh0]))
  map_zero := rfl
  map_add := by
    intro x y
    induction x using Quot.ind with | _ l1 =>
    induction y using Quot.ind with | _ l2 =>
    apply Quot.sound
    intro h _
    rw [evalZ_map, evalZ_append, evalZ_append, evalZ_map, evalZ_map]

private theorem freeAbMap_id_eq {A : Type} {a₀ : A} (f : A → A) (hf : f a₀ = a₀)
    (hid : ∀ a : A, f a = a) (v : (FreeAb A a₀).carrier) :
    (freeAbMap f hf).toFun v = v := by
  induction v using Quot.ind with | _ l =>
  apply Quot.sound
  intro h _
  rw [evalZ_map]
  have hfun : (fun a => h (f a)) = h := by funext a; rw [hid a]
  rw [hfun]

private theorem freeAbMap_comp_eq {A B C : Type} {a₀ : A} {b₀ : B} {c₀ : C}
    (g : B → C) (hg : g b₀ = c₀) (f : A → B) (hf : f a₀ = b₀)
    (gf : A → C) (hgf : gf a₀ = c₀) (hcmp : ∀ a : A, gf a = g (f a))
    (v : (FreeAb A a₀).carrier) :
    (freeAbMap gf hgf).toFun v = (freeAbMap g hg).toFun ((freeAbMap f hf).toFun v) := by
  induction v using Quot.ind with | _ l =>
  apply Quot.sound
  intro h _
  simp only [evalZ_map]
  have hfun : (fun a => h (gf a)) = (fun a => h (g (f a))) := by funext a; rw [hcmp a]
  rw [hfun]

private def mapPi0Ptd {K L : PointedKan} (f : PointedMap K L) : Pi0 K → Pi0 L :=
  Quot.lift (fun x => Quot.mk (PathRel L) (f.toFun 0 x)) (by
    intro x y ⟨e, h1, h0⟩
    apply Quot.sound
    exact ⟨f.toFun 1 e, by rw [← f.map_face, h1], by rw [← f.map_face, h0]⟩)

private theorem mapPi0Ptd_pt {K L : PointedKan} (f : PointedMap K L) :
    mapPi0Ptd f (Quot.mk (PathRel K) K.pt) = Quot.mk (PathRel L) L.pt := by
  change Quot.mk (PathRel L) (f.toFun 0 K.pt) = Quot.mk (PathRel L) L.pt
  rw [f.map_pt]

private def evalZLift {A : Type} {a₀ : A} (h : A → Int) (hh0 : h a₀ = 0) :
    (FreeAb A a₀).carrier → Int :=
  Quot.lift (evalZ h) (fun _ _ hrel => hrel h hh0)

private theorem evalZLift_sub {A : Type} {a₀ : A} (h : A → Int) (hh0 : h a₀ = 0)
    (a b : (FreeAb A a₀).carrier) :
    evalZLift h hh0 ((FreeAb A a₀).sub a b) = evalZLift h hh0 a - evalZLift h hh0 b := by
  induction a using Quot.ind with | _ la =>
  induction b using Quot.ind with | _ lb =>
  change evalZ h (la ++ lb.map (fun p => (p.1, -p.2))) = evalZ h la - evalZ h lb
  rw [evalZ_append, evalZ_neg]
  omega

private def evalZHom {A : Type} {a₀ : A} (h : A → Int) (hh0 : h a₀ = 0) :
    PointedMap (NerveAb (FreeAb A a₀)) BZ where
  toFun := fun _ x =>
    ⟨fun k => evalZLift h hh0 (x.val k),
     by rw [x.zero_eq]; rfl⟩
  map_face := by
    intro n i x
    have hmk : ∀ (a b : BZSimplex n), a.val = b.val → a = b := by
      intro a b heq; cases a; cases b; simp only at heq; subst heq; rfl
    apply hmk; funext k
    simp only [NerveAb, nerveFace, BZ, bzFace]
    exact evalZLift_sub h hh0 _ _
  map_degen := fun _ _ => rfl
  map_pt := by
    have hmk : ∀ (a b : BZSimplex 0), a.val = b.val → a = b := by
      intro a b heq; cases a; cases b; simp only at heq; subst heq; rfl
    apply hmk; funext k; rfl

private def zToInt (x : intDomainZ.carrier) : Int := x

private def gmEvalZ : Pi0 (GmMot.eval intDomainZ) → Int :=
  Quot.lift (fun u : Units intDomainZ => if zToInt u.val = 1 then 0 else 1) (by
    intro u₁ u₂ ⟨e, h1, h0⟩
    change e = u₁ at h1
    change e = u₂ at h0
    subst h1; subst h0; rfl)

private theorem gmEvalZ_pt :
    gmEvalZ (Quot.mk (PathRel (GmMot.eval intDomainZ)) (GmMot.eval intDomainZ).pt) = 0 :=
  rfl

private theorem nerveSimplex_ext {G : AbGrp} {n : Nat} {a b : NerveSimplex G n}
    (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

private theorem bzSimplex_ext {n : Nat} {a b : BZSimplex n} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

private theorem loop_ext {K : PointedKan} {a b : Loop K} (h : a.edge = b.edge) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

private def concreteRealization : ComplexRealization where
  realizeObj := fun X =>
    NerveAb (FreeAb (Pi0 (X.eval intDomainZ)) (Quot.mk (PathRel (X.eval intDomainZ)) (X.eval intDomainZ).pt))
  realizeMap := fun f =>
    mapNerveAb (freeAbMap (mapPi0Ptd (f.app intDomainZ)) (mapPi0Ptd_pt (f.app intDomainZ)))
  realize_id := by
    intro X n x
    apply nerveSimplex_ext; funext k
    exact freeAbMap_id_eq (mapPi0Ptd ((MotMap.id X).app intDomainZ))
      (mapPi0Ptd_pt ((MotMap.id X).app intDomainZ))
      (fun a => by induction a using Quot.ind with | _ u => rfl)
      (x.val k)
  realize_comp := by
    intro X Y Z g f n x
    apply nerveSimplex_ext; funext k
    exact freeAbMap_comp_eq
      (mapPi0Ptd (g.app intDomainZ)) (mapPi0Ptd_pt (g.app intDomainZ))
      (mapPi0Ptd (f.app intDomainZ)) (mapPi0Ptd_pt (f.app intDomainZ))
      (mapPi0Ptd ((MotMap.comp g f).app intDomainZ)) (mapPi0Ptd_pt ((MotMap.comp g f).app intDomainZ))
      (fun a => by induction a using Quot.ind with | _ u => rfl)
      (x.val k)
  realize_pt := by
    have hsubG : ∀ a b : (FreeAb (Pi0 ptKan) (Quot.mk (PathRel ptKan) ptKan.pt)).carrier, a = b := by
      intro a b
      induction a using Quot.ind with | _ l1 =>
      induction b using Quot.ind with | _ l2 =>
      apply Quot.sound
      intro h hh0
      have hall0 : ∀ l : List (Pi0 ptKan × Int), evalZ h l = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons p xs ih =>
          cases p with | mk u c =>
          simp only [evalZ, ih]
          rw [pi0_ptKan_subsingleton u (Quot.mk (PathRel ptKan) ptKan.pt), hh0]
          omega
      rw [hall0 l1, hall0 l2]
    constructor
    · intro x y
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      have hab : a = b := nerveSimplex_ext (by funext k; exact hsubG (a.val k) (b.val k))
      rw [hab]
    · intro x y
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      have hab : a = b := loop_ext (nerveSimplex_ext (by funext k; exact hsubG (a.edge.val k) (b.edge.val k)))
      rw [hab]
  realize_Gm_to_BZ := evalZHom gmEvalZ gmEvalZ_pt
  realize_Gm_pi1_surj := by
    intro z
    induction z using Quot.ind with
    | _ γ =>
      let n : Int := bzEdgeVal γ.edge
      let negOneUnit : Units intDomainZ := ⟨intDomainZ.neg intDomainZ.one, intDomainZ.neg intDomainZ.one, rfl⟩
      let genEl : (FreeAb (Pi0 (GmMot.eval intDomainZ))
          (Quot.mk (PathRel (GmMot.eval intDomainZ)) (GmMot.eval intDomainZ).pt)).carrier :=
        Quot.mk (FreeAbRel _ _) [(Quot.mk (PathRel (GmMot.eval intDomainZ)) negOneUnit, n)]
      let loopG : Loop (NerveAb (FreeAb (Pi0 (GmMot.eval intDomainZ))
          (Quot.mk (PathRel (GmMot.eval intDomainZ)) (GmMot.eval intDomainZ).pt))) :=
        { edge := ⟨fun k => if k.val = 0 then Quot.mk _ [] else genEl, rfl⟩
          src_eq := by
            apply nerveSimplex_ext; funext k; match k with
            | ⟨0, _⟩ => simp only [NerveAb, nerveFace]; exact ab_sub_self _ _
          tgt_eq := by
            apply nerveSimplex_ext; funext k; match k with
            | ⟨0, _⟩ => simp only [NerveAb, nerveFace]; exact ab_sub_self _ _ }
      refine ⟨Quot.mk (LoopRel _) loopG, ?_⟩
      have hmap_eq : mapLoop (evalZHom gmEvalZ gmEvalZ_pt) loopG = γ := by
        apply loop_ext
        apply bzSimplex_ext
        funext k; match k with
        | ⟨0, _⟩ =>
          change 0 = γ.edge.val ⟨0, by omega⟩
          exact γ.edge.zero_eq.symm
        | ⟨1, _⟩ =>
          change n * (if (-1 : Int) = 1 then 0 else 1) + 0 = γ.edge.val ⟨1, by omega⟩
          change n * 1 + 0 = n
          omega
      change Quot.mk (LoopRel BZ) (mapLoop (evalZHom gmEvalZ gmEvalZ_pt) loopG) = Quot.mk (LoopRel BZ) γ
      rw [hmap_eq]

end OMA.P_mo_377568

theorem OMA.solution : type_of% @OMA.S_mo_377568.main :=
  ⟨OMA.P_mo_377568.polyUnit_eq_const,
   OMA.P_mo_377568.constPolyUnit_inj,
   OMA.P_mo_377568.mot_fiber_seq_Gm,
   OMA.P_mo_377568.not_fiber_seq_of_realization,
   fun T => ⟨OMA.S_mo_377568.ptMot, OMA.S_mo_377568.ptMot, OMA.S_mo_377568.GmMot,
             OMA.S_mo_377568.MotMap.id OMA.S_mo_377568.ptMot, OMA.S_mo_377568.gmBasepointMap,
             OMA.P_mo_377568.mot_fiber_seq_Gm, OMA.P_mo_377568.not_fiber_seq_of_realization T⟩,
   ⟨OMA.P_mo_377568.concreteRealization⟩⟩
