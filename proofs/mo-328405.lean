import OMAStatements.S_mo_328405

namespace OMA.S_mo_328405.Proof

open OMA.S_mo_328405
open scoped TensorProduct

private lemma diagCoproduct_ι (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L]
    (x : L) :
    diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) =
      UniversalEnvelopingAlgebra.ι R x ⊗ₜ[R] (1 : UniversalEnvelopingAlgebra R L) +
      (1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R x := by
  unfold diagCoproduct
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  simp [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]

private lemma counit_ι (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L]
    (x : L) : counit R L (UniversalEnvelopingAlgebra.ι R x) = 0 := by
  unfold counit
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private lemma uea_subalgebra_eq_top_of_range_ι (R : Type) [CommRing R]
    (L : Type) [LieRing L] [LieAlgebra R L]
    (S : Subalgebra R (UniversalEnvelopingAlgebra R L))
    (hι : ∀ x : L, UniversalEnvelopingAlgebra.ι R x ∈ S) : S = ⊤ := by
  let _instU : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
  let _instS : LieRing S := LieRing.ofAssociativeRing
  let f : L →ₗ⁅R⁆ S :=
    { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι R x, hι x⟩
      map_add' := fun x y => Subtype.ext (map_add (UniversalEnvelopingAlgebra.ι R) x y)
      map_smul' := fun r x => Subtype.ext (map_smul (UniversalEnvelopingAlgebra.ι R) r x)
      map_lie' := fun {x y} => by
        apply Subtype.ext
        change UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ =
          UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y -
          UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x
        exact (UniversalEnvelopingAlgebra.ι R).map_lie x y }
  let g : UniversalEnvelopingAlgebra R L →ₐ[R] S := UniversalEnvelopingAlgebra.lift R f
  have hcomp : S.val.comp g = AlgHom.id R (UniversalEnvelopingAlgebra R L) := by
    apply UniversalEnvelopingAlgebra.hom_ext R
    apply LieHom.ext
    intro x
    change (g (UniversalEnvelopingAlgebra.ι R x) : UniversalEnvelopingAlgebra R L) =
      UniversalEnvelopingAlgebra.ι R x
    simp [g, f]
  rw [eq_top_iff]
  intro u _
  have hu : (g u : UniversalEnvelopingAlgebra R L) = u := by
    exact AlgHom.congr_fun hcomp u
  rw [← hu]
  exact (g u).2

private lemma centralizer_range_ι_eq (R : Type) [CommRing R]
    (L : Type) [LieRing L] [LieAlgebra R L] :
    Subalgebra.centralizer R
      (Set.range (fun x : L => diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x))) =
      diagCentralizer R L := by
  ext z
  simp only [diagCentralizer, Subalgebra.mem_centralizer_iff, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro hz u
    let S : Subalgebra R (UniversalEnvelopingAlgebra R L) :=
      (Subalgebra.centralizer R ({z} : Set _)).comap (diagCoproduct R L)
    have hS : S = ⊤ := by
      apply uea_subalgebra_eq_top_of_range_ι R L S
      intro x
      change diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) ∈
        Subalgebra.centralizer R ({z} : Set _)
      rw [Subalgebra.mem_centralizer_iff]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      rw [hw]
      exact (hz x).symm
    have hu : u ∈ S := by
      rw [hS]
      trivial
    change diagCoproduct R L u ∈ Subalgebra.centralizer R ({z} : Set _) at hu
    rw [Subalgebra.mem_centralizer_iff] at hu
    exact (hu z (Set.mem_singleton z)).symm
  · intro hz x
    exact hz (UniversalEnvelopingAlgebra.ι R x)

private lemma coalgebra_and_flip_invariance (R : Type) [CommRing R]
    (L : Type) [LieRing L] [LieAlgebra R L] :
    ((Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
        (UniversalEnvelopingAlgebra R L)).toAlgHom.comp (diagCoproduct R L) =
      diagCoproduct R L) ∧
    ((Algebra.TensorProduct.lid R (UniversalEnvelopingAlgebra R L)).toAlgHom.comp
      ((Algebra.TensorProduct.map (counit R L)
        (AlgHom.id R (UniversalEnvelopingAlgebra R L))).comp (diagCoproduct R L)) =
      AlgHom.id R (UniversalEnvelopingAlgebra R L)) ∧
    ((Algebra.TensorProduct.rid R R (UniversalEnvelopingAlgebra R L)).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id R (UniversalEnvelopingAlgebra R L))
        (counit R L)).comp (diagCoproduct R L)) =
      AlgHom.id R (UniversalEnvelopingAlgebra R L)) ∧
    (∀ z, z ∈ diagCentralizer R L ↔
      Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
        (UniversalEnvelopingAlgebra R L) z ∈ diagCentralizer R L) := by
  let _instU : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
  let _instT : LieRing (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :=
    LieRing.ofAssociativeRing
  have hcocomm : (Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
      (UniversalEnvelopingAlgebra R L)).toAlgHom.comp (diagCoproduct R L) =
      diagCoproduct R L := by
    apply UniversalEnvelopingAlgebra.hom_ext R
    apply LieHom.ext
    intro x
    change Algebra.TensorProduct.comm R _ _ (diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x)) =
      diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x)
    rw [diagCoproduct_ι, map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
      add_comm]
  have hlid : (Algebra.TensorProduct.lid R (UniversalEnvelopingAlgebra R L)).toAlgHom.comp
      ((Algebra.TensorProduct.map (counit R L)
        (AlgHom.id R (UniversalEnvelopingAlgebra R L))).comp (diagCoproduct R L)) =
      AlgHom.id R (UniversalEnvelopingAlgebra R L) := by
    apply UniversalEnvelopingAlgebra.hom_ext R
    apply LieHom.ext
    intro x
    change Algebra.TensorProduct.lid R _
      (Algebra.TensorProduct.map (counit R L) (AlgHom.id R _)
        (diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x))) =
      UniversalEnvelopingAlgebra.ι R x
    rw [diagCoproduct_ι, map_add, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, counit_ι, map_one]
    simp
  have hrid : (Algebra.TensorProduct.rid R R (UniversalEnvelopingAlgebra R L)).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id R (UniversalEnvelopingAlgebra R L))
        (counit R L)).comp (diagCoproduct R L)) =
      AlgHom.id R (UniversalEnvelopingAlgebra R L) := by
    apply UniversalEnvelopingAlgebra.hom_ext R
    apply LieHom.ext
    intro x
    change Algebra.TensorProduct.rid R R _
      (Algebra.TensorProduct.map (AlgHom.id R _) (counit R L)
        (diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x))) =
      UniversalEnvelopingAlgebra.ι R x
    rw [diagCoproduct_ι, map_add, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, counit_ι, map_one]
    simp
  refine ⟨hcocomm, hlid, hrid, fun z => ?_⟩
  let τ := Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
    (UniversalEnvelopingAlgebra R L)
  have hτΔ : ∀ u, τ (diagCoproduct R L u) = diagCoproduct R L u := fun u =>
    AlgHom.congr_fun hcocomm u
  simp only [diagCentralizer, Subalgebra.mem_centralizer_iff, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro hz u
    have h1 := congrArg τ (hz u)
    rw [map_mul, map_mul, hτΔ u] at h1
    exact h1
  · intro hτz u
    have h1 := hτz u
    rw [← hτΔ u, ← map_mul, ← map_mul] at h1
    exact τ.injective h1

private lemma center_embeddings (R : Type) [CommRing R]
    (L : Type) [LieRing L] [LieAlgebra R L] (c : UniversalEnvelopingAlgebra R L)
    (hc : c ∈ Subalgebra.center R (UniversalEnvelopingAlgebra R L)) :
    Algebra.TensorProduct.includeLeft (S := R) c ∈
      Subalgebra.center R
        (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) ∧
    Algebra.TensorProduct.includeRight c ∈
      Subalgebra.center R
        (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) ∧
    Algebra.TensorProduct.includeLeft (S := R) c ∈ diagCentralizer R L ∧
    Algebra.TensorProduct.includeRight c ∈ diagCentralizer R L ∧
    diagCoproduct R L c ∈ diagCentralizer R L := by
  rw [Subalgebra.mem_center_iff] at hc
  have hL : Algebra.TensorProduct.includeLeft (S := R) c ∈
      Subalgebra.center R
        (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) := by
    rw [Subalgebra.mem_center_iff]
    intro z
    rw [Algebra.TensorProduct.includeLeft_apply]
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · simp
    · intro a b
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        hc a, mul_one, one_mul]
    · intro x y hx hy
      rw [add_mul, mul_add, hx, hy]
  have hR : Algebra.TensorProduct.includeRight c ∈
      Subalgebra.center R
        (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) := by
    rw [Subalgebra.mem_center_iff]
    intro z
    rw [Algebra.TensorProduct.includeRight_apply]
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · simp
    · intro a b
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        hc b, mul_one, one_mul]
    · intro x y hx hy
      rw [add_mul, mul_add, hx, hy]
  have hL_cent : Algebra.TensorProduct.includeLeft (S := R) c ∈ diagCentralizer R L := by
    rw [diagCentralizer, Subalgebra.mem_centralizer_iff]
    intro g _
    exact (Subalgebra.mem_center_iff.mp hL) g
  have hR_cent : Algebra.TensorProduct.includeRight c ∈ diagCentralizer R L := by
    rw [diagCentralizer, Subalgebra.mem_centralizer_iff]
    intro g _
    exact (Subalgebra.mem_center_iff.mp hR) g
  have hΔ_cent : diagCoproduct R L c ∈ diagCentralizer R L := by
    rw [diagCentralizer, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨u, rfl⟩
    rw [← map_mul, ← map_mul, hc u]
  exact ⟨hL, hR, hL_cent, hR_cent, hΔ_cent⟩

private lemma comm_diag_tmul (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L]
    (x u v : L) :
    diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) *
      (UniversalEnvelopingAlgebra.ι R u ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R v) -
    (UniversalEnvelopingAlgebra.ι R u ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R v) *
      diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) =
    UniversalEnvelopingAlgebra.ι R ⁅x, u⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R v +
    UniversalEnvelopingAlgebra.ι R u ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅x, v⁆ := by
  rw [diagCoproduct_ι]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    LieHom.map_lie, LieRing.of_associative_ring_bracket,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

private lemma split_casimir_centralizer_and_pol (R : Type) [CommRing R]
    (L : Type) [LieRing L] [LieAlgebra R L] (n : ℕ) (e f : Fin n → L)
    (hinv : ∀ x : L, ∑ i : Fin n,
      (UniversalEnvelopingAlgebra.ι R ⁅x, e i⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R (f i) +
        UniversalEnvelopingAlgebra.ι R (e i) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅x, f i⁆) = 0) :
    splitCasimir R L e f ∈ diagCentralizer R L ∧
    diagCoproduct R L (quadraticCasimir R L e f) =
      Algebra.TensorProduct.includeLeft (S := R) (quadraticCasimir R L e f) +
      Algebra.TensorProduct.includeRight (quadraticCasimir R L e f) +
      splitCasimir R L e f + splitCasimir R L f e := by
  constructor
  · rw [← centralizer_range_ι_eq R L, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨x, rfl⟩
    apply sub_eq_zero.mp
    unfold splitCasimir
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc ∑ i : Fin n,
          (diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) *
            (UniversalEnvelopingAlgebra.ι R (e i) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R (f i)) -
          (UniversalEnvelopingAlgebra.ι R (e i) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R (f i)) *
            diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x))
        = ∑ i : Fin n,
          (UniversalEnvelopingAlgebra.ι R ⁅x, e i⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R (f i) +
            UniversalEnvelopingAlgebra.ι R (e i) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅x, f i⁆) :=
          Finset.sum_congr rfl fun i _ => comm_diag_tmul R L x (e i) (f i)
      _ = 0 := hinv x
  · unfold quadraticCasimir splitCasimir
    rw [map_sum, map_sum, map_sum]
    simp only [map_mul, diagCoproduct_ι, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Finset.sum_add_distrib]
    abel

private lemma uea_comm_mul (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L]
    (x u v : L) :
    UniversalEnvelopingAlgebra.ι R x *
        (UniversalEnvelopingAlgebra.ι R u * UniversalEnvelopingAlgebra.ι R v) -
      (UniversalEnvelopingAlgebra.ι R u * UniversalEnvelopingAlgebra.ι R v) *
        UniversalEnvelopingAlgebra.ι R x =
      UniversalEnvelopingAlgebra.ι R ⁅x, u⁆ * UniversalEnvelopingAlgebra.ι R v +
      UniversalEnvelopingAlgebra.ι R u * UniversalEnvelopingAlgebra.ι R ⁅x, v⁆ := by
  simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_mul, mul_sub, mul_assoc]
  abel

private lemma sl2_casimir_theorems (R : Type) [CommRing R]
    (L : Type) [LieRing L] [LieAlgebra R L] (h e f : L)
    (hhe : ⁅h, e⁆ = (2 : R) • e)
    (hhf : ⁅h, f⁆ = -((2 : R) • f))
    (hef : ⁅e, f⁆ = h)
    (hspan : ∀ x : L, ∃ a b c : R, x = a • h + b • e + c • f) :
    sl2SplitCasimir R L h e f ∈ diagCentralizer R L ∧
    Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
      (UniversalEnvelopingAlgebra R L) (sl2SplitCasimir R L h e f) =
      sl2SplitCasimir R L h e f ∧
    sl2QuadraticCasimir R L h e f ∈ Subalgebra.center R (UniversalEnvelopingAlgebra R L) ∧
    diagCoproduct R L (sl2QuadraticCasimir R L h e f) =
      Algebra.TensorProduct.includeLeft (S := R) (sl2QuadraticCasimir R L h e f) +
      Algebra.TensorProduct.includeRight (sl2QuadraticCasimir R L h e f) +
      (2 : R) • sl2SplitCasimir R L h e f := by
  have heh : ⁅e, h⁆ = -((2 : R) • e) := by
    rw [← lie_skew e h, hhe]
  have hfh : ⁅f, h⁆ = (2 : R) • f := by
    rw [← lie_skew f h, hhf, neg_neg]
  have hfe : ⁅f, e⁆ = -h := by
    rw [← lie_skew f e, hef]
  have hsplit_comm_gen : ∀ x : L,
      (UniversalEnvelopingAlgebra.ι R ⁅x, h⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R h +
        UniversalEnvelopingAlgebra.ι R h ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅x, h⁆) +
      (2 : R) • (UniversalEnvelopingAlgebra.ι R ⁅x, e⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R f +
        UniversalEnvelopingAlgebra.ι R e ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅x, f⁆) +
      (2 : R) • (UniversalEnvelopingAlgebra.ι R ⁅x, f⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R e +
        UniversalEnvelopingAlgebra.ι R f ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅x, e⁆) = 0 →
      diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) * sl2SplitCasimir R L h e f =
      sl2SplitCasimir R L h e f * diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) := by
    intro x h0
    apply sub_eq_zero.mp
    unfold sl2SplitCasimir
    have h1 := comm_diag_tmul R L x h h
    have h2 := comm_diag_tmul R L x e f
    have h3 := comm_diag_tmul R L x f e
    calc diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) *
            (UniversalEnvelopingAlgebra.ι R h ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R h +
              (2 : R) • (UniversalEnvelopingAlgebra.ι R e ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R f) +
              (2 : R) • (UniversalEnvelopingAlgebra.ι R f ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R e)) -
          (UniversalEnvelopingAlgebra.ι R h ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R h +
            (2 : R) • (UniversalEnvelopingAlgebra.ι R e ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R f) +
            (2 : R) • (UniversalEnvelopingAlgebra.ι R f ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R e)) *
            diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x)
        = (diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) *
              (UniversalEnvelopingAlgebra.ι R h ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R h) -
            (UniversalEnvelopingAlgebra.ι R h ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R h) *
              diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x)) +
          (2 : R) • (diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) *
              (UniversalEnvelopingAlgebra.ι R e ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R f) -
            (UniversalEnvelopingAlgebra.ι R e ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R f) *
              diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x)) +
          (2 : R) • (diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) *
              (UniversalEnvelopingAlgebra.ι R f ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R e) -
            (UniversalEnvelopingAlgebra.ι R f ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R e) *
              diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x)) := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
          abel
      _ = (UniversalEnvelopingAlgebra.ι R ⁅x, h⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R h +
            UniversalEnvelopingAlgebra.ι R h ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅x, h⁆) +
          (2 : R) • (UniversalEnvelopingAlgebra.ι R ⁅x, e⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R f +
            UniversalEnvelopingAlgebra.ι R e ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅x, f⁆) +
          (2 : R) • (UniversalEnvelopingAlgebra.ι R ⁅x, f⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R e +
            UniversalEnvelopingAlgebra.ι R f ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅x, e⁆) := by
          rw [h1, h2, h3]
      _ = 0 := h0
  have hsplit_h : diagCoproduct R L (UniversalEnvelopingAlgebra.ι R h) * sl2SplitCasimir R L h e f =
      sl2SplitCasimir R L h e f * diagCoproduct R L (UniversalEnvelopingAlgebra.ι R h) := by
    apply hsplit_comm_gen
    simp only [lie_self, hhe, hhf, two_smul, map_zero, map_neg, map_add,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  have hsplit_e : diagCoproduct R L (UniversalEnvelopingAlgebra.ι R e) * sl2SplitCasimir R L h e f =
      sl2SplitCasimir R L h e f * diagCoproduct R L (UniversalEnvelopingAlgebra.ι R e) := by
    apply hsplit_comm_gen
    simp only [lie_self, heh, hef, two_smul, map_zero, map_neg, map_add,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  have hsplit_f : diagCoproduct R L (UniversalEnvelopingAlgebra.ι R f) * sl2SplitCasimir R L h e f =
      sl2SplitCasimir R L h e f * diagCoproduct R L (UniversalEnvelopingAlgebra.ι R f) := by
    apply hsplit_comm_gen
    simp only [lie_self, hfh, hfe, two_smul, map_zero, map_neg, map_add,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  have hsplit_mem : sl2SplitCasimir R L h e f ∈ diagCentralizer R L := by
    rw [← centralizer_range_ι_eq R L, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨x, rfl⟩
    rcases hspan x with ⟨a, b, c, rfl⟩
    simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      hsplit_h, hsplit_e, hsplit_f]
  have hsplit_sym : Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
      (UniversalEnvelopingAlgebra R L) (sl2SplitCasimir R L h e f) =
      sl2SplitCasimir R L h e f := by
    unfold sl2SplitCasimir
    simp only [map_add, map_smul, Algebra.TensorProduct.comm_tmul]
    abel
  have hquad_comm_gen : ∀ x : L,
      (UniversalEnvelopingAlgebra.ι R ⁅x, h⁆ * UniversalEnvelopingAlgebra.ι R h +
        UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R ⁅x, h⁆) +
      (2 : R) • (UniversalEnvelopingAlgebra.ι R ⁅x, e⁆ * UniversalEnvelopingAlgebra.ι R f +
        UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R ⁅x, f⁆) +
      (2 : R) • (UniversalEnvelopingAlgebra.ι R ⁅x, f⁆ * UniversalEnvelopingAlgebra.ι R e +
        UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R ⁅x, e⁆) = 0 →
      UniversalEnvelopingAlgebra.ι R x * sl2QuadraticCasimir R L h e f =
      sl2QuadraticCasimir R L h e f * UniversalEnvelopingAlgebra.ι R x := by
    intro x h0
    apply sub_eq_zero.mp
    unfold sl2QuadraticCasimir
    have h1 := uea_comm_mul R L x h h
    have h2 := uea_comm_mul R L x e f
    have h3 := uea_comm_mul R L x f e
    calc UniversalEnvelopingAlgebra.ι R x *
            (UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R h +
              (2 : R) • (UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R f) +
              (2 : R) • (UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R e)) -
          (UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R h +
            (2 : R) • (UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R f) +
            (2 : R) • (UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R e)) *
            UniversalEnvelopingAlgebra.ι R x
        = (UniversalEnvelopingAlgebra.ι R x *
              (UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R h) -
            (UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R h) *
              UniversalEnvelopingAlgebra.ι R x) +
          (2 : R) • (UniversalEnvelopingAlgebra.ι R x *
              (UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R f) -
            (UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R f) *
              UniversalEnvelopingAlgebra.ι R x) +
          (2 : R) • (UniversalEnvelopingAlgebra.ι R x *
              (UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R e) -
            (UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R e) *
              UniversalEnvelopingAlgebra.ι R x) := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
          abel
      _ = (UniversalEnvelopingAlgebra.ι R ⁅x, h⁆ * UniversalEnvelopingAlgebra.ι R h +
            UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R ⁅x, h⁆) +
          (2 : R) • (UniversalEnvelopingAlgebra.ι R ⁅x, e⁆ * UniversalEnvelopingAlgebra.ι R f +
            UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R ⁅x, f⁆) +
          (2 : R) • (UniversalEnvelopingAlgebra.ι R ⁅x, f⁆ * UniversalEnvelopingAlgebra.ι R e +
            UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R ⁅x, e⁆) := by
          rw [h1, h2, h3]
      _ = 0 := h0
  have hquad_h : UniversalEnvelopingAlgebra.ι R h * sl2QuadraticCasimir R L h e f =
      sl2QuadraticCasimir R L h e f * UniversalEnvelopingAlgebra.ι R h := by
    apply hquad_comm_gen
    simp only [lie_self, hhe, hhf, two_smul, map_zero, map_neg, map_add,
      zero_mul, mul_zero, neg_mul, mul_neg, add_mul, mul_add]
    abel
  have hquad_e : UniversalEnvelopingAlgebra.ι R e * sl2QuadraticCasimir R L h e f =
      sl2QuadraticCasimir R L h e f * UniversalEnvelopingAlgebra.ι R e := by
    apply hquad_comm_gen
    simp only [lie_self, heh, hef, two_smul, map_zero, map_neg, map_add,
      zero_mul, mul_zero, neg_mul, mul_neg, add_mul, mul_add]
    abel
  have hquad_f : UniversalEnvelopingAlgebra.ι R f * sl2QuadraticCasimir R L h e f =
      sl2QuadraticCasimir R L h e f * UniversalEnvelopingAlgebra.ι R f := by
    apply hquad_comm_gen
    simp only [lie_self, hfh, hfe, two_smul, map_zero, map_neg, map_add,
      zero_mul, mul_zero, neg_mul, mul_neg, add_mul, mul_add]
    abel
  have hquad_center : sl2QuadraticCasimir R L h e f ∈
      Subalgebra.center R (UniversalEnvelopingAlgebra R L) := by
    rw [Subalgebra.mem_center_iff]
    intro u
    let S : Subalgebra R (UniversalEnvelopingAlgebra R L) :=
      Subalgebra.centralizer R ({sl2QuadraticCasimir R L h e f} : Set _)
    have hS : S = ⊤ := by
      apply uea_subalgebra_eq_top_of_range_ι R L S
      intro x
      rw [Subalgebra.mem_centralizer_iff]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      rw [hw]
      rcases hspan x with ⟨a, b, c, rfl⟩
      simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        hquad_h, hquad_e, hquad_f]
    have hu : u ∈ S := by
      rw [hS]
      trivial
    exact ((Subalgebra.mem_centralizer_iff R).mp hu (sl2QuadraticCasimir R L h e f)
      (Set.mem_singleton _)).symm
  have hquad_pol : diagCoproduct R L (sl2QuadraticCasimir R L h e f) =
      Algebra.TensorProduct.includeLeft (S := R) (sl2QuadraticCasimir R L h e f) +
      Algebra.TensorProduct.includeRight (sl2QuadraticCasimir R L h e f) +
      (2 : R) • sl2SplitCasimir R L h e f := by
    unfold sl2QuadraticCasimir sl2SplitCasimir
    simp only [map_add, map_mul, diagCoproduct_ι,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      smul_add, two_smul]
    abel
  exact ⟨hsplit_mem, hsplit_sym, hquad_center, hquad_pol⟩

private lemma abelian_centralizer_eq_top (R : Type) [CommRing R]
    (L : Type) [LieRing L] [LieAlgebra R L] (hab : ∀ x y : L, ⁅x, y⁆ = 0) :
    diagCentralizer R L = ⊤ := by
  have hι_center : ∀ y : L, UniversalEnvelopingAlgebra.ι R y ∈
      Subalgebra.center R (UniversalEnvelopingAlgebra R L) := by
    intro y
    rw [Subalgebra.mem_center_iff]
    intro u
    let S : Subalgebra R (UniversalEnvelopingAlgebra R L) :=
      Subalgebra.centralizer R ({UniversalEnvelopingAlgebra.ι R y} : Set _)
    have hS : S = ⊤ := by
      apply uea_subalgebra_eq_top_of_range_ι R L S
      intro x
      rw [Subalgebra.mem_centralizer_iff]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      rw [hw]
      let _instU : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
      have hlie : UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y -
          UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x = 0 := by
        have h1 : UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ =
            UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y -
            UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x :=
          (UniversalEnvelopingAlgebra.ι R).map_lie x y
        rw [← h1, hab x y, map_zero]
      exact (sub_eq_zero.mp hlie).symm
    have hu : u ∈ S := by
      rw [hS]
      trivial
    exact ((Subalgebra.mem_centralizer_iff R).mp hu (UniversalEnvelopingAlgebra.ι R y)
      (Set.mem_singleton _)).symm
  have huea_comm : ∀ a b : UniversalEnvelopingAlgebra R L, a * b = b * a := by
    intro a b
    let S : Subalgebra R (UniversalEnvelopingAlgebra R L) :=
      Subalgebra.centralizer R ({b} : Set _)
    have hS : S = ⊤ := by
      apply uea_subalgebra_eq_top_of_range_ι R L S
      intro x
      rw [Subalgebra.mem_centralizer_iff]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      rw [hw]
      exact (Subalgebra.mem_center_iff.mp (hι_center x)) b
    have ha : a ∈ S := by
      rw [hS]
      trivial
    exact ((Subalgebra.mem_centralizer_iff R).mp ha b (Set.mem_singleton _)).symm
  rw [eq_top_iff]
  intro z _
  rw [diagCentralizer, Subalgebra.mem_centralizer_iff]
  intro g _
  refine TensorProduct.induction_on g ?_ ?_ ?_
  · simp
  · intro a b
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · simp
    · intro c d
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        huea_comm a c, huea_comm b d]
    · intro x y hx hy
      rw [mul_add, add_mul, hx, hy]
  · intro x y hx hy
    rw [add_mul, mul_add, hx, hy]

end OMA.S_mo_328405.Proof

theorem OMA.solution : type_of% @OMA.S_mo_328405.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_328405.Proof.centralizer_range_ι_eq
  · exact OMA.S_mo_328405.Proof.coalgebra_and_flip_invariance
  · exact OMA.S_mo_328405.Proof.center_embeddings
  · exact OMA.S_mo_328405.Proof.split_casimir_centralizer_and_pol
  · exact OMA.S_mo_328405.Proof.sl2_casimir_theorems
  · exact OMA.S_mo_328405.Proof.abelian_centralizer_eq_top
