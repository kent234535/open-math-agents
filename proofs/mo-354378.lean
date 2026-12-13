import OMAStatements.S_mo_354378

namespace OMA.S_mo_354378

private lemma mk_eq_zero_iff {k : Type} [CommRing k] {C : CochainComplex k} {n : ℕ}
    (z : cocycles C n) :
    (Submodule.Quotient.mk z : Cohom C n) = 0 ↔ z ∈ coboundaries C n :=
  Submodule.Quotient.mk_eq_zero (coboundaries C n)

private lemma mk_eq_mk_iff {k : Type} [CommRing k] {C : CochainComplex k} {n : ℕ}
    (z₁ z₂ : cocycles C n) :
    (Submodule.Quotient.mk z₁ : Cohom C n) = Submodule.Quotient.mk z₂ ↔
      z₁ - z₂ ∈ coboundaries C n := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]

private lemma cohomMap_mk {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) (n : ℕ) (z : cocycles C n) :
    cohomMap f n (Submodule.Quotient.mk z) = Submodule.Quotient.mk (cocyclesMap f n z) :=
  rfl

private lemma lift_cocycle_mem {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) (n : ℕ) (z : cocycles D n) (x : (C.obj n).carrier)
    (hx : f.map n x = z.1) :
    C.d n x ∈ LinearMap.ker (f.map (n + 1)) := by
  change f.map (n + 1) (C.d n x) = 0
  rw [f.comm n x, hx]
  exact z.2

private def liftToRelCocycle {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) (n : ℕ) (z : cocycles D n) (x : (C.obj n).carrier)
    (hx : f.map n x = z.1) : cocycles (relComplex f) (n + 1) :=
  ⟨⟨C.d n x, lift_cocycle_mem f n z x hx⟩, by
    change (relComplex f).d (n + 1) ⟨C.d n x, _⟩ = 0
    apply Subtype.ext
    exact C.d_comp_d n x⟩

private lemma liftToRelCocycle_well_defined {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) (n : ℕ) (z : cocycles D n) (x₁ x₂ : (C.obj n).carrier)
    (hx₁ : f.map n x₁ = z.1) (hx₂ : f.map n x₂ = z.1) :
    (Submodule.Quotient.mk (liftToRelCocycle f n z x₁ hx₁) : Cohom (relComplex f) (n + 1)) =
      Submodule.Quotient.mk (liftToRelCocycle f n z x₂ hx₂) := by
  rw [mk_eq_mk_iff]
  refine ⟨⟨x₁ - x₂, ?_⟩, ?_⟩
  · change f.map n (x₁ - x₂) = 0
    rw [map_sub, hx₁, hx₂, sub_self]
  · apply Subtype.ext
    apply Subtype.ext
    exact map_sub (C.d n) x₁ x₂

private noncomputable def connectingOnCocycles {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) (hf : ∀ n : ℕ, Function.Surjective (f.map n)) (n : ℕ) :
    cocycles D n →ₗ[k] Cohom (relComplex f) (n + 1) where
  toFun z := Submodule.Quotient.mk (liftToRelCocycle f n z (hf n z.1).choose (hf n z.1).choose_spec)
  map_add' z₁ z₂ := by
    let x₁ := (hf n z₁.1).choose
    have hx₁ : f.map n x₁ = z₁.1 := (hf n z₁.1).choose_spec
    let x₂ := (hf n z₂.1).choose
    have hx₂ : f.map n x₂ = z₂.1 := (hf n z₂.1).choose_spec
    have hsum : f.map n (x₁ + x₂) = (z₁ + z₂).1 := by
      rw [map_add, hx₁, hx₂]
      rfl
    rw [liftToRelCocycle_well_defined f n (z₁ + z₂) _ (x₁ + x₂) _ hsum, ← Submodule.Quotient.mk_add]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    exact map_add (C.d n) x₁ x₂
  map_smul' c z := by
    let x := (hf n z.1).choose
    have hx : f.map n x = z.1 := (hf n z.1).choose_spec
    have hsmul : f.map n (c • x) = (c • z).1 := by
      rw [map_smul, hx]
      rfl
    change Submodule.Quotient.mk (liftToRelCocycle f n (c • z) _ _) =
      c • Submodule.Quotient.mk (liftToRelCocycle f n z x hx)
    rw [liftToRelCocycle_well_defined f n (c • z) _ (c • x) _ hsmul, ← Submodule.Quotient.mk_smul]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    exact map_smul (C.d n) c x

private lemma connectingOnCocycles_eq {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) (hf : ∀ n : ℕ, Function.Surjective (f.map n)) (n : ℕ)
    (z : cocycles D n) (x : (C.obj n).carrier) (hx : f.map n x = z.1) :
    connectingOnCocycles f hf n z = Submodule.Quotient.mk (liftToRelCocycle f n z x hx) :=
  liftToRelCocycle_well_defined f n z _ x _ hx

private noncomputable def connectingHom {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) (hf : ∀ n : ℕ, Function.Surjective (f.map n)) (n : ℕ) :
    Cohom D n →ₗ[k] Cohom (relComplex f) (n + 1) :=
  Submodule.liftQ (coboundaries D n) (connectingOnCocycles f hf n) (by
    cases n with
    | zero =>
      intro z hz
      change z = 0 at hz
      subst hz
      simp
    | succ m =>
      rintro z ⟨y, rfl⟩
      rcases hf m y with ⟨w, hw⟩
      have hlift : f.map (m + 1) (C.d m w) = (dToCocycles D m y).1 := by
        rw [f.comm m w, hw]
        rfl
      change connectingOnCocycles f hf (m + 1) (dToCocycles D m y) = 0
      rw [connectingOnCocycles_eq f hf (m + 1) (dToCocycles D m y) (C.d m w) hlift, mk_eq_zero_iff]
      have hzero : liftToRelCocycle f (m + 1) (dToCocycles D m y) (C.d m w) hlift = 0 := by
        apply Subtype.ext
        apply Subtype.ext
        exact C.d_comp_d m w
      rw [hzero]
      exact Submodule.zero_mem _)

private lemma connectingHom_mk {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) (hf : ∀ n : ℕ, Function.Surjective (f.map n)) (n : ℕ)
    (z : cocycles D n) (x : (C.obj n).carrier) (hx : f.map n x = z.1) :
    connectingHom f hf n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (liftToRelCocycle f n z x hx) :=
  connectingOnCocycles_eq f hf n z x hx

private lemma les_exact {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) (hf : ∀ n : ℕ, Function.Surjective (f.map n)) :
    Function.Injective (cohomMap (relIncl f) 0) ∧
    ∀ n : ℕ,
      LinearMap.ker (cohomMap f n) = LinearMap.range (cohomMap (relIncl f) n) ∧
      LinearMap.ker (connectingHom f hf n) = LinearMap.range (cohomMap f n) ∧
      LinearMap.ker (cohomMap (relIncl f) (n + 1)) = LinearMap.range (connectingHom f hf n) := by
  refine ⟨?_, fun n => ⟨?_, ?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨z, rfl⟩
    rw [LinearMap.mem_ker, cohomMap_mk, mk_eq_zero_iff] at hq
    change cocyclesMap (relIncl f) 0 z = 0 at hq
    have hz : z = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun t : cocycles C 0 => t.1) hq
    rw [hz]
    rfl
  · ext q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨z, rfl⟩
    constructor
    · intro hq
      rw [LinearMap.mem_ker, cohomMap_mk, mk_eq_zero_iff] at hq
      cases n with
      | zero =>
        change cocyclesMap f 0 z = 0 at hq
        have hfz : f.map 0 z.1 = 0 := congrArg Subtype.val hq
        let z' : cocycles (relComplex f) 0 := ⟨⟨z.1, hfz⟩, by
          apply Subtype.ext
          exact z.2⟩
        refine ⟨Submodule.Quotient.mk z', ?_⟩
        rw [cohomMap_mk]
        congr 1
      | succ m =>
        rcases hq with ⟨y, hy⟩
        rcases hf m y with ⟨w, hw⟩
        have hfz : f.map (m + 1) z.1 = D.d m y := (congrArg Subtype.val hy).symm
        let u : (C.obj (m + 1)).carrier := z.1 - C.d m w
        have hfu : f.map (m + 1) u = 0 := by
          change f.map (m + 1) (z.1 - C.d m w) = 0
          rw [map_sub, hfz, f.comm m w, hw, sub_self]
        have hdu : C.d (m + 1) u = 0 := by
          change C.d (m + 1) (z.1 - C.d m w) = 0
          rw [map_sub, z.2, C.d_comp_d m w, sub_self]
        let z' : cocycles (relComplex f) (m + 1) := ⟨⟨u, hfu⟩, by
          apply Subtype.ext
          exact hdu⟩
        refine ⟨Submodule.Quotient.mk z', ?_⟩
        rw [cohomMap_mk, mk_eq_mk_iff]
        refine ⟨-w, ?_⟩
        apply Subtype.ext
        change C.d m (-w) = u - z.1
        rw [map_neg]
        change -C.d m w = (z.1 - C.d m w) - z.1
        rw [sub_sub_cancel_left]
    · rintro ⟨p, hp⟩
      rw [← hp]
      rcases Submodule.Quotient.mk_surjective _ p with ⟨z', rfl⟩
      rw [LinearMap.mem_ker, cohomMap_mk, cohomMap_mk, mk_eq_zero_iff]
      have hzero : cocyclesMap f n (cocyclesMap (relIncl f) n z') = 0 := by
        apply Subtype.ext
        exact z'.1.2
      rw [hzero]
      exact Submodule.zero_mem _
  · ext q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨z, rfl⟩
    constructor
    · intro hq
      rcases hf n z.1 with ⟨x, hx⟩
      rw [LinearMap.mem_ker, connectingHom_mk f hf n z x hx, mk_eq_zero_iff] at hq
      rcases hq with ⟨u, hu⟩
      have hdx : C.d n x = C.d n u.1 := (congrArg (fun t => t.1.1) hu).symm
      let w : cocycles C n := ⟨x - u.1, by
        change C.d n (x - u.1) = 0
        rw [map_sub, hdx, sub_self]⟩
      refine ⟨Submodule.Quotient.mk w, ?_⟩
      rw [cohomMap_mk]
      congr 1
      apply Subtype.ext
      change f.map n (x - u.1) = z.1
      rw [map_sub, hx, u.2, sub_zero]
    · rintro ⟨p, hp⟩
      rw [← hp]
      rcases Submodule.Quotient.mk_surjective _ p with ⟨w, rfl⟩
      rw [LinearMap.mem_ker, cohomMap_mk, connectingHom_mk f hf n (cocyclesMap f n w) w.1 rfl,
        mk_eq_zero_iff]
      have hzero : liftToRelCocycle f n (cocyclesMap f n w) w.1 rfl = 0 := by
        apply Subtype.ext
        apply Subtype.ext
        exact w.2
      rw [hzero]
      exact Submodule.zero_mem _
  · ext q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨z, rfl⟩
    constructor
    · intro hq
      rw [LinearMap.mem_ker, cohomMap_mk, mk_eq_zero_iff] at hq
      rcases hq with ⟨x, hx⟩
      have hdx : C.d n x = z.1.1 := congrArg Subtype.val hx
      let y : cocycles D n := ⟨f.map n x, by
        change D.d n (f.map n x) = 0
        rw [← f.comm n x, hdx]
        exact z.1.2⟩
      refine ⟨Submodule.Quotient.mk y, ?_⟩
      rw [connectingHom_mk f hf n y x rfl]
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      exact hdx
    · rintro ⟨p, hp⟩
      rw [← hp]
      rcases Submodule.Quotient.mk_surjective _ p with ⟨y, rfl⟩
      rcases hf n y.1 with ⟨x, hx⟩
      rw [LinearMap.mem_ker, connectingHom_mk f hf n y x hx, cohomMap_mk, mk_eq_zero_iff]
      refine ⟨x, ?_⟩
      apply Subtype.ext
      rfl

private lemma fiber_qiso {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) (hf : ∀ n : ℕ, Function.Surjective (f.map n)) (n : ℕ) :
    Function.Bijective (cohomMap (fiberIncl f) n) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨z, rfl⟩
    rw [LinearMap.mem_ker, cohomMap_mk, mk_eq_zero_iff] at hq
    cases n with
    | zero =>
      change cocyclesMap (fiberIncl f) 0 z = 0 at hq
      have hz : z = 0 := by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun t : cocycles (mappingFiber f) 0 => t.1) hq
      rw [hz]
      rfl
    | succ m =>
      cases m with
      | zero =>
        rcases hq with ⟨a, ha⟩
        have ha1 : C.d 0 a = z.1.1 := congrArg (fun t => t.1.1) ha
        have ha2 : f.map 0 a = 0 := congrArg (fun t => t.1.2) ha
        rw [mk_eq_zero_iff]
        refine ⟨⟨a, ha2⟩, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        exact ha1
      | succ r =>
        rcases hq with ⟨⟨a, b⟩, hab⟩
        have hab1 : C.d (r + 1) a = z.1.1 := congrArg (fun t => t.1.1) hab
        have hab2 : f.map (r + 1) a - D.d r b = 0 := congrArg (fun t => t.1.2) hab
        rcases hf r b with ⟨c, hc⟩
        let a' : (C.obj (r + 1)).carrier := a - C.d r c
        have hfa' : f.map (r + 1) a' = 0 := by
          change f.map (r + 1) (a - C.d r c) = 0
          rw [map_sub, f.comm r c, hc]
          exact hab2
        have hda' : C.d (r + 1) a' = z.1.1 := by
          change C.d (r + 1) (a - C.d r c) = z.1.1
          rw [map_sub, hab1, C.d_comp_d r c, sub_zero]
        rw [mk_eq_zero_iff]
        refine ⟨⟨a', hfa'⟩, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        exact hda'
  · intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨z, rfl⟩
    cases n with
    | zero =>
      have hz1 : C.d 0 z.1 = 0 := congrArg Prod.fst z.2
      have hz2 : f.map 0 z.1 = 0 := congrArg Prod.snd z.2
      let z' : cocycles (relComplex f) 0 := ⟨⟨z.1, hz2⟩, by
        apply Subtype.ext
        exact hz1⟩
      refine ⟨Submodule.Quotient.mk z', ?_⟩
      rw [cohomMap_mk]
      congr 1
    | succ m =>
      have hz1 : C.d (m + 1) z.1.1 = 0 := congrArg Prod.fst z.2
      have hz2 : f.map (m + 1) z.1.1 - D.d m z.1.2 = 0 := congrArg Prod.snd z.2
      rcases hf m z.1.2 with ⟨w, hw⟩
      let x' : (C.obj (m + 1)).carrier := z.1.1 - C.d m w
      have hfx' : f.map (m + 1) x' = 0 := by
        change f.map (m + 1) (z.1.1 - C.d m w) = 0
        rw [map_sub, f.comm m w, hw]
        exact hz2
      have hdx' : C.d (m + 1) x' = 0 := by
        change C.d (m + 1) (z.1.1 - C.d m w) = 0
        rw [map_sub, hz1, C.d_comp_d m w, sub_self]
      let z' : cocycles (relComplex f) (m + 1) := ⟨⟨x', hfx'⟩, by
        apply Subtype.ext
        exact hdx'⟩
      refine ⟨Submodule.Quotient.mk z', ?_⟩
      rw [cohomMap_mk, mk_eq_mk_iff]
      cases m with
      | zero =>
        refine ⟨-w, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · change C.d 0 (-w) = (z.1.1 - C.d 0 w) - z.1.1
          rw [map_neg, sub_sub_cancel_left]
        · change f.map 0 (-w) = 0 - z.1.2
          rw [map_neg, hw, zero_sub]
      | succ r =>
        refine ⟨(-w, 0), ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · change C.d (r + 1) (-w) = (z.1.1 - C.d (r + 1) w) - z.1.1
          rw [map_neg, sub_sub_cancel_left]
        · change f.map (r + 1) (-w) - D.d r 0 = 0 - z.1.2
          rw [map_neg, hw, map_zero, sub_zero, zero_sub]

private lemma part1 :
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
      (I : Ideal A) (ΩA : AlgebraicDeRham k A) (ΩQ : AlgebraicDeRham k (A ⧸ I))
      (q : DeRhamQuotientMap I ΩA ΩQ),
      (∀ n : ℕ,
        Function.Injective ((relIncl q.toCochainMap).map n) ∧
        Function.Surjective (q.toCochainMap.map n) ∧
        LinearMap.range ((relIncl q.toCochainMap).map n) =
          LinearMap.ker (q.toCochainMap.map n)) ∧
      (∀ a : A, a ∈ LinearMap.ker (q.toCochainMap.map 0) ↔ a ∈ I) ∧
      (ΩA.d0 1 = 0 ∧
        ∀ a b : A, a ∈ I → ΩA.d0 a = 0 → ΩA.d0 b = 0 →
          a * b ∈ I ∧ ΩA.d0 (a * b) = 0) := by
  intro k A _ _ _ I ΩA ΩQ q
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨Subtype.val_injective, q.surj n, Submodule.range_subtype _⟩
  · intro a
    change (q.toCochainMap.map 0 a : A ⧸ I) = 0 ↔ a ∈ I
    rw [q.deg0_mk a]
    exact Ideal.Quotient.eq_zero_iff_mem
  · have h := ΩA.leibniz 1 1
    rw [mul_one, one_smul] at h
    exact add_left_cancel (a := ΩA.d0 1) (by rw [add_zero]; exact h.symm)
  · intro a b ha hda hdb
    refine ⟨I.mul_mem_right b ha, ?_⟩
    rw [ΩA.leibniz a b, hda, hdb, smul_zero, smul_zero, add_zero]

private lemma part2 :
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
      (I : Ideal A) (ΩA : AlgebraicDeRham k A) (ΩQ : AlgebraicDeRham k (A ⧸ I))
      (q : DeRhamQuotientMap I ΩA ΩQ),
      ∃ δ : ∀ n : ℕ, Cohom ΩQ.toComplex n →ₗ[k] Cohom (relComplex q.toCochainMap) (n + 1),
        Function.Injective (cohomMap (relIncl q.toCochainMap) 0) ∧
        ∀ n : ℕ,
          LinearMap.ker (cohomMap q.toCochainMap n) =
            LinearMap.range (cohomMap (relIncl q.toCochainMap) n) ∧
          LinearMap.ker (δ n) =
            LinearMap.range (cohomMap q.toCochainMap n) ∧
          LinearMap.ker (cohomMap (relIncl q.toCochainMap) (n + 1)) =
            LinearMap.range (δ n) := by
  intro k A _ _ _ I ΩA ΩQ q
  exact ⟨connectingHom q.toCochainMap q.surj, les_exact q.toCochainMap q.surj⟩

private lemma part3 :
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
      (I : Ideal A) (ΩA : AlgebraicDeRham k A) (ΩQ : AlgebraicDeRham k (A ⧸ I))
      (q : DeRhamQuotientMap I ΩA ΩQ) (n : ℕ),
      Function.Bijective (cohomMap (fiberIncl q.toCochainMap) n) := by
  intro k A _ _ _ I ΩA ΩQ q n
  exact fiber_qiso q.toCochainMap q.surj n

private lemma subsingleton_cohom_of_obj {k : Type} [CommRing k] {C : CochainComplex k} {n : ℕ}
    (h : Subsingleton (C.obj n).carrier) : Subsingleton (Cohom C n) := by
  refine ⟨fun a b => ?_⟩
  rcases Submodule.Quotient.mk_surjective _ a with ⟨z₁, rfl⟩
  rcases Submodule.Quotient.mk_surjective _ b with ⟨z₂, rfl⟩
  congr 1
  apply Subtype.ext
  exact h.elim z₁.1 z₂.1

private lemma part4 :
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
      (I : Ideal A) (ΩA : AlgebraicDeRham k A) (ΩQ : AlgebraicDeRham k (A ⧸ I))
      (q : DeRhamQuotientMap I ΩA ΩQ),
      ((∀ n : ℕ, Subsingleton (ΩQ.toComplex.obj n).carrier) →
        ∀ n : ℕ, Function.Bijective (cohomMap (relIncl q.toCochainMap) n)) ∧
      ((∀ n : ℕ, Function.Injective (q.toCochainMap.map n)) →
        ∀ n : ℕ,
          Subsingleton (Cohom (relComplex q.toCochainMap) n) ∧
          Function.Bijective (cohomMap q.toCochainMap n)) := by
  intro k A _ _ _ I ΩA ΩQ q
  have hles := les_exact q.toCochainMap q.surj
  constructor
  · intro hsub n
    have hsubQ : ∀ m : ℕ, Subsingleton (Cohom ΩQ.toComplex m) :=
      fun m => subsingleton_cohom_of_obj (hsub m)
    constructor
    · cases n with
      | zero => exact hles.1
      | succ m =>
        rw [← LinearMap.ker_eq_bot, (hles.2 m).2.2, Submodule.eq_bot_iff]
        rintro x ⟨y, rfl⟩
        have hy : y = 0 := (hsubQ m).elim y 0
        rw [hy, map_zero]
    · intro x
      have hx : x ∈ LinearMap.ker (cohomMap q.toCochainMap n) := by
        rw [LinearMap.mem_ker]
        exact (hsubQ n).elim _ 0
      rw [(hles.2 n).1] at hx
      exact hx
  · intro hinj n
    have hsubRel : ∀ m : ℕ, Subsingleton (Cohom (relComplex q.toCochainMap) m) := by
      intro m
      apply subsingleton_cohom_of_obj
      refine ⟨fun x y => ?_⟩
      apply Subtype.ext
      exact hinj m (x.2.trans y.2.symm)
    refine ⟨hsubRel n, ?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, (hles.2 n).1, Submodule.eq_bot_iff]
      rintro x ⟨y, rfl⟩
      have hy : y = 0 := (hsubRel n).elim y 0
      rw [hy, map_zero]
    · intro y
      have hy : y ∈ LinearMap.ker (connectingHom q.toCochainMap q.surj n) := by
        rw [LinearMap.mem_ker]
        exact (hsubRel (n + 1)).elim _ 0
      rw [(hles.2 n).2.1] at hy
      exact hy

end OMA.S_mo_354378

theorem OMA.solution : type_of% @OMA.S_mo_354378.main := by
  exact ⟨OMA.S_mo_354378.part1, OMA.S_mo_354378.part2,
    OMA.S_mo_354378.part3, OMA.S_mo_354378.part4⟩
