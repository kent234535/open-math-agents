import OMAStatements.S_mo_511026

-- Problem: A question on relative Hochschild homology of proper categories (MO-511026)
-- Statement: statements/mo-511026.lean (OMA.S_mo_511026.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_511026

namespace OMA.P_mo_511026

/-! ### Section 1: Koszul Sign, Degree Transport, and Basic Extensionality Helpers -/

private lemma koszulSign_succ (n : ℤ) : koszulSign (n + 1) = -koszulSign n := by
  unfold koszulSign
  split_ifs with h1 h2 h2 <;> omega

private lemma koszulSign_neg (n : ℤ) : koszulSign (-n) = koszulSign n := by
  unfold koszulSign
  split_ifs with h1 h2 h2 <;> omega

private lemma koszulSign_mul_self (n : ℤ) : koszulSign n * koszulSign n = 1 := by
  unfold koszulSign
  split_ifs <;> decide

private lemma koszulSign_smul_smul {M : Type} [AddCommGroup M] (n : ℤ) (x : M) :
    koszulSign n • koszulSign n • x = x := by
  rw [← mul_zsmul, koszulSign_mul_self, one_zsmul]

private lemma neg_koszulSign_smul_smul {M : Type} [AddCommGroup M] (n : ℤ) (x : M) :
    (-koszulSign n) • (-koszulSign n) • x = x := by
  rw [← mul_zsmul, neg_mul_neg, koszulSign_mul_self, one_zsmul]

private lemma koszulSign_shift_dual (m i : ℤ) :
    koszulSign (m * (i + 1)) * (-koszulSign i * koszulSign m) =
    koszulSign (m * i) * (-koszulSign i) := by
  unfold koszulSign
  have hparity : (m * (i + 1)) % 2 = (m * i + m) % 2 := by
    rw [mul_add, mul_one]
  rw [hparity]
  split_ifs <;> omega

private lemma castObj_rfl {R : Type} [Ring R] (X : CochainComplex R) {i : ℤ} (x : X.obj i) :
    castObj X rfl x = x :=
  rfl

private lemma castObj_trans {R : Type} [Ring R] (X : CochainComplex R) {i j l : ℤ}
    (hij : i = j) (hjl : j = l) (x : X.obj i) :
    castObj X hjl (castObj X hij x) = castObj X (hij.trans hjl) x := by
  subst hij
  subst hjl
  rfl

private lemma castObj_d {R : Type} [Ring R] (X : CochainComplex R)
    {i₁ i₂ j₁ j₂ : ℤ} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (h1 : i₁ + 1 = j₁) (h2 : i₂ + 1 = j₂) (x : X.obj i₁) :
    X.d i₂ j₂ h2 (castObj X hi x) = castObj X hj (X.d i₁ j₁ h1 x) := by
  subst hi
  subst hj
  rfl

private lemma castObj_chainMap {R : Type} [Ring R] {X Y : CochainComplex R}
    (f : ChainMap X Y) {i j : ℤ} (h : i = j) (x : X.obj i) :
    f.f j (castObj X h x) = castObj Y h (f.f i x) := by
  subst h
  rfl

private lemma chainMap_ext {R : Type} [Ring R] {X Y : CochainComplex R}
    {f g : ChainMap X Y} (h : ∀ i x, f.f i x = g.f i x) : f = g := by
  cases f
  cases g
  congr
  funext i
  apply LinearMap.ext
  intro x
  exact h i x

private lemma chainHomotopy_ext {R : Type} [Ring R] {X Y : CochainComplex R}
    {f g : ChainMap X Y} {H₁ H₂ : ChainHomotopy f g}
    (hh : ∀ i j hij x, H₁.h i j hij x = H₂.h i j hij x) : H₁ = H₂ := by
  cases H₁
  cases H₂
  congr
  funext i j hij
  apply LinearMap.ext
  intro x
  exact hh i j hij x

private def chainIsoSymm {R : Type} [Ring R] {X Y : CochainComplex R}
    (e : ChainIso X Y) : ChainIso Y X where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

private def chainMapEquivOfIsoLeft {R : Type} [Ring R] {X₁ X₂ Y : CochainComplex R}
    (e : ChainIso X₁ X₂) : ChainMap X₁ Y ≃ ChainMap X₂ Y where
  toFun g := compChainMap g e.invFun
  invFun g := compChainMap g e.toFun
  left_inv g := by
    apply chainMap_ext
    intro i x
    change g.f i (e.invFun.f i (e.toFun.f i x)) = g.f i x
    rw [e.left_inv]
  right_inv g := by
    apply chainMap_ext
    intro i y
    change g.f i (e.toFun.f i (e.invFun.f i y)) = g.f i y
    rw [e.right_inv]

private def chainMapEquivOfIsoRight {R : Type} [Ring R] {X Y₁ Y₂ : CochainComplex R}
    (e : ChainIso Y₁ Y₂) : ChainMap X Y₁ ≃ ChainMap X Y₂ where
  toFun g := compChainMap e.toFun g
  invFun g := compChainMap e.invFun g
  left_inv g := by
    apply chainMap_ext
    intro i x
    change e.invFun.f i (e.toFun.f i (g.f i x)) = g.f i x
    rw [e.left_inv]
  right_inv g := by
    apply chainMap_ext
    intro i x
    change e.toFun.f i (e.invFun.f i (g.f i x)) = g.f i x
    rw [e.right_inv]

/-! ### Section 2: Strict Isomorphisms (Cofiber–Fiber Duality and Shifts) -/

private lemma cofib_d_eq {R : Type} [Ring R] {A B : CochainComplex R} (f : ChainMap A B)
    {r s : ℤ} (hrs : r + 1 = s) (q : B.obj r × A.obj (r + 1)) :
    (cofib f).d r s hrs q =
      (B.d r s hrs q.1 + castObj B hrs (f.f (r + 1) q.2),
        -castObj A (by omega : r + 1 + 1 = s + 1) (A.d (r + 1) (r + 1 + 1) rfl q.2)) := by
  subst hrs
  rfl

private def cofibDualIsoFibDual {k : Type} [CommRing k] {A B : CochainComplex k}
    (f : ChainMap A B) : ChainIso (dualComplex (cofib f)) (fib (dualMap f)) where
  toFun :=
    { f := fun i =>
        { toFun := fun φ =>
            let φ' : B.obj (-i) × A.obj (-i + 1) →ₗ[k] k := φ
            ((-koszulSign i) •
                φ'.comp ((LinearMap.inr k (B.obj (-i)) (A.obj (-i + 1))).comp
                  (castObj A (by omega : -(i - 1) = -i + 1))),
             φ'.comp (LinearMap.inl k (B.obj (-i)) (A.obj (-i + 1))))
          map_add' := fun φ ψ => by
            let φ' : B.obj (-i) × A.obj (-i + 1) →ₗ[k] k := φ
            let ψ' : B.obj (-i) × A.obj (-i + 1) →ₗ[k] k := ψ
            apply Prod.ext <;> apply LinearMap.ext <;> intro x
            · change (-koszulSign i) • (φ' (0, castObj A (by omega) x) + ψ' (0, castObj A (by omega) x)) =
                (-koszulSign i) • φ' (0, castObj A (by omega) x) +
                  (-koszulSign i) • ψ' (0, castObj A (by omega) x)
              rw [smul_add]
            · rfl
          map_smul' := fun c φ => by
            let φ' : B.obj (-i) × A.obj (-i + 1) →ₗ[k] k := φ
            apply Prod.ext <;> apply LinearMap.ext <;> intro x
            · change (-koszulSign i) • (c • φ' (0, castObj A (by omega) x)) =
                c • ((-koszulSign i) • φ' (0, castObj A (by omega) x))
              exact smul_comm (-koszulSign i) c _
            · rfl }
      comm := fun i j hij φ => by
        let φ' : B.obj (-i) × A.obj (-i + 1) →ₗ[k] k := φ
        apply Prod.ext
        · apply LinearMap.ext
          intro a
          let β₀ : (dualComplex B).obj i :=
            φ'.comp (LinearMap.inl k (B.obj (-i)) (A.obj (-i + 1)))
          let γ₀ : A.obj (-(j - 1)) →ₗ[k] k :=
            castObj (dualComplex A) (by omega : i = j - 1) ((dualMap f).f i β₀)
          change -((-koszulSign (i - 1)) •
              ((-koszulSign i) • φ' (0, castObj A (by omega : -(i - 1) = -i + 1)
                (A.d (-(j - 1)) (-(i - 1)) (by omega) a)))) -
              γ₀ a =
            (-koszulSign j) • ((-koszulSign i) •
              φ' ((cofib f).d (-j) (-i) (by omega) (0, castObj A (by omega : -(j - 1) = -j + 1) a)))
          have hsign1 : koszulSign (i - 1) = -koszulSign i := by
            have := koszulSign_succ (i - 1)
            rw [sub_add_cancel] at this
            omega
          have hsign2 : koszulSign j = -koszulSign i := by
            rw [← hij, koszulSign_succ]
          have hcastDual : ∀ (r : ℤ) (hr : i = r) (a' : A.obj (-r)),
              (let g : A.obj (-r) →ₗ[k] k := castObj (dualComplex A) hr ((dualMap f).f i β₀); g a') =
              φ' (f.f (-i) (castObj A (by omega : -r = -i) a'), 0) := by
            intro r hr
            subst hr
            intro a'
            rfl
          have hcd : γ₀ a = φ' (f.f (-i) (castObj A (by omega : -(j - 1) = -i) a), 0) :=
            hcastDual (j - 1) (by omega) a
          have hstep := cofib_d_eq f (by omega : -j + 1 = -i)
            (0, castObj A (by omega : -(j - 1) = -j + 1) a)
          have hAd : castObj A (by omega : -j + 1 + 1 = -i + 1)
              (A.d (-j + 1) (-j + 1 + 1) rfl (castObj A (by omega : -(j - 1) = -j + 1) a)) =
              castObj A (by omega : -(i - 1) = -i + 1) (A.d (-(j - 1)) (-(i - 1)) (by omega) a) := by
            rw [castObj_d A (by omega : -(j - 1) = -j + 1) (by omega : -(i - 1) = -j + 1 + 1)
              (by omega) rfl, castObj_trans]
          have hf0 : castObj B (by omega : -j + 1 = -i)
              (f.f (-j + 1) (castObj A (by omega : -(j - 1) = -j + 1) a)) =
              f.f (-i) (castObj A (by omega : -(j - 1) = -i) a) := by
            rw [castObj_chainMap f (by omega : -(j - 1) = -j + 1), castObj_trans,
              ← castObj_chainMap f (by omega : -(j - 1) = -i)]
          rw [hcd, hstep, map_zero, zero_add, hf0, hAd]
          have hsplit : φ' (f.f (-i) (castObj A (by omega : -(j - 1) = -i) a),
              -castObj A (by omega : -(i - 1) = -i + 1) (A.d (-(j - 1)) (-(i - 1)) (by omega) a)) =
              φ' (f.f (-i) (castObj A (by omega : -(j - 1) = -i) a), 0) -
              φ' (0, castObj A (by omega : -(i - 1) = -i + 1) (A.d (-(j - 1)) (-(i - 1)) (by omega) a)) := by
            rw [← map_sub]
            congr 1
            apply Prod.ext <;> simp
          rw [hsplit, hsign1, hsign2, neg_neg]
          rw [← mul_zsmul, ← mul_zsmul, mul_neg, koszulSign_mul_self, neg_one_zsmul,
            neg_neg, neg_one_zsmul]
          exact (neg_sub _ _).symm
        · apply LinearMap.ext
          intro b
          change (-koszulSign i) • φ' (B.d (-j) (-i) (by omega) b, 0) =
            (-koszulSign i) • φ' ((cofib f).d (-j) (-i) (by omega) (b, 0))
          rw [cofib_d_eq f (by omega : -j + 1 = -i) (b, 0)]
          simp }
  invFun :=
    { f := fun i =>
        { toFun := fun p =>
            let α : A.obj (-(i - 1)) →ₗ[k] k := p.1
            let β : B.obj (-i) →ₗ[k] k := p.2
            β.comp (LinearMap.fst k (B.obj (-i)) (A.obj (-i + 1))) +
              (-koszulSign i) •
                α.comp ((castObj A (by omega : -i + 1 = -(i - 1))).comp
                  (LinearMap.snd k (B.obj (-i)) (A.obj (-i + 1))))
          map_add' := fun p₁ p₂ => by
            let α₁ : A.obj (-(i - 1)) →ₗ[k] k := p₁.1
            let β₁ : B.obj (-i) →ₗ[k] k := p₁.2
            let α₂ : A.obj (-(i - 1)) →ₗ[k] k := p₂.1
            let β₂ : B.obj (-i) →ₗ[k] k := p₂.2
            apply LinearMap.ext
            intro q
            change (β₁ q.1 + β₂ q.1) +
                (-koszulSign i) • (α₁ (castObj A (by omega) q.2) + α₂ (castObj A (by omega) q.2)) =
              (β₁ q.1 + (-koszulSign i) • α₁ (castObj A (by omega) q.2)) +
                (β₂ q.1 + (-koszulSign i) • α₂ (castObj A (by omega) q.2))
            rw [smul_add, add_add_add_comm]
          map_smul' := fun c p => by
            let α : A.obj (-(i - 1)) →ₗ[k] k := p.1
            let β : B.obj (-i) →ₗ[k] k := p.2
            apply LinearMap.ext
            intro q
            change (c • β q.1) + (-koszulSign i) • (c • α (castObj A (by omega) q.2)) =
              c • (β q.1 + (-koszulSign i) • α (castObj A (by omega) q.2))
            rw [smul_add, smul_comm (-koszulSign i) c] }
      comm := fun i j hij p => by
        let α : A.obj (-(i - 1)) →ₗ[k] k := p.1
        let β : B.obj (-i) →ₗ[k] k := p.2
        let γ : A.obj (-(j - 1)) →ₗ[k] k :=
          castObj (dualComplex A) (by omega : i = j - 1) ((dualMap f).f i β)
        apply LinearMap.ext
        intro q
        let q' : B.obj (-j) × A.obj (-j + 1) := q
        change (-koszulSign i) •
            (β ((cofib f).d (-j) (-i) (by omega) q').1 +
              (-koszulSign i) • α (castObj A (by omega : -i + 1 = -(i - 1))
                ((cofib f).d (-j) (-i) (by omega) q').2)) =
          (-koszulSign i) • β (B.d (-j) (-i) (by omega) q'.1) +
            (-koszulSign j) •
              (-((-koszulSign (i - 1)) • α (A.d (-(j - 1)) (-(i - 1)) (by omega)
                  (castObj A (by omega : -j + 1 = -(j - 1)) q'.2))) -
                γ (castObj A (by omega : -j + 1 = -(j - 1)) q'.2))
        have hstep := cofib_d_eq f (by omega : -j + 1 = -i) q'
        have hAd : castObj A (by omega : -i + 1 = -(i - 1))
            (castObj A (by omega : -j + 1 + 1 = -i + 1) (A.d (-j + 1) (-j + 1 + 1) rfl q'.2)) =
            A.d (-(j - 1)) (-(i - 1)) (by omega) (castObj A (by omega : -j + 1 = -(j - 1)) q'.2) := by
          rw [castObj_trans,
            castObj_d A (by omega : -j + 1 = -(j - 1)) (by omega : -j + 1 + 1 = -(i - 1))
              rfl (by omega)]
        have hcastDual : ∀ (r : ℤ) (hr : i = r) (a' : A.obj (-r)),
            (let g : A.obj (-r) →ₗ[k] k := castObj (dualComplex A) hr ((dualMap f).f i β); g a') =
            β (f.f (-i) (castObj A (by omega : -r = -i) a')) := by
          intro r hr
          subst hr
          intro a'
          rfl
        have hcd : γ (castObj A (by omega : -j + 1 = -(j - 1)) q'.2) =
            β (f.f (-i) (castObj A (by omega : -j + 1 = -i) q'.2)) := by
          rw [hcastDual (j - 1) (by omega), castObj_trans]
        have hf0 : castObj B (by omega : -j + 1 = -i) (f.f (-j + 1) q'.2) =
            f.f (-i) (castObj A (by omega : -j + 1 = -i) q'.2) :=
          (castObj_chainMap f (by omega : -j + 1 = -i) q'.2).symm
        have hsign1 : koszulSign (i - 1) = -koszulSign i := by
          have := koszulSign_succ (i - 1)
          rw [sub_add_cancel] at this
          omega
        have hsign2 : koszulSign j = -koszulSign i := by
          rw [← hij, koszulSign_succ]
        rw [hstep]
        change (-koszulSign i) •
            (β (B.d (-j) (-i) (by omega) q'.1 + castObj B (by omega : -j + 1 = -i) (f.f (-j + 1) q'.2)) +
              (-koszulSign i) • α (castObj A (by omega : -i + 1 = -(i - 1))
                (-castObj A (by omega : -j + 1 + 1 = -i + 1) (A.d (-j + 1) (-j + 1 + 1) rfl q'.2)))) = _
        rw [hf0, map_add, map_neg, map_neg, hAd, hcd, hsign1, hsign2, neg_neg]
        rw [smul_add, smul_add, smul_neg, smul_neg, neg_koszulSign_smul_smul]
        rw [smul_sub, smul_neg, koszulSign_smul_smul, add_assoc]
        congr 1
        rw [neg_zsmul, add_comm]
        exact (sub_eq_add_neg _ _).symm }
  left_inv := fun i φ => by
    let φ' : B.obj (-i) × A.obj (-i + 1) →ₗ[k] k := φ
    apply LinearMap.ext
    intro q
    let q' : B.obj (-i) × A.obj (-i + 1) := q
    change φ' (q'.1, 0) +
        (-koszulSign i) • ((-koszulSign i) •
          φ' (0, castObj A (by omega : -(i - 1) = -i + 1)
            (castObj A (by omega : -i + 1 = -(i - 1)) q'.2))) =
      φ' q'
    rw [neg_koszulSign_smul_smul, castObj_trans, castObj_rfl, ← map_add]
    congr 1
    apply Prod.ext <;> simp
  right_inv := fun i p => by
    let α : A.obj (-(i - 1)) →ₗ[k] k := p.1
    let β : B.obj (-i) →ₗ[k] k := p.2
    apply Prod.ext
    · apply LinearMap.ext
      intro a
      change (-koszulSign i) •
          (β 0 + (-koszulSign i) • α (castObj A (by omega : -i + 1 = -(i - 1))
            (castObj A (by omega : -(i - 1) = -i + 1) a))) =
        α a
      rw [map_zero, zero_add, neg_koszulSign_smul_smul, castObj_trans, castObj_rfl]
    · apply LinearMap.ext
      intro b
      change β b + (-koszulSign i) • α (castObj A (by omega) 0) = β b
      simp

private def fibIsoShiftCofib {R : Type} [Ring R] {A B : CochainComplex R}
    (f : ChainMap A B) : ChainIso (fib f) (shiftComplex (cofib f) (-1)) where
  toFun :=
    { f := fun i =>
        { toFun := fun p => (castObj B (by omega) p.1, castObj A (by omega) p.2)
          map_add' := fun p q => by
            apply Prod.ext
            · exact map_add (castObj B _) p.1 q.1
            · exact map_add (castObj A _) p.2 q.2
          map_smul' := fun c p => by
            apply Prod.ext
            · exact map_smul (castObj B _) c p.1
            · exact map_smul (castObj A _) c p.2 }
      comm := fun i j hij p => by
        let p' : B.obj (i - 1) × A.obj i := p
        have hsign : koszulSign (-1) = -1 := by decide
        have hd := cofib_d_eq f (by omega : i + -1 + 1 = j + -1)
          (castObj B (by omega) p'.1, castObj A (by omega) p'.2)
        apply Prod.ext
        · change (koszulSign (-1) •
              ((cofib f).d (i + -1) (j + -1) (by omega)
                (castObj B (by omega) p'.1, castObj A (by omega) p'.2) :
                B.obj (j + -1) × A.obj (j + -1 + 1))).1 =
            castObj B (by omega)
              (-B.d (i - 1) (j - 1) (by omega) p'.1 - castObj B (by omega) (f.f i p'.2))
          rw [hsign, neg_one_zsmul, hd]
          change -(B.d (i + -1) (j + -1) (by omega) (castObj B (by omega) p'.1) +
              castObj B (by omega) (f.f (i + -1 + 1) (castObj A (by omega) p'.2))) =
            castObj B (by omega)
              (-B.d (i - 1) (j - 1) (by omega) p'.1 - castObj B (by omega) (f.f i p'.2))
          rw [castObj_d B (by omega : i - 1 = i + -1) (by omega : j - 1 = j + -1)
              (by omega) (by omega),
            castObj_chainMap f (by omega : i = i + -1 + 1), castObj_trans, map_sub, map_neg,
            castObj_trans, neg_add]
          exact (sub_eq_add_neg _ _).symm
        · change (koszulSign (-1) •
              ((cofib f).d (i + -1) (j + -1) (by omega)
                (castObj B (by omega) p'.1, castObj A (by omega) p'.2) :
                B.obj (j + -1) × A.obj (j + -1 + 1))).2 =
            castObj A (by omega) (A.d i j hij p'.2)
          rw [hsign, neg_one_zsmul, hd]
          change -(-castObj A (by omega) (A.d (i + -1 + 1) (i + -1 + 1 + 1) rfl
              (castObj A (by omega) p'.2))) =
            castObj A (by omega) (A.d i j hij p'.2)
          rw [neg_neg, castObj_d A (by omega) (by omega) hij rfl, castObj_trans] }
  invFun :=
    { f := fun i =>
        { toFun := fun p => (castObj B (by omega) p.1, castObj A (by omega) p.2)
          map_add' := fun p q => by
            apply Prod.ext
            · exact map_add (castObj B _) p.1 q.1
            · exact map_add (castObj A _) p.2 q.2
          map_smul' := fun c p => by
            apply Prod.ext
            · exact map_smul (castObj B _) c p.1
            · exact map_smul (castObj A _) c p.2 }
      comm := fun i j hij p => by
        let p' : B.obj (i + -1) × A.obj (i + -1 + 1) := p
        have hsign : koszulSign (-1) = -1 := by decide
        have hd := cofib_d_eq f (by omega : i + -1 + 1 = j + -1) p'
        apply Prod.ext
        · change -B.d (i - 1) (j - 1) (by omega) (castObj B (by omega) p'.1) -
              castObj B (by omega) (f.f i (castObj A (by omega) p'.2)) =
            castObj B (by omega)
              (koszulSign (-1) • ((cofib f).d (i + -1) (j + -1) (by omega) p' :
                B.obj (j + -1) × A.obj (j + -1 + 1))).1
          rw [hsign, neg_one_zsmul, hd]
          change -B.d (i - 1) (j - 1) (by omega) (castObj B (by omega) p'.1) -
              castObj B (by omega) (f.f i (castObj A (by omega) p'.2)) =
            castObj B (by omega)
              (-(B.d (i + -1) (j + -1) (by omega) p'.1 + castObj B (by omega) (f.f (i + -1 + 1) p'.2)))
          rw [castObj_d B (by omega : i + -1 = i - 1) (by omega : j + -1 = j - 1)
              (by omega) (by omega),
            castObj_chainMap f (by omega : i + -1 + 1 = i), castObj_trans, map_neg, map_add,
            castObj_trans, neg_add]
          exact sub_eq_add_neg _ _
        · change A.d i j hij (castObj A (by omega) p'.2) =
            castObj A (by omega)
              (koszulSign (-1) • ((cofib f).d (i + -1) (j + -1) (by omega) p' :
                B.obj (j + -1) × A.obj (j + -1 + 1))).2
          rw [hsign, neg_one_zsmul, hd]
          change A.d i j hij (castObj A (by omega) p'.2) =
            castObj A (by omega)
              (-(-castObj A (by omega) (A.d (i + -1 + 1) (i + -1 + 1 + 1) rfl p'.2)))
          rw [neg_neg, castObj_d A (by omega) (by omega) rfl hij, castObj_trans] }
  left_inv := fun i p => by
    apply Prod.ext
    · exact (castObj_trans B _ _ p.1).trans (castObj_rfl B p.1)
    · exact (castObj_trans A _ _ p.2).trans (castObj_rfl A p.2)
  right_inv := fun i p => by
    apply Prod.ext
    · exact (castObj_trans B _ _ p.1).trans (castObj_rfl B p.1)
    · exact (castObj_trans A _ _ p.2).trans (castObj_rfl A p.2)

private def dualShiftIsoShiftDual {k : Type} [CommRing k] (A : CochainComplex k) (m : ℤ) :
    ChainIso (dualComplex (shiftComplex A m)) (shiftComplex (dualComplex A) (-m)) where
  toFun :=
    { f := fun i =>
        { toFun := fun φ =>
            let φ' : A.obj (-i + m) →ₗ[k] k := φ
            koszulSign (m * i) • φ'.comp (castObj A (by omega : -(i + -m) = -i + m))
          map_add' := fun φ ψ => by
            let φ' : A.obj (-i + m) →ₗ[k] k := φ
            let ψ' : A.obj (-i + m) →ₗ[k] k := ψ
            apply LinearMap.ext
            intro x
            change koszulSign (m * i) • (φ' (castObj A (by omega) x) + ψ' (castObj A (by omega) x)) =
              koszulSign (m * i) • φ' (castObj A (by omega) x) +
                koszulSign (m * i) • ψ' (castObj A (by omega) x)
            rw [smul_add]
          map_smul' := fun c φ => by
            let φ' : A.obj (-i + m) →ₗ[k] k := φ
            apply LinearMap.ext
            intro x
            change koszulSign (m * i) • (c • φ' (castObj A (by omega) x)) =
              c • (koszulSign (m * i) • φ' (castObj A (by omega) x))
            exact smul_comm (koszulSign (m * i)) c _ }
      comm := fun i j hij φ => by
        let φ' : A.obj (-i + m) →ₗ[k] k := φ
        apply LinearMap.ext
        intro x
        change koszulSign (-m) • ((-koszulSign (i + -m)) •
            (koszulSign (m * i) •
              φ' (castObj A (by omega) (A.d (-(j + -m)) (-(i + -m)) (by omega) x)))) =
          koszulSign (m * j) • ((-koszulSign i) •
            φ' (koszulSign m • A.d (-j + m) (-i + m) (by omega) (castObj A (by omega) x)))
        rw [map_zsmul,
          ← castObj_d A (by omega : -(j + -m) = -j + m) (by omega : -(i + -m) = -i + m)
            (by omega) (by omega)]
        rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
        have hsign : koszulSign (-m) * (-koszulSign (i + -m)) * koszulSign (m * i) =
            koszulSign (m * j) * -koszulSign i * koszulSign m := by
          have h1 : koszulSign (-m) * (-koszulSign (i + -m)) = -koszulSign i := by
            unfold koszulSign
            split_ifs <;> omega
          rw [h1, mul_comm (-koszulSign i), ← hij, mul_assoc, koszulSign_shift_dual]
        rw [hsign] }
  invFun :=
    { f := fun i =>
        { toFun := fun ψ =>
            let ψ' : A.obj (-(i + -m)) →ₗ[k] k := ψ
            koszulSign (m * i) • ψ'.comp (castObj A (by omega : -i + m = -(i + -m)))
          map_add' := fun ψ₁ ψ₂ => by
            let ψ₁' : A.obj (-(i + -m)) →ₗ[k] k := ψ₁
            let ψ₂' : A.obj (-(i + -m)) →ₗ[k] k := ψ₂
            apply LinearMap.ext
            intro x
            let x' : A.obj (-i + m) := x
            change koszulSign (m * i) • (ψ₁' (castObj A (by omega) x') + ψ₂' (castObj A (by omega) x')) =
              koszulSign (m * i) • ψ₁' (castObj A (by omega) x') +
                koszulSign (m * i) • ψ₂' (castObj A (by omega) x')
            rw [smul_add]
          map_smul' := fun c ψ => by
            let ψ' : A.obj (-(i + -m)) →ₗ[k] k := ψ
            apply LinearMap.ext
            intro x
            let x' : A.obj (-i + m) := x
            change koszulSign (m * i) • (c • ψ' (castObj A (by omega) x')) =
              c • (koszulSign (m * i) • ψ' (castObj A (by omega) x'))
            exact smul_comm (koszulSign (m * i)) c _ }
      comm := fun i j hij ψ => by
        let ψ' : A.obj (-(i + -m)) →ₗ[k] k := ψ
        apply LinearMap.ext
        intro x
        let x' : A.obj (-j + m) := x
        change (-koszulSign i) • (koszulSign (m * i) •
            ψ' (castObj A (by omega) (koszulSign m • A.d (-j + m) (-i + m) (by omega) x'))) =
          koszulSign (m * j) • (koszulSign (-m) • ((-koszulSign (i + -m)) •
            ψ' (A.d (-(j + -m)) (-(i + -m)) (by omega) (castObj A (by omega) x'))))
        rw [map_zsmul, map_zsmul,
          castObj_d A (by omega : -j + m = -(j + -m)) (by omega : -i + m = -(i + -m))
            (by omega) (by omega)]
        rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
        have hsign : -koszulSign i * koszulSign (m * i) * koszulSign m =
            koszulSign (m * j) * koszulSign (-m) * -koszulSign (i + -m) := by
          have h1 : koszulSign (-m) * -koszulSign (i + -m) = -koszulSign i := by
            unfold koszulSign
            split_ifs <;> omega
          rw [mul_assoc (koszulSign (m * j)), h1, ← hij]
          have h2 := koszulSign_shift_dual m i
          unfold koszulSign at *
          split_ifs at * <;> omega
        rw [hsign] }
  left_inv := fun i φ => by
    let φ' : A.obj (-i + m) →ₗ[k] k := φ
    apply LinearMap.ext
    intro x
    let x' : A.obj (-i + m) := x
    change koszulSign (m * i) • koszulSign (m * i) •
      φ' (castObj A (by omega) (castObj A (by omega) x')) = φ' x'
    rw [koszulSign_smul_smul, castObj_trans, castObj_rfl]
  right_inv := fun i ψ => by
    let ψ' : A.obj (-(i + -m)) →ₗ[k] k := ψ
    apply LinearMap.ext
    intro x
    change koszulSign (m * i) • koszulSign (m * i) •
      ψ' (castObj A (by omega) (castObj A (by omega) x)) = ψ' x
    rw [koszulSign_smul_smul, castObj_trans, castObj_rfl]

/-! ### Section 3: Universal Mapping Properties of `k[m]`, Duals, Fibers, and Cofibers -/

private def chainMapFromSphereEquiv {k : Type} [CommRing k] (X : CochainComplex k) (m : ℤ) :
    ChainMap (sphereComplex k m) X ≃ { x : X.obj (-m) // X.d (-m) (-m + 1) rfl x = 0 } where
  toFun φ := ⟨φ.f (-m) (fun _ => 1), by
    let e : (sphereComplex k m).obj (-m) := fun _ => 1
    change X.d (-m) (-m + 1) rfl (φ.f (-m) e) = 0
    rw [φ.comm (-m) (-m + 1) rfl e]
    change φ.f (-m + 1) 0 = 0
    exact map_zero _⟩
  invFun p :=
    { f := fun i =>
        if h : i + m = 0 then
          { toFun := fun g => g ⟨h⟩ • castObj X (by omega) p.1
            map_add' := fun g₁ g₂ => by
              change (g₁ ⟨h⟩ + g₂ ⟨h⟩) • castObj X (by omega) p.1 = _
              rw [add_smul]
            map_smul' := fun c g => by
              change (c * g ⟨h⟩) • castObj X (by omega) p.1 = _
              rw [mul_smul]
              rfl }
        else 0
      comm := fun i j hij g => by
        split_ifs with h1 h2 h2
        · omega
        · simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.zero_apply]
          rw [castObj_d X (by omega) (by omega) rfl hij, p.2, map_zero, smul_zero]
        · simp only [LinearMap.zero_apply, map_zero]
          change (0 : X.obj j) = (0 : k) • _
          rw [zero_smul]
        · simp }
  left_inv φ := by
    apply chainMap_ext
    intro i g
    by_cases h : i + m = 0
    · simp only [h, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
      have hi : -m = i := by omega
      subst hi
      rw [castObj_rfl]
      have hg : g = g ⟨h⟩ • (fun _ => (1 : k)) := by
        funext u
        change g u = g ⟨h⟩ * 1
        rw [mul_one]
      conv_rhs => rw [hg]
      exact (map_smul (φ.f (-m)) (g ⟨h⟩) (fun _ => (1 : k))).symm
    · simp only [h, ↓reduceDIte, LinearMap.zero_apply]
      have hg : g = 0 := by
        funext u
        exact False.elim (h u.down)
      rw [hg, map_zero]
  right_inv p := by
    apply Subtype.ext
    have h : -m + m = 0 := by omega
    simp [h, castObj_rfl]

private def toSphereAt {k : Type} [CommRing k] (X : CochainComplex k) (n : ℤ)
    (φ : X.obj n →ₗ[k] k) (i : ℤ) (h : i + -n = 0) :
    X.obj i →ₗ[k] (sphereComplex k (-n)).obj i where
  toFun x _ := φ (castObj X (by omega) x)
  map_add' x y := by
    funext _
    change φ (castObj X (by omega) (x + y)) =
      φ (castObj X (by omega) x) + φ (castObj X (by omega) y)
    rw [map_add, map_add]
  map_smul' c x := by
    funext _
    change φ (castObj X (by omega) (c • x)) = c • φ (castObj X (by omega) x)
    rw [map_smul, map_smul]

private def chainMapToSphereEquiv {k : Type} [CommRing k] (X : CochainComplex k) (n : ℤ) :
    ChainMap X (sphereComplex k (-n)) ≃
      { φ : X.obj n →ₗ[k] k // ∀ x : X.obj (n - 1), φ (X.d (n - 1) n (by omega) x) = 0 } where
  toFun ψ :=
    ⟨{ toFun := fun x => ψ.f n x ⟨by omega⟩
       map_add' := fun x y => by simp only [map_add]; rfl
       map_smul' := fun c x => by simp only [map_smul, RingHom.id_apply]; rfl },
     fun x => by
       have hcomm := ψ.comm (n - 1) n (by omega) x
       have hzero : (sphereComplex k (-n)).d (n - 1) n (by omega) (ψ.f (n - 1) x) = 0 := rfl
       rw [hzero] at hcomm
       exact congrFun hcomm.symm ⟨by omega⟩⟩
  invFun p :=
    { f := fun i => if h : i + -n = 0 then toSphereAt X n p.1 i h else 0
      comm := fun i j hij x => by
        change (0 : (sphereComplex k (-n)).obj j) = _
        split_ifs with h2
        · funext _
          change 0 = p.1 (castObj X (by omega : j = n) (X.d i j hij x))
          rw [← castObj_d X (by omega : i = n - 1) (by omega : j = n) hij (by omega), p.2]
        · rfl }
  left_inv ψ := by
    apply chainMap_ext
    intro i x
    funext u
    have h : i + -n = 0 := u.down
    change (if h' : i + -n = 0 then toSphereAt X n _ i h' else 0) x u = ψ.f i x u
    rw [dif_pos h]
    change ψ.f n (castObj X (by omega : i = n) x) ⟨by omega⟩ = ψ.f i x u
    have hi : i = n := by omega
    subst hi
    rfl
  right_inv p := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have h : n + -n = 0 := by omega
    change (if h' : n + -n = 0 then toSphereAt X n p.1 n h' else 0) x ⟨h⟩ = p.1 x
    rw [dif_pos h]
    exact congrArg p.1 (castObj_rfl X x)

private def dualCocycleEquiv {k : Type} [CommRing k] (X : CochainComplex k) (n : ℤ) :
    { φ : X.obj n →ₗ[k] k // ∀ x : X.obj (n - 1), φ (X.d (n - 1) n (by omega) x) = 0 } ≃
    { ψ : (dualComplex X).obj (-n) // (dualComplex X).d (-n) (-n + 1) rfl ψ = 0 } where
  toFun p :=
    ⟨p.1.comp (castObj X (by omega : - -n = n)),
     by
       apply LinearMap.ext
       intro x
       change (-koszulSign (-n)) •
         p.1 (castObj X (by omega : - -n = n) (X.d (-(-n + 1)) (- -n) (by omega) x)) = 0
       rw [← castObj_d X (by omega : -(-n + 1) = n - 1) (by omega : - -n = n) (by omega)
         (by omega), p.2, smul_zero]⟩
  invFun q :=
    let q' : X.obj (- -n) →ₗ[k] k := q.1
    ⟨q'.comp (castObj X (by omega : n = - -n)),
     fun x => by
       have hq := congrArg (fun (f : (dualComplex X).obj (-n + 1)) =>
         let f' : X.obj (-(-n + 1)) →ₗ[k] k := f
         f' (castObj X (by omega : n - 1 = -(-n + 1)) x)) q.2
       change (-koszulSign (-n)) •
         q' (X.d (-(-n + 1)) (- -n) (by omega)
           (castObj X (by omega : n - 1 = -(-n + 1)) x)) = 0 at hq
       have h0 := congrArg (fun v : k => (-koszulSign (-n)) • v) hq
       rw [neg_koszulSign_smul_smul, smul_zero] at h0
       rw [castObj_d X (by omega : n - 1 = -(-n + 1)) (by omega : n = - -n) (by omega)
         (by omega)] at h0
       exact h0⟩
  left_inv p := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change p.1 (castObj X (by omega) (castObj X (by omega) x)) = p.1 x
    rw [castObj_trans, castObj_rfl]
  right_inv q := by
    let q' : X.obj (- -n) →ₗ[k] k := q.1
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change q' (castObj X (by omega) (castObj X (by omega) x)) = q' x
    rw [castObj_trans, castObj_rfl]

private def adjunctionEquiv {k : Type} [CommRing k] (X : CochainComplex k) (n : ℤ) :
    ChainMap X (sphereComplex k (-n)) ≃ ChainMap (sphereComplex k n) (dualComplex X) :=
  (chainMapToSphereEquiv X n).trans
    ((dualCocycleEquiv X n).trans (chainMapFromSphereEquiv (dualComplex X) n).symm)

private def nullHomotopyFromSphereEquiv {k : Type} [CommRing k] {Y : CochainComplex k}
    {m : ℤ} (ξ : ChainMap (sphereComplex k m) Y) :
    ChainHomotopy ξ (zeroChainMap (sphereComplex k m) Y) ≃
      { y : Y.obj (-m - 1) // Y.d (-m - 1) (-m) (by omega) y = ξ.f (-m) (fun _ => 1) } where
  toFun H := ⟨H.h (-m) (-m - 1) (by omega) (fun _ => 1), by
    have h0 := H.homotopy (-m) (-m - 1) (-m + 1) (by omega) rfl (fun _ => 1)
    change ξ.f (-m) (fun _ => 1) - 0 =
      Y.d (-m - 1) (-m) (by omega) (H.h (-m) (-m - 1) (by omega) (fun _ => 1)) +
        H.h (-m + 1) (-m) rfl 0 at h0
    rw [sub_zero, map_zero, add_zero] at h0
    exact h0.symm⟩
  invFun p :=
    { h := fun i j hji =>
        if h : i + m = 0 then
          { toFun := fun g => g ⟨h⟩ • castObj Y (by omega) p.1
            map_add' := fun g₁ g₂ => by
              change (g₁ ⟨h⟩ + g₂ ⟨h⟩) • castObj Y (by omega) p.1 = _
              rw [add_smul]
            map_smul' := fun c g => by
              change (c * g ⟨h⟩) • castObj Y (by omega) p.1 = _
              rw [mul_smul]
              rfl }
        else 0
      homotopy := fun i j l hji hil g => by
        change ξ.f i g - 0 = Y.d j i hji _ + _
        rw [sub_zero]
        have hzd : (sphereComplex k m).d i l hil g = 0 := rfl
        rw [hzd, map_zero, add_zero]
        by_cases h : i + m = 0
        · simp only [h, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, map_smul]
          have hi : -m = i := by omega
          subst hi
          rw [castObj_d Y (by omega) rfl (by omega) hji, castObj_rfl, p.2]
          have hg : g = g ⟨h⟩ • (fun _ => (1 : k)) := by
            funext u
            change g u = g ⟨h⟩ * 1
            rw [mul_one]
          conv_lhs => rw [hg]
          exact map_smul (ξ.f (-m)) (g ⟨h⟩) (fun _ => (1 : k))
        · simp only [h, ↓reduceDIte, LinearMap.zero_apply, map_zero]
          have hg : g = 0 := by
            funext u
            exact False.elim (h u.down)
          rw [hg, map_zero] }
  left_inv H := by
    apply chainHomotopy_ext
    intro i j hji g
    by_cases h : i + m = 0
    · simp only [h, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
      have hi : -m = i := by omega
      have hj : -m - 1 = j := by omega
      subst hi
      subst hj
      rw [castObj_rfl]
      have hg : g = g ⟨h⟩ • (fun _ => (1 : k)) := by
        funext u
        change g u = g ⟨h⟩ * 1
        rw [mul_one]
      conv_rhs => rw [hg]
      exact (map_smul (H.h (-m) (-m - 1) hji) (g ⟨h⟩) (fun _ => (1 : k))).symm
    · simp only [h, ↓reduceDIte, LinearMap.zero_apply]
      have hg : g = 0 := by
        funext u
        exact False.elim (h u.down)
      rw [hg, map_zero]
  right_inv p := by
    apply Subtype.ext
    have h : -m + m = 0 := by omega
    simp [h, castObj_rfl]

private def chainMapFromSphereToFibEquiv {k : Type} [CommRing k] {X Y : CochainComplex k}
    (g : ChainMap X Y) (m : ℤ) :
    ChainMap (sphereComplex k m) (fib g) ≃
      Σ ξ : ChainMap (sphereComplex k m) X,
        ChainHomotopy (compChainMap g ξ) (zeroChainMap (sphereComplex k m) Y) :=
  (chainMapFromSphereEquiv (fib g) m).trans
    { toFun := fun p =>
        let hx : X.d (-m) (-m + 1) rfl p.1.2 = 0 := congrArg Prod.snd p.2
        let hy : -Y.d (-m - 1) (-m + 1 - 1) (by omega) p.1.1 -
            castObj Y (by omega) (g.f (-m) p.1.2) = 0 := congrArg Prod.fst p.2
        let ξ : ChainMap (sphereComplex k m) X := (chainMapFromSphereEquiv X m).symm ⟨p.1.2, hx⟩
        have hξval : ξ.f (-m) (fun _ => 1) = p.1.2 := by
          have h := (chainMapFromSphereEquiv X m).right_inv ⟨p.1.2, hx⟩
          exact congrArg Subtype.val h
        have hy' : Y.d (-m - 1) (-m) (by omega) (-p.1.1) =
            (compChainMap g ξ).f (-m) (fun _ => 1) := by
          change Y.d (-m - 1) (-m) (by omega) (-p.1.1) = g.f (-m) (ξ.f (-m) (fun _ => 1))
          rw [hξval, map_neg]
          have hcast := congrArg (castObj Y (by omega : -m + 1 - 1 = -m)) hy
          rw [map_zero, map_sub, map_neg, castObj_trans, castObj_rfl,
            ← castObj_d Y rfl (by omega) (by omega) (by omega), castObj_rfl, sub_eq_zero] at hcast
          exact hcast
        ⟨ξ, (nullHomotopyFromSphereEquiv (compChainMap g ξ)).symm ⟨-p.1.1, hy'⟩⟩
      invFun := fun s =>
        let x := (chainMapFromSphereEquiv X m s.1).1
        let hx := (chainMapFromSphereEquiv X m s.1).2
        let y := (nullHomotopyFromSphereEquiv (compChainMap g s.1) s.2).1
        let hy := (nullHomotopyFromSphereEquiv (compChainMap g s.1) s.2).2
        ⟨(-y, x), by
          apply Prod.ext
          · change -Y.d (-m - 1) (-m + 1 - 1) (by omega) (-y) -
                castObj Y (by omega) (g.f (-m) x) = 0
            rw [map_neg, neg_neg]
            have hd := castObj_d Y rfl (by omega : -m = -m + 1 - 1) (by omega) (by omega) y
            rw [castObj_rfl] at hd
            rw [hd, hy]
            exact sub_self _
          · exact hx⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · simp only [Equiv.apply_symm_apply, neg_neg]
        · simp only [Equiv.apply_symm_apply]
      right_inv := fun s => by
        rcases s with ⟨ξ, H⟩
        have h1 : (chainMapFromSphereEquiv X m).symm (chainMapFromSphereEquiv X m ξ) = ξ :=
          (chainMapFromSphereEquiv X m).left_inv ξ
        refine Sigma.ext h1 ?_
        have hheq : ∀ (ξ' : ChainMap (sphereComplex k m) X) (e : ξ' = ξ)
            (y : Y.obj (-m - 1))
            (hy1 : Y.d (-m - 1) (-m) (by omega) y = (compChainMap g ξ').f (-m) (fun _ => 1))
            (hy2 : Y.d (-m - 1) (-m) (by omega) y = (compChainMap g ξ).f (-m) (fun _ => 1)),
            HEq ((nullHomotopyFromSphereEquiv (compChainMap g ξ')).symm ⟨y, hy1⟩)
              ((nullHomotopyFromSphereEquiv (compChainMap g ξ)).symm ⟨y, hy2⟩) := by
          intro ξ' e
          subst e
          intro y _ _
          rfl
        have hstep := hheq ((chainMapFromSphereEquiv X m).symm (chainMapFromSphereEquiv X m ξ)) h1
          (- -(nullHomotopyFromSphereEquiv (compChainMap g ξ) H).1)
          (by
            simp only [neg_neg]
            have hv := (nullHomotopyFromSphereEquiv (compChainMap g ξ) H).2
            rw [h1]
            exact hv)
          (by
            simp only [neg_neg]
            exact (nullHomotopyFromSphereEquiv (compChainMap g ξ) H).2)
        refine hstep.trans ?_
        have hsub : (⟨- -(nullHomotopyFromSphereEquiv (compChainMap g ξ) H).1, by
            simp only [neg_neg]
            exact (nullHomotopyFromSphereEquiv (compChainMap g ξ) H).2⟩ :
            { y : Y.obj (-m - 1) // Y.d (-m - 1) (-m) (by omega) y =
              (compChainMap g ξ).f (-m) (fun _ => 1) }) =
            nullHomotopyFromSphereEquiv (compChainMap g ξ) H := by
          apply Subtype.ext
          exact neg_neg _
        rw [hsub, Equiv.symm_apply_apply] }

private def shiftToSphereEquiv {k : Type} [CommRing k] (X : CochainComplex k) (r n : ℤ) :
    ChainMap (shiftComplex X r) (sphereComplex k (-n)) ≃
      ChainMap X (sphereComplex k (-(n + r))) :=
  let eMid :
      { φ : (shiftComplex X r).obj n →ₗ[k] k //
        ∀ x : (shiftComplex X r).obj (n - 1), φ ((shiftComplex X r).d (n - 1) n (by omega) x) = 0 } ≃
      { φ : X.obj (n + r) →ₗ[k] k //
        ∀ x : X.obj (n + r - 1), φ (X.d (n + r - 1) (n + r) (by omega) x) = 0 } :=
    { toFun := fun p =>
         let p1 : X.obj (n + r) →ₗ[k] k := p.1
         ⟨p1,
          fun x => by
            have h0 := p.2 (castObj X (by omega) x)
            change p1 (koszulSign r •
              X.d (n - 1 + r) (n + r) (by omega) (castObj X (by omega) x)) = 0 at h0
            rw [map_zsmul] at h0
            have h1 := congrArg (fun v : k => koszulSign r • v) h0
            rw [koszulSign_smul_smul, smul_zero] at h1
            rw [castObj_d X (by omega : n + r - 1 = n - 1 + r) rfl (by omega) (by omega),
              castObj_rfl] at h1
            exact h1⟩
      invFun := fun q =>
         let q1 : (shiftComplex X r).obj n →ₗ[k] k := q.1
         ⟨q1,
          fun x => by
            let x' : X.obj (n - 1 + r) := x
            change q.1 (koszulSign r • X.d (n - 1 + r) (n + r) (by omega) x') = 0
            rw [map_zsmul]
            have hx : X.d (n - 1 + r) (n + r) (by omega) x' =
                X.d (n + r - 1) (n + r) (by omega) (castObj X (by omega) x') := by
              rw [castObj_d X (by omega : n - 1 + r = n + r - 1) rfl (by omega) (by omega),
                castObj_rfl]
            rw [hx, q.2, smul_zero]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  ((chainMapToSphereEquiv (shiftComplex X r) n).trans eMid).trans
    (chainMapToSphereEquiv X (n + r)).symm

private def sphereToShiftEquiv {k : Type} [CommRing k] (X : CochainComplex k) (n r : ℤ) :
    ChainMap (sphereComplex k n) X ≃
      ChainMap (sphereComplex k (n - r)) (shiftComplex X (-r)) :=
  let eMid :
      { x : X.obj (-n) // X.d (-n) (-n + 1) rfl x = 0 } ≃
      { x : (shiftComplex X (-r)).obj (-(n - r)) //
        (shiftComplex X (-r)).d (-(n - r)) (-(n - r) + 1) rfl x = 0 } :=
    { toFun := fun p =>
         ⟨castObj X (by omega) p.1, by
           change koszulSign (-r) •
             X.d (-(n - r) + -r) (-(n - r) + 1 + -r) (by omega) (castObj X (by omega) p.1) = 0
           rw [castObj_d X (by omega) (by omega) rfl (by omega), p.2, map_zero, smul_zero]⟩
      invFun := fun q =>
         let q1 : X.obj (-(n - r) + -r) := q.1
         ⟨castObj X (by omega) q1, by
           have h0 := q.2
           change koszulSign (-r) •
             X.d (-(n - r) + -r) (-(n - r) + 1 + -r) (by omega) q1 = 0 at h0
           have h1 := congrArg (fun v => koszulSign (-r) • v) h0
           rw [koszulSign_smul_smul, smul_zero] at h1
           rw [castObj_d X (by omega : -(n - r) + -r = -n) (by omega : -(n - r) + 1 + -r = -n + 1)
             (by omega) rfl q1, h1, map_zero]⟩
      left_inv := fun p => by
         apply Subtype.ext
         exact (castObj_trans X _ _ p.1).trans (castObj_rfl X p.1)
      right_inv := fun q => by
         apply Subtype.ext
         exact (castObj_trans X _ _ q.1).trans (castObj_rfl X q.1) }
  ((chainMapFromSphereEquiv X n).trans eMid).trans
    (chainMapFromSphereEquiv (shiftComplex X (-r)) (n - r)).symm

/-! ### Section 4: Zero-Functor Isomorphisms (`A → 0` and `0 → B`) -/

private def cofibZeroRightIso {R : Type} [Ring R] {A : CochainComplex R}
    (f₀ : ChainMap A (zeroComplex R)) : ChainIso (cofib f₀) (shiftComplex A 1) where
  toFun :=
    { f := fun i => LinearMap.snd R ((zeroComplex R).obj i) (A.obj (i + 1))
      comm := fun i j hij p => by
        subst hij
        have hsign : koszulSign 1 = -1 := by decide
        change koszulSign 1 • A.d (i + 1) (i + 1 + 1) rfl p.2 =
          -A.d (i + 1) (i + 1 + 1) rfl p.2
        rw [hsign, neg_one_zsmul] }
  invFun :=
    { f := fun i => LinearMap.inr R ((zeroComplex R).obj i) (A.obj (i + 1))
      comm := fun i j hij a => by
        subst hij
        have hsign : koszulSign 1 = -1 := by decide
        apply Prod.ext
        · funext e
          exact e.elim
        · change -A.d (i + 1) (i + 1 + 1) rfl a = koszulSign 1 • A.d (i + 1) (i + 1 + 1) rfl a
          rw [hsign, neg_one_zsmul] }
  left_inv := fun i p => by
    apply Prod.ext
    · funext e
      exact e.elim
    · rfl
  right_inv := fun _ _ => rfl

private def fibZeroRightIso {R : Type} [Ring R] {A : CochainComplex R}
    (f₀ : ChainMap A (zeroComplex R)) : ChainIso (fib f₀) A where
  toFun := fibProj f₀
  invFun :=
    { f := fun i => LinearMap.inr R ((zeroComplex R).obj (i - 1)) (A.obj i)
      comm := fun i j hij a => by
        apply Prod.ext
        · funext e
          exact e.elim
        · rfl }
  left_inv := fun i p => by
    apply Prod.ext
    · funext e
      exact e.elim
    · rfl
  right_inv := fun _ _ => rfl

private def cofibZeroLeftIso {R : Type} [Ring R] {B : CochainComplex R}
    (g₀ : ChainMap (zeroComplex R) B) : ChainIso (cofib g₀) B where
  toFun :=
    { f := fun i => LinearMap.fst R (B.obj i) ((zeroComplex R).obj (i + 1))
      comm := fun i j hij p => by
        subst hij
        change B.d i (i + 1) rfl p.1 = B.d i (i + 1) rfl p.1 + g₀.f (i + 1) p.2
        have hp2 : p.2 = 0 := by funext e; exact e.elim
        rw [hp2, map_zero, add_zero] }
  invFun := cofibInl g₀
  left_inv := fun i p => by
    apply Prod.ext
    · rfl
    · funext e
      exact e.elim
  right_inv := fun _ _ => rfl

/-! ### Section 5: Bimodule Hom-Complex Adjunction -/

private def homComplexAdjunctionEquiv {k R : Type} [CommRing k] [Ring R] [Algebra k R]
    (M N : CochainComplex R) (m : ℤ) :
    ChainMap (sphereComplex k m) (homComplex k M N) ≃ ChainMap (shiftComplex M m) N :=
  (chainMapFromSphereEquiv (homComplex k M N) m).trans
    { toFun := fun p =>
        { f := fun i => p.1 (i + m) i ⟨by omega⟩
          comm := fun i j hij x => by
            have hd := congrArg (fun (φ : (homComplex k M N).obj (-m + 1)) =>
              φ (i + m) j ⟨by omega⟩ x) p.2
            change N.d (i + m + -m) j (by omega) (p.1 (i + m) (i + m + -m) ⟨rfl⟩ x) -
                koszulSign (-m) • p.1 (i + m + 1) j ⟨by omega⟩ (M.d (i + m) (i + m + 1) rfl x) =
              0 at hd
            rw [sub_eq_zero] at hd
            change N.d i j hij (p.1 (i + m) i ⟨by omega⟩ x) =
              p.1 (j + m) j ⟨by omega⟩ (koszulSign m • M.d (i + m) (j + m) (by omega) x)
            rw [map_zsmul, ← koszulSign_neg m]
            have h1 : N.d i j hij (p.1 (i + m) i ⟨by omega⟩ x) =
                N.d (i + m + -m) j (by omega) (p.1 (i + m) (i + m + -m) ⟨rfl⟩ x) := by
              have hgen : ∀ (r₁ r₂ : ℤ) (hr : r₁ = r₂) (h1 : r₁ + 1 = j) (h2 : r₂ + 1 = j)
                  (e1 : i + m + -m = r₁) (e2 : i + m + -m = r₂),
                  N.d r₁ j h1 (p.1 (i + m) r₁ ⟨e1⟩ x) = N.d r₂ j h2 (p.1 (i + m) r₂ ⟨e2⟩ x) := by
                intro r₁ r₂ hr; subst hr; intros; rfl
              exact hgen i (i + m + -m) (by omega) hij (by omega) (by omega) rfl
            have h2 : p.1 (i + m + 1) j ⟨by omega⟩ (M.d (i + m) (i + m + 1) rfl x) =
                p.1 (j + m) j ⟨by omega⟩ (M.d (i + m) (j + m) (by omega) x) := by
              have hgen : ∀ (r₁ r₂ : ℤ) (hr : r₁ = r₂) (h1 : i + m + 1 = r₁) (h2 : i + m + 1 = r₂)
                  (e1 : r₁ + -m = j) (e2 : r₂ + -m = j),
                  p.1 r₁ j ⟨e1⟩ (M.d (i + m) r₁ h1 x) =
                  p.1 r₂ j ⟨e2⟩ (M.d (i + m) r₂ h2 x) := by
                intro r₁ r₂ hr; subst hr; intros; rfl
              exact hgen (i + m + 1) (j + m) (by omega) rfl (by omega) (by omega) (by omega)
            rw [h1, hd, h2] }
      invFun := fun ψ =>
        ⟨fun p q hpq =>
          (castObj N (by have := hpq.down; omega : p - m = q)).comp
            ((ψ.f (p - m)).comp (castObj M (by omega : p = p - m + m))),
         by
           funext p q hpq
           apply LinearMap.ext
           intro x
           change N.d (p + -m) q (by have := hpq.down; omega)
               (castObj N (by omega) (ψ.f (p - m) (castObj M (by omega) x))) -
             koszulSign (-m) • castObj N (by have := hpq.down; omega)
               (ψ.f (p + 1 - m) (castObj M (by omega) (M.d p (p + 1) rfl x))) = 0
           have hNd := castObj_d N (by omega : p - m = p + -m)
             (by have := hpq.down; omega : p + 1 - m = q) (by omega) (by have := hpq.down; omega)
             (ψ.f (p - m) (castObj M (by omega) x))
           rw [hNd]
           have hψ := ψ.comm (p - m) (p + 1 - m) (by omega) (castObj M (by omega) x)
           rw [hψ]
           change castObj N (by have := hpq.down; omega)
               (ψ.f (p + 1 - m) (koszulSign m • M.d (p - m + m) (p + 1 - m + m) (by omega)
                 (castObj M (by omega) x))) -
             koszulSign (-m) • castObj N (by have := hpq.down; omega)
               (ψ.f (p + 1 - m) (castObj M (by omega) (M.d p (p + 1) rfl x))) = 0
           have hMd := castObj_d M (by omega : p = p - m + m)
             (by omega : p + 1 = p + 1 - m + m) rfl (by omega) x
           have hzm : ψ.f (p + 1 - m)
               (koszulSign m • (castObj M (by omega : p + 1 = p + 1 - m + m)
                 (M.d p (p + 1) rfl x) : (shiftComplex M m).obj (p + 1 - m))) =
               koszulSign m • ψ.f (p + 1 - m)
                 (castObj M (by omega : p + 1 = p + 1 - m + m) (M.d p (p + 1) rfl x)) :=
             map_zsmul (ψ.f (p + 1 - m)) (koszulSign m) _
           rw [hMd, hzm, map_zsmul (castObj N _), koszulSign_neg m, sub_self]⟩
      left_inv := fun p => by
        apply Subtype.ext
        funext r q hrq
        apply LinearMap.ext
        intro x
        change castObj N (by have := hrq.down; omega)
            (p.1 (r - m + m) (r - m) ⟨by omega⟩ (castObj M (by omega) x)) =
          p.1 r q hrq x
        have hgen : ∀ (r' q' : ℤ) (hr' : r' = r) (hq' : q' = q) (e1 : r' + -m = q'),
            castObj N hq' (p.1 r' q' ⟨e1⟩ (castObj M hr'.symm x)) = p.1 r q hrq x := by
          intro r' q' hr' hq'
          subst hr'
          subst hq'
          intro _
          rfl
        exact hgen (r - m + m) (r - m) (by omega) (by have := hrq.down; omega) (by omega)
      right_inv := fun ψ => by
        apply chainMap_ext
        intro i x
        change castObj N (by omega) (ψ.f (i + m - m) (castObj M (by omega) x)) = ψ.f i x
        have hgen : ∀ (r : ℤ) (hr : r = i),
            castObj N hr (ψ.f r (castObj M (by omega) x)) = ψ.f i x := by
          intro r hr
          subst hr
          rfl
        exact hgen (i + m - m) (by omega) }

/-! ### Section 6: Explicit Non-Nullhomotopic Separation Witnesses -/

private lemma separation_witness {k : Type} [CommRing k] [Nontrivial k] (n : ℤ) :
    (∃ ω : ChainMap (cofib (zeroChainMap (zeroComplex k) (sphereComplex k (-n))))
        (sphereComplex k (-n)),
      IsEmpty (ChainHomotopy ω (zeroChainMap _ _)) ∧
      IsEmpty (ChainHomotopy (compChainMap ω (cofibInl _)) (zeroChainMap _ _))) ∧
    (∀ ξ : ChainMap (sphereComplex k (n - 1)) (dualComplex (sphereComplex k (-n))),
      ξ = zeroChainMap _ _) ∧
    (∀ ω : ChainMap (cofib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k)))
        (sphereComplex k (-n)),
      ω = zeroChainMap _ _) ∧
    (∃ ω : ChainMap (fib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k)))
        (sphereComplex k (-n)),
      IsEmpty (ChainHomotopy ω (zeroChainMap _ _))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨(cofibZeroLeftIso (zeroChainMap (zeroComplex k) (sphereComplex k (-n)))).toFun,
      ⟨fun H => ?_⟩, ⟨fun H => ?_⟩⟩
    · have h0 := H.homotopy n (n - 1) (n + 1) (by omega) rfl (fun _ => 1, fun e => e.elim)
      have hd : (cofib (zeroChainMap (zeroComplex k) (sphereComplex k (-n)))).d n (n + 1) rfl
          (fun _ => 1, fun e => e.elim) = 0 := by
        apply Prod.ext
        · change (0 : (sphereComplex k (-n)).obj (n + 1)) + 0 = 0
          simp
        · funext e; exact e.elim
      rw [hd, map_zero, add_zero] at h0
      have hval := congrFun h0 ⟨by omega⟩
      change (1 : k) - 0 = 0 at hval
      rw [sub_zero] at hval
      exact one_ne_zero hval
    · have h0 := H.homotopy n (n - 1) (n + 1) (by omega) rfl (fun _ => 1)
      have hd : (sphereComplex k (-n)).d n (n + 1) rfl (fun _ => 1) = 0 := rfl
      rw [hd, map_zero, add_zero] at h0
      have hval := congrFun h0 ⟨by omega⟩
      change (1 : k) - 0 = 0 at hval
      rw [sub_zero] at hval
      exact one_ne_zero hval
  · intro ξ
    apply chainMap_ext
    intro i g
    apply LinearMap.ext
    intro h
    by_cases hi : i + (n - 1) = 0
    · have hh : h = 0 := by
        funext u
        have := u.down
        omega
      let f' : (sphereComplex k (-n)).obj (-i) →ₗ[k] k := ξ.f i g
      change f' h = 0
      rw [hh, map_zero]
    · have hg : g = 0 := by
        funext u
        exact False.elim (hi u.down)
      rw [hg, map_zero]
      rfl
  · intro ω
    apply chainMap_ext
    intro i p
    funext u
    have hi : i + -n = 0 := u.down
    have hp : p = 0 := by
      apply Prod.ext
      · funext e; exact e.elim
      · funext v; have := v.down; omega
    rw [hp, map_zero]
    rfl
  · refine ⟨(fibZeroRightIso (zeroChainMap (sphereComplex k (-n)) (zeroComplex k))).toFun,
      ⟨fun H => ?_⟩⟩
    have h0 := H.homotopy n (n - 1) (n + 1) (by omega) rfl (fun e => e.elim, fun _ => 1)
    have hd : (fib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k))).d n (n + 1) rfl
        (fun e => e.elim, fun _ => 1) = 0 := by
      apply Prod.ext
      · funext e; exact e.elim
      · rfl
    rw [hd, map_zero, add_zero] at h0
    have hval := congrFun h0 ⟨by omega⟩
    change (1 : k) - 0 = 0 at hval
    rw [sub_zero] at hval
    exact one_ne_zero hval

end OMA.P_mo_511026

theorem OMA.solution : type_of% @OMA.S_mo_511026.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ A B f
    refine ⟨⟨OMA.P_mo_511026.cofibDualIsoFibDual f, fun i φ => by apply LinearMap.ext; intro b; rfl⟩,
      ⟨OMA.P_mo_511026.fibIsoShiftCofib f⟩,
      fun m => ⟨OMA.P_mo_511026.dualShiftIsoShiftDual A m⟩⟩
  · intro k _ n A B f
    refine ⟨⟨OMA.P_mo_511026.adjunctionEquiv A n⟩, ⟨?_⟩⟩
    exact (OMA.P_mo_511026.adjunctionEquiv (cofib f) n).trans
      ((OMA.P_mo_511026.chainMapEquivOfIsoRight (OMA.P_mo_511026.cofibDualIsoFibDual f)).trans
        (OMA.P_mo_511026.chainMapFromSphereToFibEquiv (dualMap f) n))
  · intro k _ n A B f
    have h1n : -(n - 1) = 1 - n := by omega
    have hpart2 : ChainMap (cofib f) (sphereComplex k (1 - n)) ≃
        Σ ξ : ChainMap (sphereComplex k (n - 1)) (dualComplex B),
          ChainHomotopy (compChainMap (dualMap f) ξ)
            (zeroChainMap (sphereComplex k (n - 1)) (dualComplex A)) := by
      rw [← h1n]
      exact (OMA.P_mo_511026.adjunctionEquiv (cofib f) (n - 1)).trans
        ((OMA.P_mo_511026.chainMapEquivOfIsoRight (OMA.P_mo_511026.cofibDualIsoFibDual f)).trans
          (OMA.P_mo_511026.chainMapFromSphereToFibEquiv (dualMap f) (n - 1)))
    have hfib : ChainMap (fib f) (sphereComplex k (-n)) ≃
        ChainMap (cofib f) (sphereComplex k (1 - n)) := by
      have hshift := OMA.P_mo_511026.shiftToSphereEquiv (cofib f) (-1) n
      have harg : -(n + -1) = 1 - n := by omega
      rw [harg] at hshift
      exact (OMA.P_mo_511026.chainMapEquivOfIsoLeft (OMA.P_mo_511026.fibIsoShiftCofib f)).trans
        hshift
    exact ⟨⟨hfib.trans hpart2⟩, ⟨hpart2⟩⟩
  · intro k _ n A f₀
    refine ⟨⟨OMA.P_mo_511026.cofibZeroRightIso f₀⟩, ⟨?_⟩,
      ⟨OMA.P_mo_511026.fibZeroRightIso f₀⟩, ⟨?_⟩⟩
    · exact (OMA.P_mo_511026.chainMapEquivOfIsoLeft (OMA.P_mo_511026.cofibZeroRightIso f₀)).trans
        (OMA.P_mo_511026.shiftToSphereEquiv A 1 n)
    · exact OMA.P_mo_511026.chainMapEquivOfIsoLeft (OMA.P_mo_511026.fibZeroRightIso f₀)
  · intro k _ n A B f g₀
    refine ⟨⟨?_⟩, ⟨OMA.P_mo_511026.cofibZeroLeftIso g₀⟩⟩
    exact (OMA.P_mo_511026.sphereToShiftEquiv (cofib f) n 1).trans
      ((OMA.P_mo_511026.chainMapEquivOfIsoRight
          (OMA.P_mo_511026.chainIsoSymm (OMA.P_mo_511026.fibIsoShiftCofib f))).trans
        (OMA.P_mo_511026.chainMapFromSphereToFibEquiv f (n - 1)))
  · intro k R _ _ _ M N m
    exact ⟨OMA.P_mo_511026.homComplexAdjunctionEquiv M N m⟩
  · intro k _ _ n
    exact OMA.P_mo_511026.separation_witness n
