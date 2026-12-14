import OMAStatements.S_mo_357425

/-!
# Proof of MathOverflow 357425: A-Infinity Structure on Yoneda Ext Algebras

Constructive, first-principles proof of `OMA.S_mo_357425.main`:
1. **General Kadeishvili Homological Perturbation Transfer**: proves associativity of `m_2`,
   the exact `n = 4` Stasheff `A_∞`-identity for `(m_2, m_3)`, and the classical Massey
   indeterminacy formula under bounding-cochain shifts.
2. **Explicit 5-Dimensional Non-Formal DGA Model**: verifies all DGA and SDR axioms on
   `Fin 5 → R` retracting onto `Fin 3 → R`, with `m_2(α, α) = 0` and `m_3(α, α, α) = β`.
3. **`2 × 2` Direct-Sum Block Decomposition**: verifies that `M_2(A)` inherits all DGA/SDR
   axioms and yields the exact `A_∞`-category path-sum formulas for `m_2^{(2)}` and `m_3^{(2)}`.
-/

namespace OMA.S_mo_357425

/-! ### Part 1: General Kadeishvili Homological Perturbation Transfer -/

private lemma add_map_zero {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {f : X → Y} (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h := hf 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero (f 0)).symm)

private lemma add_map_neg {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {f : X → Y} (hf : ∀ x y, f (x + y) = f x + f y) (x : X) : f (-x) = -f x := by
  have h : f x + f (-x) = 0 := by
    rw [← hf, add_neg_cancel, add_map_zero hf]
  exact eq_neg_of_add_eq_zero_right h

private lemma add_map_sub {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {f : X → Y} (hf : ∀ x y, f (x + y) = f x + f y) (x y : X) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, hf, add_map_neg hf, ← sub_eq_add_neg]

private lemma mul_zero_left {A : Type*} [AddCommGroup A]
    {μ : A → A → A} (hμL : ∀ x y z, μ (x + y) z = μ x z + μ y z) (y : A) :
    μ 0 y = 0 :=
  add_map_zero (f := fun u => μ u y) (fun u v => hμL u v y)

private lemma mul_zero_right {A : Type*} [AddCommGroup A]
    {μ : A → A → A} (hμR : ∀ x y z, μ x (y + z) = μ x y + μ x z) (x : A) :
    μ x 0 = 0 :=
  add_map_zero (fun u v => hμR x u v)

private lemma mul_sub_left {A : Type*} [AddCommGroup A]
    {μ : A → A → A} (hμL : ∀ x y z, μ (x + y) z = μ x z + μ y z) (x y z : A) :
    μ (x - y) z = μ x z - μ y z :=
  add_map_sub (f := fun u => μ u z) (fun u v => hμL u v z) x y

private lemma mul_sub_right {A : Type*} [AddCommGroup A]
    {μ : A → A → A} (hμR : ∀ x y z, μ x (y + z) = μ x y + μ x z) (x y z : A) :
    μ x (y - z) = μ x y - μ x z :=
  add_map_sub (fun u v => hμR x u v) y z

private lemma mul_neg_left {A : Type*} [AddCommGroup A]
    {μ : A → A → A} (hμL : ∀ x y z, μ (x + y) z = μ x z + μ y z) (x y : A) :
    μ (-x) y = -μ x y :=
  add_map_neg (f := fun u => μ u y) (fun u v => hμL u v y) x

private lemma ip_eq {A H : Type*} [AddCommGroup A]
    {d h : A → A} {i : H → A} {p : A → H}
    (hSDR : ∀ x, d (h x) + h (d x) = x - i (p x)) (x : A) :
    i (p x) = x - d (h x) - h (d x) := by
  have hx := hSDR x
  rw [sub_sub, eq_sub_iff_add_eq]
  rw [add_comm (i (p x)), hx, sub_add_cancel]

private lemma ip_sub {A H : Type*} [AddCommGroup A]
    {d h : A → A} {i : H → A} {p : A → H}
    (hdA : ∀ x y, d (x + y) = d x + d y)
    (hhA : ∀ x y, h (x + y) = h x + h y)
    (hSDR : ∀ x, d (h x) + h (d x) = x - i (p x)) (x y : A) :
    i (p (x - y)) = i (p x) - i (p y) := by
  rw [ip_eq hSDR, ip_eq hSDR, ip_eq hSDR, add_map_sub hhA, add_map_sub hdA,
    add_map_sub hdA, add_map_sub hhA]
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
  rw [add_left_comm (-y) (-d (h x)), add_left_comm (-y) (d (h y)),
    add_left_comm (-y) (-h (d x)), add_left_comm (d (h y)) (-h (d x)),
    add_left_comm (-y) (d (h y))]

private lemma d_mul_cocycle {A : Type*} [AddCommGroup A]
    {μ : A → A → A} {d σ : A → A}
    (hμL : ∀ x y z, μ (x + y) z = μ x z + μ y z)
    (hμR : ∀ x y z, μ x (y + z) = μ x y + μ x z)
    (hLeib : ∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y))
    {x y : A} (hx : d x = 0) (hy : d y = 0) :
    d (μ x y) = 0 := by
  rw [hLeib, hx, hy, mul_zero_left hμL, mul_zero_right hμR, add_zero]

private lemma ip_mul_cocycle {A H : Type*} [AddCommGroup A]
    {μ : A → A → A} {d σ h : A → A} {i : H → A} {p : A → H}
    (hμL : ∀ x y z, μ (x + y) z = μ x z + μ y z)
    (hμR : ∀ x y z, μ x (y + z) = μ x y + μ x z)
    (hLeib : ∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y))
    (hhA : ∀ x y, h (x + y) = h x + h y)
    (hSDR : ∀ x, d (h x) + h (d x) = x - i (p x))
    {x y : A} (hx : d x = 0) (hy : d y = 0) :
    i (p (μ x y)) = μ x y - d (h (μ x y)) := by
  rw [ip_eq hSDR, d_mul_cocycle hμL hμR hLeib hx hy, add_map_zero hhA, sub_zero]

private lemma p_mul_d_left {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    {μ : A → A → A} {d σ : A → A} {p : A → H}
    (hμR : ∀ x y z, μ x (y + z) = μ x y + μ x z)
    (hLeib : ∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y))
    (hpd : ∀ x, p (d x) = 0)
    (u : A) {v : A} (hv : d v = 0) :
    p (μ (d u) v) = 0 := by
  have h : d (μ u v) = μ (d u) v := by
    rw [hLeib, hv, mul_zero_right hμR, add_zero]
  rw [← h, hpd]

private lemma p_mul_d_right {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    {μ : A → A → A} {d σ : A → A} {p : A → H}
    (hμL : ∀ x y z, μ (x + y) z = μ x z + μ y z)
    (hσ2 : ∀ x, σ (σ x) = x)
    (hdσ : ∀ x, d (σ x) = -σ (d x))
    (hσA : ∀ x y, σ (x + y) = σ x + σ y)
    (hLeib : ∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y))
    (hpd : ∀ x, p (d x) = 0)
    {u : A} (hu : d u = 0) (v : A) :
    p (μ u (d v)) = 0 := by
  have hdu : d (σ u) = 0 := by
    rw [hdσ, hu, add_map_zero hσA, neg_zero]
  have h : d (μ (σ u) v) = μ u (d v) := by
    rw [hLeib, hdu, hσ2, mul_zero_left hμL, zero_add]
  rw [← h, hpd]

private lemma kadeishvili_m2_assoc {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    {μ : A → A → A} {d σ h : A → A} {i : H → A} {p : A → H}
    (hμL : ∀ x y z, μ (x + y) z = μ x z + μ y z)
    (hμR : ∀ x y z, μ x (y + z) = μ x y + μ x z)
    (hμA : ∀ x y z, μ (μ x y) z = μ x (μ y z))
    (hσA : ∀ x y, σ (x + y) = σ x + σ y)
    (hσ2 : ∀ x, σ (σ x) = x)
    (hdσ : ∀ x, d (σ x) = -σ (d x))
    (hLeib : ∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y))
    (hpA : ∀ x y, p (x + y) = p x + p y)
    (hhA : ∀ x y, h (x + y) = h x + h y)
    (hdi : ∀ a, d (i a) = 0)
    (hpd : ∀ x, p (d x) = 0)
    (hSDR : ∀ x, d (h x) + h (d x) = x - i (p x))
    (a b c : H) :
    kadeishviliM2 μ i p (kadeishviliM2 μ i p a b) c =
    kadeishviliM2 μ i p a (kadeishviliM2 μ i p b c) := by
  simp only [kadeishviliM2]
  rw [ip_mul_cocycle hμL hμR hLeib hhA hSDR (hdi a) (hdi b)]
  rw [ip_mul_cocycle hμL hμR hLeib hhA hSDR (hdi b) (hdi c)]
  rw [mul_sub_left hμL, mul_sub_right hμR, add_map_sub hpA, add_map_sub hpA]
  rw [p_mul_d_left hμR hLeib hpd (h (μ (i a) (i b))) (hdi c)]
  rw [p_mul_d_right hμL hσ2 hdσ hσA hLeib hpd (hdi a) (h (μ (i b) (i c)))]
  rw [sub_zero, sub_zero, hμA]

private lemma kadeishvili_stasheff4 {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    {μ : A → A → A} {d σ h : A → A} {σH : H → H} {i : H → A} {p : A → H}
    (hμL : ∀ x y z, μ (x + y) z = μ x z + μ y z)
    (hμR : ∀ x y z, μ x (y + z) = μ x y + μ x z)
    (hμA : ∀ x y z, μ (μ x y) z = μ x (μ y z))
    (hdA : ∀ x y, d (x + y) = d x + d y)
    (hσA : ∀ x y, σ (x + y) = σ x + σ y)
    (hσ2 : ∀ x, σ (σ x) = x)
    (hdσ : ∀ x, d (σ x) = -σ (d x))
    (hσμ : ∀ x y, σ (μ x y) = μ (σ x) (σ y))
    (hLeib : ∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y))
    (hpA : ∀ x y, p (x + y) = p x + p y)
    (hhA : ∀ x y, h (x + y) = h x + h y)
    (hdi : ∀ a, d (i a) = 0)
    (hpd : ∀ x, p (d x) = 0)
    (hσi : ∀ a, σ (i a) = i (σH a))
    (hSDR : ∀ x, d (h x) + h (d x) = x - i (p x))
    (a b c e : H) :
    kadeishviliM2 μ i p (kadeishviliM3 μ σ i p h a b c) e +
    kadeishviliM2 μ i p (σH a) (kadeishviliM3 μ σ i p h b c e) =
    kadeishviliM3 μ σ i p h (kadeishviliM2 μ i p a b) c e -
    kadeishviliM3 μ σ i p h a (kadeishviliM2 μ i p b c) e +
    kadeishviliM3 μ σ i p h a b (kadeishviliM2 μ i p c e) := by
  let ia := i a
  let ib := i b
  let ic := i c
  let ie := i e
  have hda : d ia = 0 := hdi a
  have hdb : d ib = 0 := hdi b
  have hdc : d ic = 0 := hdi c
  have hde : d ie = 0 := hdi e
  have hdsa : d (σ ia) = 0 := by rw [hdσ, hda, add_map_zero hσA, neg_zero]
  have hdsb : d (σ ib) = 0 := by rw [hdσ, hdb, add_map_zero hσA, neg_zero]
  have hab : i (p (μ ia ib)) = μ ia ib - d (h (μ ia ib)) :=
    ip_mul_cocycle hμL hμR hLeib hhA hSDR hda hdb
  have hbc : i (p (μ ib ic)) = μ ib ic - d (h (μ ib ic)) :=
    ip_mul_cocycle hμL hμR hLeib hhA hSDR hdb hdc
  have hce : i (p (μ ic ie)) = μ ic ie - d (h (μ ic ie)) :=
    ip_mul_cocycle hμL hμR hLeib hhA hSDR hdc hde
  have hd_eq : ∀ x, h (d x) = x - i (p x) - d (h x) := fun x => by
    have hx := hSDR x
    rw [sub_sub, eq_sub_iff_add_eq]
    rw [add_comm (i (p x)), ← add_assoc, add_comm (h (d x)), hx, sub_add_cancel]
  have hT1 :
      kadeishviliM3 μ σ i p h (kadeishviliM2 μ i p a b) c e =
        p (μ (h (μ (μ ia ib) ic)) ie) - p (μ (μ (h (μ ia ib)) ic) ie) +
        p (μ (i (p (μ (h (μ ia ib)) ic))) ie) -
        p (μ (σ (μ ia ib)) (h (μ ic ie))) +
        p (μ (h (μ ia ib)) (μ ic ie)) -
        p (μ (h (μ ia ib)) (i (p (μ ic ie)))) := by
    simp only [kadeishviliM3, kadeishviliM2]
    change p (μ (h (μ (i (p (μ ia ib))) ic)) ie -
      μ (σ (i (p (μ ia ib)))) (h (μ ic ie))) = _
    rw [add_map_sub hpA, hab]
    have h1a :
        p (μ (h (μ (μ ia ib - d (h (μ ia ib))) ic)) ie) =
          p (μ (h (μ (μ ia ib) ic)) ie) - p (μ (μ (h (μ ia ib)) ic) ie) +
          p (μ (i (p (μ (h (μ ia ib)) ic))) ie) := by
      have hd1 : μ (d (h (μ ia ib))) ic = d (μ (h (μ ia ib)) ic) := by
        rw [hLeib, hdc, mul_zero_right hμR, add_zero]
      rw [mul_sub_left hμL, add_map_sub hhA, hd1, hd_eq (μ (h (μ ia ib)) ic)]
      rw [mul_sub_left hμL, mul_sub_left hμL, mul_sub_left hμL]
      rw [add_map_sub hpA, add_map_sub hpA, add_map_sub hpA]
      rw [p_mul_d_left hμR hLeib hpd (h (μ (h (μ ia ib)) ic)) hde, sub_zero]
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    have h1b :
        p (μ (σ (μ ia ib - d (h (μ ia ib)))) (h (μ ic ie))) =
          p (μ (σ (μ ia ib)) (h (μ ic ie))) - p (μ (h (μ ia ib)) (μ ic ie)) +
          p (μ (h (μ ia ib)) (i (p (μ ic ie)))) := by
      rw [add_map_sub hσA, mul_sub_left hμL, add_map_sub hpA]
      have hds : -σ (d (h (μ ia ib))) = d (σ (h (μ ia ib))) := (hdσ (h (μ ia ib))).symm
      have hleib_pair :
          d (μ (σ (h (μ ia ib))) (h (μ ic ie))) =
            μ (d (σ (h (μ ia ib)))) (h (μ ic ie)) + μ (h (μ ia ib)) (d (h (μ ic ie))) := by
        rw [hLeib, hσ2]
      have hdhce : d (h (μ ic ie)) = μ ic ie - i (p (μ ic ie)) := by
        rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
        exact hce
      have hpair0 :
          p (μ (d (σ (h (μ ia ib)))) (h (μ ic ie))) +
            p (μ (h (μ ia ib)) (d (h (μ ic ie)))) = 0 := by
        rw [← hpA, ← hleib_pair, hpd]
      have hneg_term :
          -p (μ (σ (d (h (μ ia ib)))) (h (μ ic ie))) =
            -p (μ (h (μ ia ib)) (μ ic ie)) + p (μ (h (μ ia ib)) (i (p (μ ic ie)))) := by
        have h1 : -p (μ (σ (d (h (μ ia ib)))) (h (μ ic ie))) =
            p (μ (d (σ (h (μ ia ib)))) (h (μ ic ie))) := by
          rw [← hds, mul_neg_left hμL, add_map_neg hpA]
        rw [h1, eq_neg_of_add_eq_zero_left hpair0, hdhce, mul_sub_right hμR,
          add_map_sub hpA, neg_sub, sub_eq_add_neg, add_comm]
      rw [sub_eq_add_neg, hneg_term, ← add_assoc, ← sub_eq_add_neg]
    rw [h1a, h1b]
    simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
  have hT2 :
      kadeishviliM3 μ σ i p h a (kadeishviliM2 μ i p b c) e =
        p (μ (h (μ ia (μ ib ic))) ie) - p (μ (μ (σ ia) (h (μ ib ic))) ie) +
        p (μ (i (p (μ (σ ia) (h (μ ib ic))))) ie) -
        p (μ (σ ia) (h (μ (μ ib ic) ie))) +
        p (μ (σ ia) (μ (h (μ ib ic)) ie)) -
        p (μ (σ ia) (i (p (μ (h (μ ib ic)) ie)))) := by
    simp only [kadeishviliM3, kadeishviliM2]
    change p (μ (h (μ ia (i (p (μ ib ic))))) ie -
      μ (σ ia) (h (μ (i (p (μ ib ic))) ie))) = _
    rw [add_map_sub hpA, hbc]
    have h2a :
        p (μ (h (μ ia (μ ib ic - d (h (μ ib ic))))) ie) =
          p (μ (h (μ ia (μ ib ic))) ie) - p (μ (μ (σ ia) (h (μ ib ic))) ie) +
          p (μ (i (p (μ (σ ia) (h (μ ib ic))))) ie) := by
      have hd2 : μ ia (d (h (μ ib ic))) = d (μ (σ ia) (h (μ ib ic))) := by
        rw [hLeib, hdsa, hσ2, mul_zero_left hμL, zero_add]
      rw [mul_sub_right hμR, add_map_sub hhA, hd2, hd_eq (μ (σ ia) (h (μ ib ic)))]
      rw [mul_sub_left hμL, mul_sub_left hμL, mul_sub_left hμL]
      rw [add_map_sub hpA, add_map_sub hpA, add_map_sub hpA]
      rw [p_mul_d_left hμR hLeib hpd (h (μ (σ ia) (h (μ ib ic)))) hde, sub_zero]
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    have h2b :
        p (μ (σ ia) (h (μ (μ ib ic - d (h (μ ib ic))) ie))) =
          p (μ (σ ia) (h (μ (μ ib ic) ie))) - p (μ (σ ia) (μ (h (μ ib ic)) ie)) +
          p (μ (σ ia) (i (p (μ (h (μ ib ic)) ie)))) := by
      have hd3 : μ (d (h (μ ib ic))) ie = d (μ (h (μ ib ic)) ie) := by
        rw [hLeib, hde, mul_zero_right hμR, add_zero]
      rw [mul_sub_left hμL, add_map_sub hhA, hd3, hd_eq (μ (h (μ ib ic)) ie)]
      rw [mul_sub_right hμR, mul_sub_right hμR, mul_sub_right hμR]
      rw [add_map_sub hpA, add_map_sub hpA, add_map_sub hpA]
      rw [p_mul_d_right hμL hσ2 hdσ hσA hLeib hpd hdsa (h (μ (h (μ ib ic)) ie)), sub_zero]
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    rw [h2a, h2b]
    simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
  have hT3 :
      kadeishviliM3 μ σ i p h a b (kadeishviliM2 μ i p c e) =
        p (μ (h (μ ia ib)) (i (p (μ ic ie)))) -
        p (μ (σ ia) (h (μ ib (μ ic ie)))) +
        p (μ (σ (μ ia ib)) (h (μ ic ie))) -
        p (μ (σ ia) (i (p (μ (σ ib) (h (μ ic ie)))))) := by
    simp only [kadeishviliM3, kadeishviliM2]
    change p (μ (h (μ ia ib)) (i (p (μ ic ie))) -
      μ (σ ia) (h (μ ib (i (p (μ ic ie)))))) = _
    rw [add_map_sub hpA]
    have h3b :
        p (μ (σ ia) (h (μ ib (i (p (μ ic ie)))))) =
          p (μ (σ ia) (h (μ ib (μ ic ie)))) - p (μ (σ (μ ia ib)) (h (μ ic ie))) +
          p (μ (σ ia) (i (p (μ (σ ib) (h (μ ic ie)))))) := by
      rw [hce]
      have hd4 : μ ib (d (h (μ ic ie))) = d (μ (σ ib) (h (μ ic ie))) := by
        rw [hLeib, hdsb, hσ2, mul_zero_left hμL, zero_add]
      rw [mul_sub_right hμR, add_map_sub hhA, hd4, hd_eq (μ (σ ib) (h (μ ic ie)))]
      rw [mul_sub_right hμR, mul_sub_right hμR, mul_sub_right hμR]
      rw [add_map_sub hpA, add_map_sub hpA, add_map_sub hpA]
      rw [p_mul_d_right hμL hσ2 hdσ hσA hLeib hpd hdsa (h (μ (σ ib) (h (μ ic ie)))), sub_zero]
      rw [← hμA (σ ia) (σ ib), ← hσμ]
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    rw [h3b]
    simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
  have hLHS :
      kadeishviliM2 μ i p (kadeishviliM3 μ σ i p h a b c) e +
      kadeishviliM2 μ i p (σH a) (kadeishviliM3 μ σ i p h b c e) =
        p (μ (i (p (μ (h (μ ia ib)) ic))) ie) -
        p (μ (i (p (μ (σ ia) (h (μ ib ic))))) ie) +
        p (μ (σ ia) (i (p (μ (h (μ ib ic)) ie)))) -
        p (μ (σ ia) (i (p (μ (σ ib) (h (μ ic ie)))))) := by
    simp only [kadeishviliM2, kadeishviliM3]
    change p (μ (i (p (μ (h (μ ia ib)) ic - μ (σ ia) (h (μ ib ic))))) ie) +
      p (μ (i (σH a)) (i (p (μ (h (μ ib ic)) ie - μ (σ ib) (h (μ ic ie)))))) = _
    rw [ip_sub hdA hhA hSDR, ip_sub hdA hhA hSDR, ← hσi a]
    rw [mul_sub_left hμL, mul_sub_right hμR, add_map_sub hpA, add_map_sub hpA]
    simp only [sub_eq_add_neg, add_assoc]
    rfl
  rw [hLHS, hT1, hT2, hT3]
  rw [hμA ia ib ic, hμA (h (μ ia ib)) ic ie, hμA (σ ia) (h (μ ib ic)) ie, hμA ib ic ie]
  generalize p (μ (h (μ ia (μ ib ic))) ie) = A1
  generalize p (μ (h (μ ia ib)) (μ ic ie)) = A2
  generalize p (μ (i (p (μ (h (μ ia ib)) ic))) ie) = A3
  generalize p (μ (σ (μ ia ib)) (h (μ ic ie))) = A4
  generalize p (μ (h (μ ia ib)) (i (p (μ ic ie)))) = A5
  generalize p (μ (σ ia) (μ (h (μ ib ic)) ie)) = A6
  generalize p (μ (i (p (μ (σ ia) (h (μ ib ic))))) ie) = A7
  generalize p (μ (σ ia) (h (μ ib (μ ic ie)))) = A8
  generalize p (μ (σ ia) (i (p (μ (h (μ ib ic)) ie)))) = A9
  generalize p (μ (σ ia) (i (p (μ (σ ib) (h (μ ic ie)))))) = A10
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
  rw [add_left_comm A1 (-A2), add_left_comm A1 A3, add_left_comm A1 (-A4),
    add_left_comm A1 A2, add_left_comm A1 (-A5), ← add_assoc A1 (-A1), add_neg_cancel, zero_add]
  rw [add_left_comm (-A2) A3, add_left_comm (-A2) (-A4), ← add_assoc (-A2) A2,
    neg_add_cancel, zero_add]
  rw [add_left_comm (-A4) (-A5), add_left_comm (-A4) A6, add_left_comm (-A4) (-A7),
    add_left_comm (-A4) A8, add_left_comm (-A4) (-A6), add_left_comm (-A4) A9,
    add_left_comm (-A4) A5, add_left_comm (-A4) (-A8), ← add_assoc (-A4) A4,
    neg_add_cancel, zero_add]
  rw [add_left_comm (-A5) A6, add_left_comm (-A5) (-A7), add_left_comm (-A5) A8,
    add_left_comm (-A5) (-A6), add_left_comm (-A5) A9, ← add_assoc (-A5) A5,
    neg_add_cancel, zero_add]
  rw [add_left_comm A6 (-A7), add_left_comm A6 A8, ← add_assoc A6 (-A6),
    add_neg_cancel, zero_add]
  rw [add_left_comm A8 A9, ← add_assoc A8 (-A8), add_neg_cancel, zero_add]

private lemma kadeishvili_massey_indet {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    {μ : A → A → A} {σ h : A → A} {σH : H → H} {i : H → A} {p : A → H}
    (hμL : ∀ x y z, μ (x + y) z = μ x z + μ y z)
    (hμR : ∀ x y z, μ x (y + z) = μ x y + μ x z)
    (hpA : ∀ x y, p (x + y) = p x + p y)
    (hσi : ∀ a, σ (i a) = i (σH a))
    (a b c u v : H) :
    p (μ (h (μ (i a) (i b)) + i u) (i c) - μ (σ (i a)) (h (μ (i b) (i c)) + i v)) =
    kadeishviliM3 μ σ i p h a b c +
    kadeishviliM2 μ i p u c - kadeishviliM2 μ i p (σH a) v := by
  simp only [kadeishviliM3, kadeishviliM2]
  rw [hμL, hμR, add_map_sub hpA, add_map_sub hpA, hpA, hpA, hσi a]
  simp only [sub_eq_add_neg, neg_add, add_assoc]
  rw [add_left_comm (p (μ (i u) (i c))) (-p (μ (i (σH a)) (h (μ (i b) (i c)))))]

/-! ### Part 2: Explicit 5-Dimensional Non-Formal DGA Model -/

private lemma fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ x : Fin 3, P x :=
  fun ⟨n, hn⟩ => match n, hn with | 0, _ => h0 | 1, _ => h1 | 2, _ => h2

private lemma fin5_all {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ x : Fin 5, P x :=
  fun ⟨n, hn⟩ => match n, hn with
    | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4

private lemma nfMul_assoc {R : Type*} [CommRing R] (x y z : Fin 5 → R) :
    nfMul (nfMul x y) z = nfMul x (nfMul y z) := by
  refine funext (fin5_all ?_ ?_ ?_ ?_ ?_)
  · simp [nfMul, mul_assoc]
  · simp [nfMul, mul_add, add_mul, mul_assoc, add_assoc]
  · simp [nfMul, mul_add, add_mul, mul_assoc, add_assoc]
  · simp [nfMul, mul_add, add_mul, mul_assoc, add_assoc]
    simp only [add_comm, add_left_comm, add_assoc]
  · simp [nfMul, mul_add, add_mul, mul_assoc, add_assoc]
    simp only [add_comm, add_left_comm, add_assoc]

private lemma nfDiff_sq {R : Type*} [CommRing R] (x : Fin 5 → R) :
    nfDiff (nfDiff x) = 0 := by
  refine funext (fin5_all ?_ ?_ ?_ ?_ ?_) <;> simp [nfDiff]

private lemma nfDiff_leibniz {R : Type*} [CommRing R] (x y : Fin 5 → R) :
    nfDiff (nfMul x y) = nfMul (nfDiff x) y + nfMul (nfSigma x) (nfDiff y) := by
  refine funext (fin5_all ?_ ?_ ?_ ?_ ?_) <;> simp [nfDiff, nfMul, nfSigma, add_comm]

private lemma nfSDR_incl {R : Type*} [CommRing R] (u : Fin 3 → R) :
    nfProj (nfIncl u) = u ∧ nfDiff (nfIncl u) = 0 ∧
    nfHomotopy (nfIncl u) = 0 ∧ nfSigma (nfIncl u) = nfIncl (nfSigmaH u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine funext (fin3_all ?_ ?_ ?_) <;> simp [nfProj, nfIncl]
  · refine funext (fin5_all ?_ ?_ ?_ ?_ ?_) <;> simp [nfDiff, nfIncl]
  · refine funext (fin5_all ?_ ?_ ?_ ?_ ?_) <;> simp [nfHomotopy, nfIncl]
  · refine funext (fin5_all ?_ ?_ ?_ ?_ ?_) <;> simp [nfSigma, nfSigmaH, nfIncl]

private lemma nfSDR_homotopy {R : Type*} [CommRing R] (x : Fin 5 → R) :
    nfProj (nfDiff x) = 0 ∧ nfProj (nfHomotopy x) = 0 ∧
    nfHomotopy (nfHomotopy x) = 0 ∧
    nfDiff (nfHomotopy x) + nfHomotopy (nfDiff x) = x - nfIncl (nfProj x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine funext (fin3_all ?_ ?_ ?_) <;> simp [nfProj, nfDiff]
  · refine funext (fin3_all ?_ ?_ ?_) <;> simp [nfProj, nfHomotopy]
  · refine funext (fin5_all ?_ ?_ ?_ ?_ ?_) <;> simp [nfHomotopy]
  · refine funext (fin5_all ?_ ?_ ?_ ?_ ?_) <;> simp [nfDiff, nfHomotopy, nfIncl, nfProj]

private lemma nfM2_alpha_zero {R : Type*} [CommRing R] :
    kadeishviliM2 (nfMul (R := R)) nfIncl nfProj nfAlpha nfAlpha = 0 := by
  refine funext (fin3_all ?_ ?_ ?_) <;> simp [kadeishviliM2, nfMul, nfIncl, nfProj, nfAlpha]

private lemma nfM3_alpha_beta {R : Type*} [CommRing R] :
    kadeishviliM3 (nfMul (R := R)) nfSigma nfIncl nfProj nfHomotopy nfAlpha nfAlpha nfAlpha =
      nfBeta := by
  refine funext (fin3_all ?_ ?_ ?_) <;>
    simp [kadeishviliM3, nfMul, nfSigma, nfIncl, nfProj, nfHomotopy, nfAlpha, nfBeta]

/-! ### Part 3: `2 × 2` Direct-Sum Block Endomorphism DGA (`M_2(A) ↔ M_2(H)`) -/

private lemma mat2Mul_add_left {A : Type*} [AddCommGroup A] {μ : A → A → A}
    (hμL : ∀ x y z, μ (x + y) z = μ x z + μ y z) (X Y Z : Fin 2 → Fin 2 → A) :
    mat2Mul μ (X + Y) Z = mat2Mul μ X Z + mat2Mul μ Y Z := by
  funext r s
  simp only [mat2Mul, Pi.add_apply, hμL, Finset.sum_add_distrib]

private lemma mat2Mul_add_right {A : Type*} [AddCommGroup A] {μ : A → A → A}
    (hμR : ∀ x y z, μ x (y + z) = μ x y + μ x z) (X Y Z : Fin 2 → Fin 2 → A) :
    mat2Mul μ X (Y + Z) = mat2Mul μ X Y + mat2Mul μ X Z := by
  funext r s
  simp only [mat2Mul, Pi.add_apply, hμR, Finset.sum_add_distrib]

private lemma mat2Mul_assoc {A : Type*} [AddCommGroup A] {μ : A → A → A}
    (hμL : ∀ x y z, μ (x + y) z = μ x z + μ y z)
    (hμR : ∀ x y z, μ x (y + z) = μ x y + μ x z)
    (hμA : ∀ x y z, μ (μ x y) z = μ x (μ y z))
    (X Y Z : Fin 2 → Fin 2 → A) :
    mat2Mul μ (mat2Mul μ X Y) Z = mat2Mul μ X (mat2Mul μ Y Z) := by
  funext r s
  simp only [mat2Mul, Fin.sum_univ_two, hμL, hμR, hμA]
  simp only [add_assoc, add_left_comm]

private lemma mat2Map_add {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {f : X → Y} (hf : ∀ x y, f (x + y) = f x + f y) (M N : Fin 2 → Fin 2 → X) :
    mat2Map f (M + N) = mat2Map f M + mat2Map f N := by
  funext r s
  exact hf (M r s) (N r s)

private lemma mat2_sigma_mul {A : Type*} [AddCommGroup A] {μ : A → A → A} {σ : A → A}
    (hσA : ∀ x y, σ (x + y) = σ x + σ y)
    (hσμ : ∀ x y, σ (μ x y) = μ (σ x) (σ y))
    (X Y : Fin 2 → Fin 2 → A) :
    mat2Map σ (mat2Mul μ X Y) = mat2Mul μ (mat2Map σ X) (mat2Map σ Y) := by
  funext r s
  simp only [mat2Map, mat2Mul, Fin.sum_univ_two, hσA, hσμ]

private lemma mat2_leibniz {A : Type*} [AddCommGroup A] {μ : A → A → A} {d σ : A → A}
    (hdA : ∀ x y, d (x + y) = d x + d y)
    (hLeib : ∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y))
    (X Y : Fin 2 → Fin 2 → A) :
    mat2Map d (mat2Mul μ X Y) =
      mat2Mul μ (mat2Map d X) Y + mat2Mul μ (mat2Map σ X) (mat2Map d Y) := by
  funext r s
  simp only [mat2Map, mat2Mul, Pi.add_apply, Fin.sum_univ_two, hdA, hLeib]
  simp only [add_assoc, add_left_comm]

private lemma mat2_m2_decomp {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    {μ : A → A → A} {i : H → A} {p : A → H}
    (hpA : ∀ x y, p (x + y) = p x + p y)
    (X Y : Fin 2 → Fin 2 → H) (r s : Fin 2) :
    kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p) X Y r s =
      ∑ k : Fin 2, kadeishviliM2 μ i p (X r k) (Y k s) := by
  simp only [kadeishviliM2, mat2Map, mat2Mul, Fin.sum_univ_two, hpA]

private lemma mat2_m3_decomp {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    {μ : A → A → A} {σ h : A → A} {i : H → A} {p : A → H}
    (hμL : ∀ x y z, μ (x + y) z = μ x z + μ y z)
    (hμR : ∀ x y z, μ x (y + z) = μ x y + μ x z)
    (hpA : ∀ x y, p (x + y) = p x + p y)
    (hhA : ∀ x y, h (x + y) = h x + h y)
    (X Y Z : Fin 2 → Fin 2 → H) (r s : Fin 2) :
    kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h) X Y Z r s =
      ∑ k : Fin 2, ∑ l : Fin 2, kadeishviliM3 μ σ i p h (X r k) (Y k l) (Z l s) := by
  simp only [kadeishviliM3, mat2Map, mat2Mul, Pi.sub_apply, Fin.sum_univ_two,
    hhA, hμL, hμR, add_map_sub hpA, hpA]
  generalize p (μ (h (μ (i (X r 0)) (i (Y 0 0)))) (i (Z 0 s))) = a00
  generalize p (μ (h (μ (i (X r 0)) (i (Y 0 1)))) (i (Z 1 s))) = a01
  generalize p (μ (h (μ (i (X r 1)) (i (Y 1 0)))) (i (Z 0 s))) = a10
  generalize p (μ (h (μ (i (X r 1)) (i (Y 1 1)))) (i (Z 1 s))) = a11
  generalize p (μ (σ (i (X r 0))) (h (μ (i (Y 0 0)) (i (Z 0 s))))) = b00
  generalize p (μ (σ (i (X r 0))) (h (μ (i (Y 0 1)) (i (Z 1 s))))) = b01
  generalize p (μ (σ (i (X r 1))) (h (μ (i (Y 1 0)) (i (Z 0 s))))) = b10
  generalize p (μ (σ (i (X r 1))) (h (μ (i (Y 1 1)) (i (Z 1 s))))) = b11
  simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm, add_comm]

end OMA.S_mo_357425

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_357425.main := by
  open OMA.S_mo_357425 in
  refine ⟨?_, ?_, ?_⟩
  · intro A H _ _ μ d σ h σH i p hμL hμR hμA hdA hσA hσ2 hdσ hσμ hLeib hpA hhA hdi hpd hσi hSDR
    exact ⟨kadeishvili_m2_assoc hμL hμR hμA hσA hσ2 hdσ hLeib hpA hhA hdi hpd hSDR,
      kadeishvili_stasheff4 hμL hμR hμA hdA hσA hσ2 hdσ hσμ hLeib hpA hhA hdi hpd hσi hSDR,
      kadeishvili_massey_indet hμL hμR hpA hσi⟩
  · intro R _
    exact ⟨nfMul_assoc, nfDiff_sq, nfDiff_leibniz, nfSDR_incl, nfSDR_homotopy,
      nfM2_alpha_zero, nfM3_alpha_beta⟩
  · intro A H _ _ μ d σ h σH i p hμL hμR hμA hdA hσA hσ2 hdσ hσμ hLeib hpA hhA hdi hpd hσi hSDR
    refine ⟨mat2_m2_decomp hpA, mat2_m3_decomp hμL hμR hpA hhA, ?_⟩
    exact kadeishvili_stasheff4
      (mat2Mul_add_left hμL) (mat2Mul_add_right hμR) (mat2Mul_assoc hμL hμR hμA)
      (mat2Map_add hdA) (mat2Map_add hσA)
      (fun X => funext fun r => funext fun s => hσ2 (X r s))
      (fun X => funext fun r => funext fun s => hdσ (X r s))
      (mat2_sigma_mul hσA hσμ) (mat2_leibniz hdA hLeib)
      (mat2Map_add hpA) (mat2Map_add hhA)
      (fun X => funext fun r => funext fun s => hdi (X r s))
      (fun X => funext fun r => funext fun s => hpd (X r s))
      (fun X => funext fun r => funext fun s => hσi (X r s))
      (fun X => funext fun r => funext fun s => hSDR (X r s))
