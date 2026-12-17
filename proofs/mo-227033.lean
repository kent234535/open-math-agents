import OMAStatements.S_mo_227033

namespace OMA.S_mo_227033

private theorem ab_neg_add {A : Type} [AddCommGroup A] (a b : A) : -(a + b) = -a + -b := by
  apply add_left_cancel (a := a + b)
  rw [add_neg_cancel]
  symm
  calc (a + b) + (-a + -b)
      = (a + (b + -a)) + -b := by rw [← add_assoc (a + b), add_assoc a b (-a)]
    _ = (a + (-a + b)) + -b := by rw [add_comm b (-a)]
    _ = (a + -a) + (b + -b) := by rw [← add_assoc a (-a) b, add_assoc (a + -a) b (-b)]
    _ = 0 := by rw [add_neg_cancel, add_neg_cancel, add_zero]

private theorem ab_neg_neg {A : Type} [AddCommGroup A] (a : A) : - -a = a := by
  apply add_left_cancel (a := -a)
  rw [add_neg_cancel, neg_add_cancel]

private theorem ab_add_cancel_pair {A : Type} [AddCommGroup A] (a b c : A) :
    (a + -b) + (b + c) = a + c := by
  rw [← add_assoc (a + -b) b c, add_assoc a (-b) b, neg_add_cancel, add_zero]

private theorem ab_add4_comm {A : Type} [AddCommGroup A] (a₁ a₂ b₁ b₂ : A) :
    (a₁ + a₂) + (b₁ + b₂) = (a₁ + b₁) + (a₂ + b₂) := by
  calc (a₁ + a₂) + (b₁ + b₂)
      = a₁ + (a₂ + b₁) + b₂ := by rw [← add_assoc (a₁ + a₂), add_assoc a₁ a₂ b₁]
    _ = a₁ + (b₁ + a₂) + b₂ := by rw [add_comm a₂ b₁]
    _ = (a₁ + b₁) + (a₂ + b₂) := by rw [← add_assoc a₁ b₁ a₂, add_assoc (a₁ + b₁) a₂ b₂]

private theorem ab_rearrange_coboundary {A : Type} [AddCommGroup A]
    (a b c d e f g h i j : A) :
    (a - b + c - d) + (b - e + f - g) + (d - h + g - i) =
    (a - e + j - h) + (c - j + f - i) := by
  simp only [sub_eq_add_neg]
  have hL :
      (a + -b + c + -d) + (b + -e + f + -g) + (d + -h + g + -i) =
      (a + c + f) + (-e + -h + -i) := by
    have p1 : (a + -b + c + -d) + (b + -e + f + -g) =
        (a + c + f + -e) + (-d + -g) := by
      calc (a + -b + c + -d) + (b + -e + f + -g)
          = ((a + -b) + (c + -d)) + ((b + -e) + (f + -g)) := by
            rw [add_assoc (a + -b) c (-d), add_assoc (b + -e) f (-g)]
        _ = ((a + -b) + (b + -e)) + ((c + -d) + (f + -g)) := ab_add4_comm _ _ _ _
        _ = (a + -e) + ((c + f) + (-d + -g)) := by
            rw [ab_add_cancel_pair a b (-e), ab_add4_comm c (-d) f (-g)]
        _ = ((a + -e) + (c + f)) + (-d + -g) := by rw [← add_assoc]
        _ = (a + c + f + -e) + (-d + -g) := by
            rw [add_assoc a (-e) (c + f), add_comm (-e) (c + f),
              ← add_assoc a (c + f) (-e), ← add_assoc a c f]
    rw [p1]
    calc (a + c + f + -e) + (-d + -g) + (d + -h + g + -i)
        = (a + c + f + -e) + (((-d + -g) + (d + g)) + (-h + -i)) := by
          have hdghi : d + -h + g + -i = (d + g) + (-h + -i) := by
            rw [add_assoc d (-h) g, add_comm (-h) g, ← add_assoc d g (-h),
              add_assoc (d + g) (-h) (-i)]
          rw [hdghi, add_assoc (a + c + f + -e), ← add_assoc (-d + -g) (d + g) (-h + -i)]
      _ = (a + c + f + -e) + (-h + -i) := by
          have hdg : (-d + -g) + (d + g) = 0 := by
            rw [ab_add4_comm (-d) (-g) d g, neg_add_cancel, neg_add_cancel, add_zero]
          rw [hdg, zero_add]
      _ = (a + c + f) + (-e + -h + -i) := by
          rw [add_assoc (a + c + f) (-e) (-h + -i), ← add_assoc (-e) (-h) (-i)]
  have hR :
      (a + -e + j + -h) + (c + -j + f + -i) =
      (a + c + f) + (-e + -h + -i) := by
    calc (a + -e + j + -h) + (c + -j + f + -i)
        = ((a + -e + -h) + j) + (-j + (c + f + -i)) := by
          have h1 : a + -e + j + -h = (a + -e + -h) + j := by
            rw [add_assoc (a + -e) j (-h), add_comm j (-h), ← add_assoc (a + -e) (-h) j]
          have h2 : c + -j + f + -i = -j + (c + f + -i) := by
            rw [add_comm c (-j), add_assoc (-j) c f, add_assoc (-j) (c + f) (-i)]
          rw [h1, h2]
      _ = (a + -e + -h) + (c + f + -i) := by
          rw [← add_assoc ((a + -e + -h) + j) (-j) (c + f + -i),
            add_assoc (a + -e + -h) j (-j), add_neg_cancel, add_zero]
      _ = ((a + (-e + -h)) + (c + f)) + -i := by
          rw [add_assoc a (-e) (-h), ← add_assoc (a + (-e + -h)) (c + f) (-i)]
      _ = (a + c + f) + (-e + -h + -i) := by
          rw [add_assoc a (-e + -h) (c + f), add_comm (-e + -h) (c + f),
            ← add_assoc a (c + f) (-e + -h), ← add_assoc a c f,
            add_assoc (a + c + f) (-e + -h) (-i)]
  rw [hL, hR]

private theorem coboundary3_is_cocycle {G A : Type} [Group G] [AddCommGroup A]
    (β : G → G → A) :
    ∃ α : Cocycle3 G A, α.fn = coboundary3Fn β := by
  refine ⟨{
    fn := coboundary3Fn β
    cocycle := fun x y z w => by
      unfold coboundary3Fn
      rw [mul_assoc x y z, mul_assoc y z w]
      exact ab_rearrange_coboundary
        (β z w) (β (y * z) w) (β y (z * w)) (β y z) (β (x * (y * z)) w)
        (β x (y * (z * w))) (β x (y * z)) (β (x * y) z) (β x y) (β (x * y) (z * w))
  }, rfl⟩

private theorem cohom3_refl {G A : Type} [Group G] [AddCommGroup A] (α : Cocycle3 G A) :
    Cohomologous3 α α :=
  ⟨fun _ _ => 0, fun x y z => by
    unfold coboundary3Fn
    simp only [sub_eq_add_neg, add_neg_cancel, add_zero]⟩

private theorem cohom3_symm {G A : Type} [Group G] [AddCommGroup A]
    (α₁ α₂ : Cocycle3 G A) (h : Cohomologous3 α₁ α₂) : Cohomologous3 α₂ α₁ := by
  rcases h with ⟨β, hβ⟩
  refine ⟨fun x y => -β x y, fun x y z => ?_⟩
  have h1 := congrArg (fun a => -a) (hβ x y z)
  have hL : -(α₁.fn x y z - α₂.fn x y z) = α₂.fn x y z - α₁.fn x y z := by
    rw [sub_eq_add_neg, ab_neg_add, ab_neg_neg, add_comm, ← sub_eq_add_neg]
  have hR : -coboundary3Fn β x y z = coboundary3Fn (fun a b => -β a b) x y z := by
    unfold coboundary3Fn
    simp only [sub_eq_add_neg, ab_neg_add, ab_neg_neg]
  rw [hL, hR] at h1
  exact h1

private theorem cohom3_trans {G A : Type} [Group G] [AddCommGroup A]
    (α₁ α₂ α₃ : Cocycle3 G A)
    (h12 : Cohomologous3 α₁ α₂) (h23 : Cohomologous3 α₂ α₃) :
    Cohomologous3 α₁ α₃ := by
  rcases h12 with ⟨β₁, hβ₁⟩
  rcases h23 with ⟨β₂, hβ₂⟩
  refine ⟨fun x y => β₁ x y + β₂ x y, fun x y z => ?_⟩
  have hsum := congrArg₂ (· + ·) (hβ₁ x y z) (hβ₂ x y z)
  have hL : (α₁.fn x y z - α₂.fn x y z) + (α₂.fn x y z - α₃.fn x y z) =
      α₁.fn x y z - α₃.fn x y z := by
    simp only [sub_eq_add_neg]
    exact ab_add_cancel_pair (α₁.fn x y z) (α₂.fn x y z) (-α₃.fn x y z)
  have hR : coboundary3Fn β₁ x y z + coboundary3Fn β₂ x y z =
      coboundary3Fn (fun a b => β₁ a b + β₂ a b) x y z := by
    unfold coboundary3Fn
    simp only [sub_eq_add_neg, ab_neg_add]
    calc (β₁ y z + -β₁ (x * y) z + β₁ x (y * z) + -β₁ x y) +
          (β₂ y z + -β₂ (x * y) z + β₂ x (y * z) + -β₂ x y)
        = ((β₁ y z + -β₁ (x * y) z) + (β₁ x (y * z) + -β₁ x y)) +
          ((β₂ y z + -β₂ (x * y) z) + (β₂ x (y * z) + -β₂ x y)) := by
          rw [add_assoc (β₁ y z + -β₁ (x * y) z), add_assoc (β₂ y z + -β₂ (x * y) z)]
      _ = ((β₁ y z + -β₁ (x * y) z) + (β₂ y z + -β₂ (x * y) z)) +
          ((β₁ x (y * z) + -β₁ x y) + (β₂ x (y * z) + -β₂ x y)) := ab_add4_comm _ _ _ _
      _ = (β₁ y z + β₂ y z + (-β₁ (x * y) z + -β₂ (x * y) z)) +
          (β₁ x (y * z) + β₂ x (y * z) + (-β₁ x y + -β₂ x y)) := by
          rw [ab_add4_comm (β₁ y z) (-β₁ (x * y) z), ab_add4_comm (β₁ x (y * z)) (-β₁ x y)]
      _ = β₁ y z + β₂ y z + (-β₁ (x * y) z + -β₂ (x * y) z) +
          (β₁ x (y * z) + β₂ x (y * z)) + (-β₁ x y + -β₂ x y) := by
          rw [← add_assoc]
  rw [hL, hR] at hsum
  exact hsum

private theorem pullback3_cohom {H G A : Type} [Group H] [Group G] [AddCommGroup A]
    (f : GrpHom H G) (α₁ α₂ : Cocycle3 G A) (h : Cohomologous3 α₁ α₂) :
    Cohomologous3 (pullback3 f α₁) (pullback3 f α₂) := by
  rcases h with ⟨β, hβ⟩
  refine ⟨fun x y => β (f.toFun x) (f.toFun y), fun x y z => ?_⟩
  change α₁.fn (f.toFun x) (f.toFun y) (f.toFun z) -
      α₂.fn (f.toFun x) (f.toFun y) (f.toFun z) =
    coboundary3Fn (fun a b => β (f.toFun a) (f.toFun b)) x y z
  unfold coboundary3Fn
  dsimp only
  rw [f.map_mul x y, f.map_mul y z]
  exact hβ (f.toFun x) (f.toFun y) (f.toFun z)

private theorem ab_eq_sub_of_add {A : Type} [AddCommGroup A] {a b c : A} (h : a + b = c) :
    a = c + -b := by
  rw [← h, add_assoc, add_neg_cancel, add_zero]

private theorem ab_prism_cancel {A : Type} [AddCommGroup A]
    (αx α' t1 t2 t3 u1 u2 u3 v1 v2 v3 w1 w2 w3 p1 p2 p3 : A)
    (h1 : αx + t2 + t3 = p1 + t1)
    (h2 : u1 + p2 + u3 = p1 + u2)
    (h3 : v1 + p2 + v3 = v2 + p3)
    (h4 : w1 + w3 + α' = w2 + p3) :
    α' - αx =
      -(u1 - v1 + w1) - -(t2 - v2 + w2) + -(t1 - u2 + w3) - -(t3 - u3 + v3) := by
  have hp1 : p1 = αx + (t2 + (-t1 + t3)) := by
    have h := ab_eq_sub_of_add h1.symm
    rw [h, add_assoc αx t2 t3, add_assoc αx (t2 + t3) (-t1), add_assoc t2 t3 (-t1),
      add_comm t3 (-t1)]
  have hp2 : p2 = p1 + (-u1 + (u2 + -u3)) := by
    have h : p2 + (u1 + u3) = p1 + u2 := by
      rw [← h2, add_comm u1 p2, add_assoc p2 u1 u3]
    have h' := ab_eq_sub_of_add h
    rw [h', ab_neg_add, add_assoc p1 u2 (-u1 + -u3), add_comm u2 (-u1 + -u3),
      add_assoc (-u1) (-u3) u2, add_comm (-u3) u2]
  have hp3 : p3 = p2 + (v1 + (-v2 + v3)) := by
    have h : p3 + v2 = p2 + (v1 + v3) := by
      rw [add_comm p3 v2, ← h3, add_comm v1 p2, add_assoc p2 v1 v3]
    have h' := ab_eq_sub_of_add h
    rw [h', add_assoc p2 (v1 + v3) (-v2), add_assoc v1 v3 (-v2), add_comm v3 (-v2)]
  have hα' : α' = p3 + (-w1 + (w2 + -w3)) := by
    have h : α' + (w1 + w3) = p3 + w2 := by
      rw [add_comm α' (w1 + w3), h4, add_comm w2 p3]
    have h' := ab_eq_sub_of_add h
    rw [h', ab_neg_add, add_assoc p3 w2 (-w1 + -w3), add_comm w2 (-w1 + -w3),
      add_assoc (-w1) (-w3) w2, add_comm (-w3) w2]
  have hdiff : α' - αx =
      ((t2 + (-t1 + t3)) + (-u1 + (u2 + -u3))) +
      ((v1 + (-v2 + v3)) + (-w1 + (w2 + -w3))) := by
    rw [hα', hp3, hp2, hp1, sub_eq_add_neg]
    calc αx + (t2 + (-t1 + t3)) + (-u1 + (u2 + -u3)) + (v1 + (-v2 + v3)) +
          (-w1 + (w2 + -w3)) + -αx
        = αx + (((t2 + (-t1 + t3)) + (-u1 + (u2 + -u3))) +
          ((v1 + (-v2 + v3)) + (-w1 + (w2 + -w3)))) + -αx := by
          rw [add_assoc αx (t2 + (-t1 + t3)) (-u1 + (u2 + -u3)),
            add_assoc αx ((t2 + (-t1 + t3)) + (-u1 + (u2 + -u3))) (v1 + (-v2 + v3)),
            add_assoc αx (((t2 + (-t1 + t3)) + (-u1 + (u2 + -u3))) + (v1 + (-v2 + v3))) (-w1 + (w2 + -w3)),
            add_assoc ((t2 + (-t1 + t3)) + (-u1 + (u2 + -u3))) (v1 + (-v2 + v3)) (-w1 + (w2 + -w3))]
      _ = ((t2 + (-t1 + t3)) + (-u1 + (u2 + -u3))) +
          ((v1 + (-v2 + v3)) + (-w1 + (w2 + -w3))) := by
          rw [add_comm αx, add_assoc, add_neg_cancel, add_zero]
  rw [hdiff]
  have htu : (t2 + (-t1 + t3)) + (-u1 + (u2 + -u3)) =
      (-u1 + t2) + ((-t1 + u2) + (t3 + -u3)) := by
    rw [ab_add4_comm t2 (-t1 + t3) (-u1) (u2 + -u3), add_comm t2 (-u1),
      ab_add4_comm (-t1) t3 u2 (-u3)]
  have hvw : (v1 + (-v2 + v3)) + (-w1 + (w2 + -w3)) =
      ((v1 + -w1) + (-v2 + w2)) + (-w3 + v3) := by
    rw [ab_add4_comm v1 (-v2 + v3) (-w1) (w2 + -w3),
      ab_add4_comm (-v2) v3 w2 (-w3), add_comm v3 (-w3), ← add_assoc (v1 + -w1)]
  rw [htu, hvw, ab_add4_comm]
  have hL1 : (-u1 + t2) + ((v1 + -w1) + (-v2 + w2)) =
      ((-u1 + v1) + -w1) + ((t2 + -v2) + w2) := by
    rw [ab_add4_comm, ← add_assoc (-u1) v1 (-w1), ← add_assoc t2 (-v2) w2]
  have hL2 : ((-t1 + u2) + (t3 + -u3)) + (-w3 + v3) =
      ((-t1 + u2) + -w3) + ((t3 + -u3) + v3) := ab_add4_comm _ _ _ _
  rw [hL1, hL2]
  simp only [sub_eq_add_neg, ab_neg_add, ab_neg_neg, add_assoc]

private theorem innerAut_cohom {G A : Type} [Group G] [AddCommGroup A]
    (α : Cocycle3 G A) (c : G) :
    Cohomologous3 (pullback3 (innerAut c) α) α := by
  let conj : G → G := fun x => c * x * c⁻¹
  have hconj_mul : ∀ x y : G, conj x * conj y = conj (x * y) := fun x y =>
    ((innerAut c).map_mul x y).symm
  have hconj_c : ∀ x : G, conj x * c = c * x := by
    intro x
    change c * x * c⁻¹ * c = c * x
    rw [mul_assoc (c * x) c⁻¹ c, inv_mul_cancel, mul_one]
  refine ⟨fun x y => -(α.fn c x y - α.fn (conj x) c y + α.fn (conj x) (conj y) c), ?_⟩
  intro x y z
  change α.fn (conj x) (conj y) (conj z) - α.fn x y z =
    coboundary3Fn (fun a b => -(α.fn c a b - α.fn (conj a) c b + α.fn (conj a) (conj b) c)) x y z
  unfold coboundary3Fn
  have h1 := α.cocycle c x y z
  have h2 := α.cocycle (conj x) c y z
  have h3 := α.cocycle (conj x) (conj y) c z
  have h4 := α.cocycle (conj x) (conj y) (conj z) c
  rw [hconj_c x] at h2
  rw [hconj_mul x y, hconj_c y] at h3
  rw [hconj_mul x y, hconj_mul y z, hconj_c z] at h4
  exact ab_prism_cancel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

private theorem semidirect_conj_iso {K : Type} [Group K] (φ₁ φ₂ : InvolAut K)
    (h : ∃ (ψ ψinv : GrpHom K K),
      (∀ k, ψinv.toFun (ψ.toFun k) = k) ∧
      (∀ k, ψ.toFun (ψinv.toFun k) = k) ∧
      (∀ k, φ₂.toHom.toFun k = ψ.toFun (φ₁.toHom.toFun (ψinv.toFun k)))) :
    ∃ (F : SemiDirectZ2 K φ₂ → SemiDirectZ2 K φ₁)
      (G : SemiDirectZ2 K φ₁ → SemiDirectZ2 K φ₂),
      (∀ p, G (F p) = p) ∧ (∀ q, F (G q) = q) ∧
      (∀ p q, F (semiMul p q) = semiMul (F p) (F q)) := by
  rcases h with ⟨ψ, ψinv, hinvL, hinvR, hconj⟩
  refine ⟨fun p => ⟨ψinv.toFun p.fst, p.snd⟩, fun q => ⟨ψ.toFun q.fst, q.snd⟩, ?_, ?_, ?_⟩
  · rintro ⟨k, b⟩; exact congrArg (fun x => SemiDirectZ2.mk x b) (hinvR k)
  · rintro ⟨k, b⟩; exact congrArg (fun x => SemiDirectZ2.mk x b) (hinvL k)
  · rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
    cases b₁ with
    | false =>
      change SemiDirectZ2.mk (ψinv.toFun (k₁ * k₂)) (xor false b₂) =
        SemiDirectZ2.mk (ψinv.toFun k₁ * ψinv.toFun k₂) (xor false b₂)
      rw [ψinv.map_mul]
    | true =>
      change SemiDirectZ2.mk (ψinv.toFun (k₁ * φ₂.toHom.toFun k₂)) (xor true b₂) =
        SemiDirectZ2.mk (ψinv.toFun k₁ * φ₁.toHom.toFun (ψinv.toFun k₂)) (xor true b₂)
      rw [ψinv.map_mul, hconj k₂, hinvL]

private theorem semidirect_inner_iso {K : Type} [Group K] (φ₁ φ₂ : InvolAut K)
    (h : ∃ c : K, c * φ₁.toHom.toFun c = 1 ∧
      ∀ k, φ₂.toHom.toFun k = c * φ₁.toHom.toFun k * c⁻¹) :
    ∃ (F : SemiDirectZ2 K φ₂ → SemiDirectZ2 K φ₁)
      (G : SemiDirectZ2 K φ₁ → SemiDirectZ2 K φ₂),
      (∀ p, G (F p) = p) ∧ (∀ q, F (G q) = q) ∧
      (∀ k, F ⟨k, false⟩ = ⟨k, false⟩) ∧
      (∀ p q, F (semiMul p q) = semiMul (F p) (F q)) := by
  rcases h with ⟨c, hcc, hphi⟩
  have hphi_c : φ₁.toHom.toFun c = c⁻¹ := by
    apply mul_left_cancel (a := c)
    rw [hcc, mul_inv_cancel]
  let F : SemiDirectZ2 K φ₂ → SemiDirectZ2 K φ₁
    | ⟨k, false⟩ => ⟨k, false⟩
    | ⟨k, true⟩ => ⟨k * c, true⟩
  let G : SemiDirectZ2 K φ₁ → SemiDirectZ2 K φ₂
    | ⟨k, false⟩ => ⟨k, false⟩
    | ⟨k, true⟩ => ⟨k * c⁻¹, true⟩
  refine ⟨F, G, ?_, ?_, fun _ => rfl, ?_⟩
  · rintro ⟨k, b⟩
    cases b with
    | false => rfl
    | true =>
      change SemiDirectZ2.mk (k * c * c⁻¹) true = ⟨k, true⟩
      rw [mul_assoc, mul_inv_cancel, mul_one]
  · rintro ⟨k, b⟩
    cases b with
    | false => rfl
    | true =>
      change SemiDirectZ2.mk (k * c⁻¹ * c) true = ⟨k, true⟩
      rw [mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
    cases b₁ <;> cases b₂
    · rfl
    · change SemiDirectZ2.mk (k₁ * k₂ * c) true = SemiDirectZ2.mk (k₁ * (k₂ * c)) true
      rw [mul_assoc]
    · change SemiDirectZ2.mk (k₁ * φ₂.toHom.toFun k₂ * c) true =
        SemiDirectZ2.mk (k₁ * c * φ₁.toHom.toFun k₂) true
      rw [hphi k₂, mul_assoc k₁, mul_assoc (c * φ₁.toHom.toFun k₂) c⁻¹ c,
        inv_mul_cancel, mul_one, mul_assoc]
    · change SemiDirectZ2.mk (k₁ * φ₂.toHom.toFun k₂) false =
        SemiDirectZ2.mk (k₁ * c * φ₁.toHom.toFun (k₂ * c)) false
      rw [hphi k₂, φ₁.toHom.map_mul, hphi_c, mul_assoc k₁ c, mul_assoc c (φ₁.toHom.toFun k₂) c⁻¹]

private theorem z12_nsmul_add (m n : ℕ) (x : Z12) : (m + n) • x = m • x + n • x := by
  induction n with
  | zero =>
    rw [Nat.add_zero, AddMonoid.nsmul_zero, add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, AddMonoid.nsmul_succ, AddMonoid.nsmul_succ, ih, add_assoc]

private theorem z12_12_mul_smul (q : ℕ) (x : Z12) : (12 * q) • x = 0 := by
  have h12 : (12 : ℕ) • x = 0 := by cases x <;> rfl
  induction q with
  | zero => exact AddMonoid.nsmul_zero x
  | succ k ih =>
    rw [Nat.mul_succ, z12_nsmul_add, ih, h12, zero_add]

private theorem z12_1288_smul (x : Z12) : (1288 : ℕ) • x = (4 : ℕ) • x := by
  have h : (1288 : ℕ) = 12 * 107 + 4 := rfl
  rw [h, z12_nsmul_add, z12_12_mul_smul, zero_add]

private theorem transfer_res_bound :
    244823040 = 1288 * 190080 ∧
    ∀ (B : Type) [AddCommGroup B] (res : Z12 → B) (cor : B → Z12),
      (∀ x y, res (x + y) = res x + res y) →
      (∀ u v, cor (u + v) = cor u + cor v) →
      (∀ x : Z12, cor (res x) = (1288 : ℕ) • x) →
      (∀ x : Z12, res x = 0 → (4 : ℕ) • x = 0) ∧
      (∀ x y : Z12, (3 : ℕ) • x = 0 → (3 : ℕ) • y = 0 → res x = res y → x = y) := by
  refine ⟨rfl, ?_⟩
  intro B _ res cor _ hcor hcr
  have hcor0 : cor 0 = 0 := by
    have h1 : cor 0 + 0 = cor 0 + cor 0 := by
      rw [add_zero, ← hcor 0 0, zero_add]
    exact (add_left_cancel h1).symm
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [← z12_1288_smul x, ← hcr x, hx, hcor0]
  · intro x y hx hy hxy
    have h4 : (4 : ℕ) • x = (4 : ℕ) • y := by
      rw [← z12_1288_smul x, ← z12_1288_smul y, ← hcr x, ← hcr y, hxy]
    have hx4 : (4 : ℕ) • x = x := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, AddMonoid.nsmul_succ, hx, zero_add]
    have hy4 : (4 : ℕ) • y = y := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, AddMonoid.nsmul_succ, hy, zero_add]
    rw [hx4, hy4] at h4
    exact h4

end OMA.S_mo_227033

theorem OMA.solution : type_of% @OMA.S_mo_227033.main := by
  refine ⟨?_, ?_, ?_, OMA.S_mo_227033.transfer_res_bound⟩
  · intro G A _ _
    exact ⟨OMA.S_mo_227033.coboundary3_is_cocycle,
      OMA.S_mo_227033.cohom3_refl,
      OMA.S_mo_227033.cohom3_symm,
      OMA.S_mo_227033.cohom3_trans,
      fun H _ f α₁ α₂ h => OMA.S_mo_227033.pullback3_cohom f α₁ α₂ h,
      fun _ _ _ _ _ _ _ => rfl⟩
  · intro G A _ _ α c
    refine ⟨OMA.S_mo_227033.innerAut_cohom α c, ?_⟩
    intro H _ j₁ j₂ hj
    have hpb := OMA.S_mo_227033.pullback3_cohom j₁
      (OMA.S_mo_227033.pullback3 (OMA.S_mo_227033.innerAut c) α) α
      (OMA.S_mo_227033.innerAut_cohom α c)
    rcases hpb with ⟨β, hβ⟩
    refine ⟨β, fun x y z => ?_⟩
    change α.fn (j₂.toFun x) (j₂.toFun y) (j₂.toFun z) -
        α.fn (j₁.toFun x) (j₁.toFun y) (j₁.toFun z) =
      OMA.S_mo_227033.coboundary3Fn β x y z
    rw [hj x, hj y, hj z]
    exact hβ x y z
  · intro K _ φ₁ φ₂
    exact ⟨OMA.S_mo_227033.semidirect_conj_iso φ₁ φ₂,
      OMA.S_mo_227033.semidirect_inner_iso φ₁ φ₂⟩
