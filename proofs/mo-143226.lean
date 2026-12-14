import OMAStatements.S_mo_143226

/-!
# Proof for mo-143226: Homotopy Equivalence and Isomorphism of Curved A_∞ / DG-Algebras

Constructive (zero `Classical.choice`) proof of all five parts of `OMA.S_mo_143226.main`.
-/

namespace OMA.S_mo_143226.Proof

open OMA.S_mo_143226

/-! ## Part 0: Abelian group and additive-map arithmetic -/

private theorem ab_add_zero (G : AbGrp) (a : G.carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_right_neg (G : AbGrp) (a : G.carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_add_left_cancel (G : AbGrp) {a b c : G.carrier}
    (h : G.add a b = G.add a c) : b = c := by
  calc b = G.add G.zero b := (G.zero_add b).symm
    _ = G.add (G.add (G.neg a) a) b := by rw [G.add_left_neg]
    _ = G.add (G.neg a) (G.add a b) := G.add_assoc _ _ _
    _ = G.add (G.neg a) (G.add a c) := by rw [h]
    _ = G.add (G.add (G.neg a) a) c := (G.add_assoc _ _ _).symm
    _ = G.add G.zero c := by rw [G.add_left_neg]
    _ = c := G.zero_add c

private theorem ab_neg_unique (G : AbGrp) {a b : G.carrier}
    (h : G.add a b = G.zero) : b = G.neg a := by
  apply ab_add_left_cancel G (a := a)
  rw [h, ab_add_right_neg]

private theorem ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero :=
  (ab_neg_unique G (G.zero_add G.zero)).symm

private theorem ab_neg_neg (G : AbGrp) (a : G.carrier) : G.neg (G.neg a) = a :=
  (ab_neg_unique G (G.add_left_neg a)).symm

private theorem ab_neg_add (G : AbGrp) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have : Std.Associative G.add := ⟨G.add_assoc⟩
  have : Std.Commutative G.add := ⟨G.add_comm⟩
  symm
  apply ab_neg_unique G
  calc G.add (G.add a b) (G.add (G.neg a) (G.neg b))
      = G.add (G.add a (G.neg a)) (G.add b (G.neg b)) := by ac_rfl
    _ = G.zero := by rw [ab_add_right_neg, ab_add_right_neg, G.zero_add]

private theorem ab_sub_self (G : AbGrp) (a : G.carrier) : G.sub a a = G.zero :=
  ab_add_right_neg G a

private theorem ab_sub_zero (G : AbGrp) (a : G.carrier) : G.sub a G.zero = a := by
  dsimp only [AbGrp.sub]
  rw [ab_neg_zero, ab_add_zero]

private theorem add_map_zero {G H : AbGrp} (f : G.carrier → H.carrier)
    (hf : ∀ a b, f (G.add a b) = H.add (f a) (f b)) : f G.zero = H.zero := by
  apply ab_add_left_cancel H (a := f G.zero)
  rw [← hf, G.zero_add, ab_add_zero]

private theorem add_map_neg {G H : AbGrp} (f : G.carrier → H.carrier)
    (hf : ∀ a b, f (G.add a b) = H.add (f a) (f b)) (a : G.carrier) :
    f (G.neg a) = H.neg (f a) := by
  apply ab_neg_unique H
  rw [← hf, ab_add_right_neg, add_map_zero f hf]

private theorem add_map_sub {G H : AbGrp} (f : G.carrier → H.carrier)
    (hf : ∀ a b, f (G.add a b) = H.add (f a) (f b)) (a b : G.carrier) :
    f (G.sub a b) = H.sub (f a) (f b) := by
  dsimp only [AbGrp.sub]
  rw [hf, add_map_neg f hf]

private theorem ab_add_cancel_pair (G : AbGrp) (a b : G.carrier) :
    G.add (G.add a b) (G.neg b) = a := by
  rw [G.add_assoc, ab_add_right_neg, ab_add_zero]

/-! ## Part 1: Category of curved morphisms -/

private def idMor (A : CurvedDGA) : CurvedMor A A where
  f₀ := id
  f₁ := id
  c := A.A₁.zero
  f₀_add _ _ := rfl
  f₁_add _ _ := rfl
  map_mul₀₀ _ _ := rfl
  map_mul₀₁ _ _ := rfl
  map_mul₁₀ _ _ := rfl
  map_mul₁₁ _ _ := rfl
  compat_d₀ a := by
    have h1 : A.mul₁₀ A.A₁.zero a = A.A₁.zero :=
      add_map_zero (fun x => A.mul₁₀ x a) (fun x y => A.mul₁₀_add_l x y a)
    have h2 : A.mul₀₁ a A.A₁.zero = A.A₁.zero :=
      add_map_zero (fun y => A.mul₀₁ a y) (fun x y => A.mul₀₁_add_r a x y)
    dsimp only [id]
    rw [h1, h2, ab_sub_self, ab_add_zero]
  compat_d₁ x := by
    have h1 : A.mul₁₁ A.A₁.zero x = A.A₀.zero :=
      add_map_zero (fun y => A.mul₁₁ y x) (fun u v => A.mul₁₁_add_l u v x)
    have h2 : A.mul₁₁ x A.A₁.zero = A.A₀.zero :=
      add_map_zero (fun y => A.mul₁₁ x y) (fun u v => A.mul₁₁_add_r x u v)
    dsimp only [id]
    rw [h1, h2, A.A₀.zero_add, ab_add_zero]
  compat_m₀ := by
    have hd : A.d₁ A.A₁.zero = A.A₀.zero := add_map_zero A.d₁ A.d₁_add
    have hm : A.mul₁₁ A.A₁.zero A.A₁.zero = A.A₀.zero :=
      add_map_zero (fun y => A.mul₁₁ y A.A₁.zero) (fun u v => A.mul₁₁_add_l u v A.A₁.zero)
    dsimp only [id]
    rw [hd, hm, ab_add_zero, ab_add_zero]

private def compMor {A B C : CurvedDGA} (g : CurvedMor B C) (f : CurvedMor A B) :
    CurvedMor A C where
  f₀ a := g.f₀ (f.f₀ a)
  f₁ x := g.f₁ (f.f₁ x)
  c := C.A₁.add g.c (g.f₁ f.c)
  f₀_add a b := by rw [f.f₀_add, g.f₀_add]
  f₁_add x y := by rw [f.f₁_add, g.f₁_add]
  map_mul₀₀ a b := by rw [f.map_mul₀₀, g.map_mul₀₀]
  map_mul₀₁ a y := by rw [f.map_mul₀₁, g.map_mul₀₁]
  map_mul₁₀ x b := by rw [f.map_mul₁₀, g.map_mul₁₀]
  map_mul₁₁ x y := by rw [f.map_mul₁₁, g.map_mul₁₁]
  compat_d₀ a := by
    have : Std.Associative C.A₁.add := ⟨C.A₁.add_assoc⟩
    have : Std.Commutative C.A₁.add := ⟨C.A₁.add_comm⟩
    rw [f.compat_d₀, g.f₁_add, g.compat_d₀, add_map_sub g.f₁ g.f₁_add,
        g.map_mul₁₀, g.map_mul₀₁]
    dsimp only [AbGrp.sub]
    rw [C.mul₁₀_add_l, C.mul₀₁_add_r, ab_neg_add]
    ac_rfl
  compat_d₁ x := by
    have : Std.Associative C.A₀.add := ⟨C.A₀.add_assoc⟩
    have : Std.Commutative C.A₀.add := ⟨C.A₀.add_comm⟩
    rw [f.compat_d₁, g.f₀_add, g.compat_d₁, g.f₀_add, g.map_mul₁₁, g.map_mul₁₁]
    rw [C.mul₁₁_add_l, C.mul₁₁_add_r]
    ac_rfl
  compat_m₀ := by
    have : Std.Associative C.A₀.add := ⟨C.A₀.add_assoc⟩
    have : Std.Commutative C.A₀.add := ⟨C.A₀.add_comm⟩
    rw [f.compat_m₀, g.f₀_add, g.f₀_add, g.compat_m₀, g.compat_d₁, g.map_mul₁₁]
    rw [C.d₁_add, C.mul₁₁_add_l, C.mul₁₁_add_r, C.mul₁₁_add_r]
    ac_rfl

private theorem curvedMor_ext {A B : CurvedDGA} {f g : CurvedMor A B}
    (h₀ : ∀ a, f.f₀ a = g.f₀ a) (h₁ : ∀ x, f.f₁ x = g.f₁ x) (hc : f.c = g.c) :
    f = g := by
  cases f
  cases g
  congr
  · funext a; exact h₀ a
  · funext x; exact h₁ x

private theorem comp_id_left (A B : CurvedDGA) (f : CurvedMor A B) :
    compMor (idMor B) f = f := by
  exact curvedMor_ext (fun _ => rfl) (fun _ => rfl) (B.A₁.zero_add f.c)

private theorem comp_id_right (A B : CurvedDGA) (f : CurvedMor A B) :
    compMor f (idMor A) = f := by
  apply curvedMor_ext
  · intro _; rfl
  · intro _; rfl
  · change B.A₁.add f.c (f.f₁ A.A₁.zero) = f.c
    rw [add_map_zero f.f₁ f.f₁_add, ab_add_zero]

private theorem comp_assoc (A B C D : CurvedDGA)
    (h : CurvedMor C D) (g : CurvedMor B C) (f : CurvedMor A B) :
    compMor (compMor h g) f = compMor h (compMor g f) := by
  apply curvedMor_ext
  · intro _; rfl
  · intro _; rfl
  · change D.A₁.add (D.A₁.add h.c (h.f₁ g.c)) (h.f₁ (g.f₁ f.c)) =
      D.A₁.add h.c (h.f₁ (C.A₁.add g.c (g.f₁ f.c)))
    rw [h.f₁_add, D.A₁.add_assoc]

/-! ## Part 2: Characterization of curved isomorphisms -/

private theorem isCurvedIso_iff (A B : CurvedDGA) (f : CurvedMor A B) :
    IsCurvedIso f (idMor A) (idMor B) compMor compMor ↔
      (∃ g₀ : B.A₀.carrier → A.A₀.carrier, (∀ a, g₀ (f.f₀ a) = a) ∧ (∀ b, f.f₀ (g₀ b) = b)) ∧
      (∃ g₁ : B.A₁.carrier → A.A₁.carrier, (∀ x, g₁ (f.f₁ x) = x) ∧ (∀ y, f.f₁ (g₁ y) = y)) := by
  constructor
  · rintro ⟨g, hgf, hfg⟩
    refine ⟨⟨g.f₀, ?_, ?_⟩, ⟨g.f₁, ?_, ?_⟩⟩
    · intro a; exact congrArg (fun m : CurvedMor A A => m.f₀ a) hgf
    · intro b; exact congrArg (fun m : CurvedMor B B => m.f₀ b) hfg
    · intro x; exact congrArg (fun m : CurvedMor A A => m.f₁ x) hgf
    · intro y; exact congrArg (fun m : CurvedMor B B => m.f₁ y) hfg
  · rintro ⟨⟨g₀, hg₀f, hfg₀⟩, ⟨g₁, hg₁f, hfg₁⟩⟩
    have finj₀ : ∀ {a₁ a₂}, f.f₀ a₁ = f.f₀ a₂ → a₁ = a₂ := by
      intro a₁ a₂ h; rw [← hg₀f a₁, ← hg₀f a₂, h]
    have finj₁ : ∀ {x₁ x₂}, f.f₁ x₁ = f.f₁ x₂ → x₁ = x₂ := by
      intro x₁ x₂ h; rw [← hg₁f x₁, ← hg₁f x₂, h]
    have hg₀_add : ∀ b₁ b₂, g₀ (B.A₀.add b₁ b₂) = A.A₀.add (g₀ b₁) (g₀ b₂) := fun b₁ b₂ =>
      finj₀ (by rw [hfg₀, f.f₀_add, hfg₀, hfg₀])
    have hg₁_add : ∀ y₁ y₂, g₁ (B.A₁.add y₁ y₂) = A.A₁.add (g₁ y₁) (g₁ y₂) := fun y₁ y₂ =>
      finj₁ (by rw [hfg₁, f.f₁_add, hfg₁, hfg₁])
    let g : CurvedMor B A :=
      { f₀ := g₀
        f₁ := g₁
        c := A.A₁.neg (g₁ f.c)
        f₀_add := hg₀_add
        f₁_add := hg₁_add
        map_mul₀₀ := fun b₁ b₂ => finj₀ (by rw [hfg₀, f.map_mul₀₀, hfg₀, hfg₀])
        map_mul₀₁ := fun b y => finj₁ (by rw [hfg₁, f.map_mul₀₁, hfg₀, hfg₁])
        map_mul₁₀ := fun y b => finj₁ (by rw [hfg₁, f.map_mul₁₀, hfg₁, hfg₀])
        map_mul₁₁ := fun y₁ y₂ => finj₀ (by rw [hfg₀, f.map_mul₁₁, hfg₁, hfg₁])
        compat_d₀ := fun b => finj₁ (by
          have : Std.Associative B.A₁.add := ⟨B.A₁.add_assoc⟩
          have : Std.Commutative B.A₁.add := ⟨B.A₁.add_comm⟩
          rw [hfg₁, f.f₁_add, f.compat_d₀, hfg₀, add_map_sub f.f₁ f.f₁_add,
              f.map_mul₁₀, f.map_mul₀₁, hfg₀, add_map_neg f.f₁ f.f₁_add, hfg₁]
          have hml : B.mul₁₀ (B.A₁.neg f.c) b = B.A₁.neg (B.mul₁₀ f.c b) :=
            add_map_neg (fun z => B.mul₁₀ z b) (fun u v => B.mul₁₀_add_l u v b) f.c
          have hmr : B.mul₀₁ b (B.A₁.neg f.c) = B.A₁.neg (B.mul₀₁ b f.c) :=
            add_map_neg (fun z => B.mul₀₁ b z) (fun u v => B.mul₀₁_add_r b u v) f.c
          dsimp only [AbGrp.sub]
          rw [hml, hmr, ab_neg_neg]
          calc B.d₀ b
              = B.A₁.add (B.d₀ b) (B.A₁.add B.A₁.zero B.A₁.zero) := by
                rw [B.A₁.zero_add, ab_add_zero]
            _ = B.A₁.add (B.d₀ b)
                  (B.A₁.add (B.A₁.add (B.mul₁₀ f.c b) (B.A₁.neg (B.mul₁₀ f.c b)))
                            (B.A₁.add (B.A₁.neg (B.mul₀₁ b f.c)) (B.mul₀₁ b f.c))) := by
                rw [ab_add_right_neg, B.A₁.add_left_neg]
            _ = B.A₁.add (B.A₁.add (B.d₀ b) (B.A₁.add (B.mul₁₀ f.c b) (B.A₁.neg (B.mul₀₁ b f.c))))
                         (B.A₁.add (B.A₁.neg (B.mul₁₀ f.c b)) (B.mul₀₁ b f.c)) := by ac_rfl)
        compat_d₁ := fun y => finj₀ (by
          have : Std.Associative B.A₀.add := ⟨B.A₀.add_assoc⟩
          have : Std.Commutative B.A₀.add := ⟨B.A₀.add_comm⟩
          rw [hfg₀, f.f₀_add, f.compat_d₁, hfg₁, f.f₀_add,
              f.map_mul₁₁, f.map_mul₁₁, add_map_neg f.f₁ f.f₁_add, hfg₁, hfg₁]
          have hml : B.mul₁₁ (B.A₁.neg f.c) y = B.A₀.neg (B.mul₁₁ f.c y) :=
            add_map_neg (fun z => B.mul₁₁ z y) (fun u v => B.mul₁₁_add_l u v y) f.c
          have hmr : B.mul₁₁ y (B.A₁.neg f.c) = B.A₀.neg (B.mul₁₁ y f.c) :=
            add_map_neg (fun z => B.mul₁₁ y z) (fun u v => B.mul₁₁_add_r y u v) f.c
          rw [hml, hmr]
          calc B.d₁ y
              = B.A₀.add (B.d₁ y) (B.A₀.add B.A₀.zero B.A₀.zero) := by
                rw [B.A₀.zero_add, ab_add_zero]
            _ = B.A₀.add (B.d₁ y)
                  (B.A₀.add (B.A₀.add (B.mul₁₁ f.c y) (B.A₀.neg (B.mul₁₁ f.c y)))
                            (B.A₀.add (B.mul₁₁ y f.c) (B.A₀.neg (B.mul₁₁ y f.c)))) := by
                rw [ab_add_right_neg, ab_add_right_neg]
            _ = B.A₀.add (B.A₀.add (B.d₁ y) (B.A₀.add (B.mul₁₁ f.c y) (B.mul₁₁ y f.c)))
                         (B.A₀.add (B.A₀.neg (B.mul₁₁ f.c y)) (B.A₀.neg (B.mul₁₁ y f.c))) := by ac_rfl)
        compat_m₀ := finj₀ (by
          have : Std.Associative B.A₀.add := ⟨B.A₀.add_assoc⟩
          have : Std.Commutative B.A₀.add := ⟨B.A₀.add_comm⟩
          rw [hfg₀, f.f₀_add, f.f₀_add, f.compat_m₀, f.compat_d₁, f.map_mul₁₁,
              add_map_neg f.f₁ f.f₁_add, hfg₁]
          have hd : B.d₁ (B.A₁.neg f.c) = B.A₀.neg (B.d₁ f.c) :=
            add_map_neg B.d₁ B.d₁_add f.c
          have hml : B.mul₁₁ (B.A₁.neg f.c) f.c = B.A₀.neg (B.mul₁₁ f.c f.c) :=
            add_map_neg (fun z => B.mul₁₁ z f.c) (fun u v => B.mul₁₁_add_l u v f.c) f.c
          have hmr : B.mul₁₁ f.c (B.A₁.neg f.c) = B.A₀.neg (B.mul₁₁ f.c f.c) :=
            add_map_neg (fun z => B.mul₁₁ f.c z) (fun u v => B.mul₁₁_add_r f.c u v) f.c
          have hmm : B.mul₁₁ (B.A₁.neg f.c) (B.A₁.neg f.c) = B.mul₁₁ f.c f.c := by
            rw [add_map_neg (fun z => B.mul₁₁ z (B.A₁.neg f.c)) (fun u v => B.mul₁₁_add_l u v _) f.c,
                hmr, ab_neg_neg]
          rw [hd, hml, hmr, hmm]
          calc B.m₀
              = B.A₀.add B.m₀ (B.A₀.add B.A₀.zero (B.A₀.add B.A₀.zero B.A₀.zero)) := by
                rw [B.A₀.zero_add, B.A₀.zero_add, ab_add_zero]
            _ = B.A₀.add B.m₀
                  (B.A₀.add (B.A₀.add (B.d₁ f.c) (B.A₀.neg (B.d₁ f.c)))
                            (B.A₀.add (B.A₀.add (B.mul₁₁ f.c f.c) (B.A₀.neg (B.mul₁₁ f.c f.c)))
                                      (B.A₀.add (B.mul₁₁ f.c f.c) (B.A₀.neg (B.mul₁₁ f.c f.c))))) := by
                rw [ab_add_right_neg, ab_add_right_neg]
            _ = B.A₀.add (B.A₀.add (B.A₀.add (B.A₀.add B.m₀ (B.d₁ f.c)) (B.mul₁₁ f.c f.c))
                                   (B.A₀.add (B.A₀.neg (B.d₁ f.c))
                                             (B.A₀.add (B.A₀.neg (B.mul₁₁ f.c f.c)) (B.A₀.neg (B.mul₁₁ f.c f.c)))))
                         (B.mul₁₁ f.c f.c) := by ac_rfl) }
    refine ⟨g, ?_, ?_⟩
    · apply curvedMor_ext hg₀f hg₁f
      change A.A₁.add (A.A₁.neg (g₁ f.c)) (g₁ f.c) = A.A₁.zero
      exact A.A₁.add_left_neg _
    · apply curvedMor_ext hfg₀ hfg₁
      change B.A₁.add f.c (f.f₁ (A.A₁.neg (g₁ f.c))) = B.A₁.zero
      rw [add_map_neg f.f₁ f.f₁_add, hfg₁, ab_add_right_neg]

/-! ## Part 3: Gauge twisting of curved DG-algebras -/

private def twistCDGA (A : CurvedDGA) (c : A.A₁.carrier) : CurvedDGA where
  A₀ := A.A₀
  A₁ := A.A₁
  m₀ := A.A₀.add (A.A₀.add A.m₀ (A.d₁ c)) (A.mul₁₁ c c)
  d₀ a := A.A₁.add (A.d₀ a) (A.A₁.sub (A.mul₁₀ c a) (A.mul₀₁ a c))
  d₁ x := A.A₀.add (A.d₁ x) (A.A₀.add (A.mul₁₁ c x) (A.mul₁₁ x c))
  mul₀₀ := A.mul₀₀
  mul₀₁ := A.mul₀₁
  mul₁₀ := A.mul₁₀
  mul₁₁ := A.mul₁₁
  d₀_add a b := by
    have : Std.Associative A.A₁.add := ⟨A.A₁.add_assoc⟩
    have : Std.Commutative A.A₁.add := ⟨A.A₁.add_comm⟩
    dsimp only [AbGrp.sub]
    rw [A.d₀_add, A.mul₁₀_add_r, A.mul₀₁_add_l, ab_neg_add]
    ac_rfl
  d₁_add x y := by
    have : Std.Associative A.A₀.add := ⟨A.A₀.add_assoc⟩
    have : Std.Commutative A.A₀.add := ⟨A.A₀.add_comm⟩
    rw [A.d₁_add, A.mul₁₁_add_r, A.mul₁₁_add_l]
    ac_rfl
  mul₀₀_add_l := A.mul₀₀_add_l
  mul₀₀_add_r := A.mul₀₀_add_r
  mul₀₁_add_l := A.mul₀₁_add_l
  mul₀₁_add_r := A.mul₀₁_add_r
  mul₁₀_add_l := A.mul₁₀_add_l
  mul₁₀_add_r := A.mul₁₀_add_r
  mul₁₁_add_l := A.mul₁₁_add_l
  mul₁₁_add_r := A.mul₁₁_add_r
  assoc₀₀₀ := A.assoc₀₀₀
  assoc₀₀₁ := A.assoc₀₀₁
  assoc₀₁₀ := A.assoc₀₁₀
  assoc₀₁₁ := A.assoc₀₁₁
  assoc₁₀₀ := A.assoc₁₀₀
  assoc₁₀₁ := A.assoc₁₀₁
  assoc₁₁₀ := A.assoc₁₁₀
  assoc₁₁₁ := A.assoc₁₁₁
  bianchi := by
    have : Std.Associative A.A₁.add := ⟨A.A₁.add_assoc⟩
    have : Std.Commutative A.A₁.add := ⟨A.A₁.add_comm⟩
    dsimp only [AbGrp.sub]
    rw [A.d₀_add, A.d₀_add, A.bianchi, A.sq₁, A.leib₁₁,
        A.mul₁₀_add_r, A.mul₁₀_add_r, A.mul₀₁_add_l, A.mul₀₁_add_l,
        ab_neg_add, ab_neg_add, A.assoc₁₁₁]
    dsimp only [AbGrp.sub]
    calc A.A₁.add
            (A.A₁.add (A.A₁.add A.A₁.zero (A.A₁.add (A.mul₀₁ A.m₀ c) (A.A₁.neg (A.mul₁₀ c A.m₀))))
                      (A.A₁.add (A.mul₀₁ (A.d₁ c) c) (A.A₁.neg (A.mul₁₀ c (A.d₁ c)))))
            (A.A₁.add (A.A₁.add (A.A₁.add (A.mul₁₀ c A.m₀) (A.mul₁₀ c (A.d₁ c))) (A.mul₁₀ c (A.mul₁₁ c c)))
                      (A.A₁.add (A.A₁.add (A.A₁.neg (A.mul₀₁ A.m₀ c)) (A.A₁.neg (A.mul₀₁ (A.d₁ c) c)))
                                (A.A₁.neg (A.mul₁₀ c (A.mul₁₁ c c)))))
        = A.A₁.add
            (A.A₁.add (A.A₁.add (A.mul₀₁ A.m₀ c) (A.A₁.neg (A.mul₀₁ A.m₀ c)))
                      (A.A₁.add (A.mul₁₀ c A.m₀) (A.A₁.neg (A.mul₁₀ c A.m₀))))
            (A.A₁.add (A.A₁.add (A.mul₀₁ (A.d₁ c) c) (A.A₁.neg (A.mul₀₁ (A.d₁ c) c)))
                      (A.A₁.add (A.A₁.add (A.mul₁₀ c (A.d₁ c)) (A.A₁.neg (A.mul₁₀ c (A.d₁ c))))
                                (A.A₁.add (A.mul₁₀ c (A.mul₁₁ c c)) (A.A₁.neg (A.mul₁₀ c (A.mul₁₁ c c)))))) := by
          rw [A.A₁.zero_add]; ac_rfl
      _ = A.A₁.zero := by
          rw [ab_add_right_neg, ab_add_right_neg, ab_add_right_neg, ab_add_right_neg,
              ab_add_right_neg, A.A₁.zero_add, A.A₁.zero_add, A.A₁.zero_add]
  sq₀ a := by
    have : Std.Associative A.A₀.add := ⟨A.A₀.add_assoc⟩
    have : Std.Commutative A.A₀.add := ⟨A.A₀.add_comm⟩
    dsimp only [AbGrp.sub]
    rw [A.d₁_add, A.d₁_add, add_map_neg A.d₁ A.d₁_add, A.sq₀, A.leib₁₀, A.leib₀₁,
        A.mul₁₁_add_r, A.mul₁₁_add_r, A.mul₁₁_add_l, A.mul₁₁_add_l,
        add_map_neg (fun y => A.mul₁₁ c y) (fun u v => A.mul₁₁_add_r c u v),
        add_map_neg (fun y => A.mul₁₁ y c) (fun u v => A.mul₁₁_add_l u v c),
        A.mul₀₀_add_l, A.mul₀₀_add_l, A.mul₀₀_add_r, A.mul₀₀_add_r,
        ab_neg_add, ab_neg_add, ab_neg_add]
    dsimp only [AbGrp.sub]
    rw [← A.assoc₁₁₀ c c a, A.assoc₁₀₁ c a c, A.assoc₀₁₁ a c c]
    calc A.A₀.add
            (A.A₀.add (A.A₀.add (A.mul₀₀ A.m₀ a) (A.A₀.neg (A.mul₀₀ a A.m₀)))
                      (A.A₀.add (A.A₀.add (A.mul₀₀ (A.d₁ c) a) (A.A₀.neg (A.mul₁₁ c (A.d₀ a))))
                                (A.A₀.add (A.A₀.neg (A.mul₁₁ (A.d₀ a) c)) (A.A₀.neg (A.mul₀₀ a (A.d₁ c))))))
            (A.A₀.add (A.A₀.add (A.mul₁₁ c (A.d₀ a))
                                (A.A₀.add (A.mul₀₀ (A.mul₁₁ c c) a) (A.A₀.neg (A.mul₁₁ c (A.mul₀₁ a c)))))
                      (A.A₀.add (A.mul₁₁ (A.d₀ a) c)
                                (A.A₀.add (A.mul₁₁ c (A.mul₀₁ a c)) (A.A₀.neg (A.mul₀₀ a (A.mul₁₁ c c))))))
        = A.A₀.add
            (A.A₀.add (A.A₀.add (A.A₀.add (A.mul₀₀ A.m₀ a) (A.mul₀₀ (A.d₁ c) a)) (A.mul₀₀ (A.mul₁₁ c c) a))
                      (A.A₀.add (A.A₀.add (A.A₀.neg (A.mul₀₀ a A.m₀)) (A.A₀.neg (A.mul₀₀ a (A.d₁ c))))
                                (A.A₀.neg (A.mul₀₀ a (A.mul₁₁ c c)))))
            (A.A₀.add (A.A₀.add (A.mul₁₁ c (A.d₀ a)) (A.A₀.neg (A.mul₁₁ c (A.d₀ a))))
                      (A.A₀.add (A.A₀.add (A.mul₁₁ (A.d₀ a) c) (A.A₀.neg (A.mul₁₁ (A.d₀ a) c)))
                                (A.A₀.add (A.mul₁₁ c (A.mul₀₁ a c)) (A.A₀.neg (A.mul₁₁ c (A.mul₀₁ a c)))))) := by ac_rfl
      _ = A.A₀.add (A.A₀.add (A.A₀.add (A.mul₀₀ A.m₀ a) (A.mul₀₀ (A.d₁ c) a)) (A.mul₀₀ (A.mul₁₁ c c) a))
                   (A.A₀.add (A.A₀.add (A.A₀.neg (A.mul₀₀ a A.m₀)) (A.A₀.neg (A.mul₀₀ a (A.d₁ c))))
                             (A.A₀.neg (A.mul₀₀ a (A.mul₁₁ c c)))) := by
          rw [ab_add_right_neg, ab_add_right_neg, ab_add_right_neg,
              A.A₀.zero_add, A.A₀.zero_add, ab_add_zero]
  sq₁ x := by
    have : Std.Associative A.A₁.add := ⟨A.A₁.add_assoc⟩
    have : Std.Commutative A.A₁.add := ⟨A.A₁.add_comm⟩
    dsimp only [AbGrp.sub]
    rw [A.d₀_add, A.d₀_add, A.sq₁, A.leib₁₁, A.leib₁₁,
        A.mul₁₀_add_r, A.mul₁₀_add_r, A.mul₀₁_add_l, A.mul₀₁_add_l,
        ab_neg_add, ab_neg_add,
        A.mul₀₁_add_l, A.mul₀₁_add_l, A.mul₁₀_add_r, A.mul₁₀_add_r,
        ab_neg_add, ab_neg_add]
    dsimp only [AbGrp.sub]
    rw [A.assoc₁₁₁ c x c, ← A.assoc₁₁₁ c c x, A.assoc₁₁₁ x c c]
    calc A.A₁.add
            (A.A₁.add (A.A₁.add (A.mul₀₁ A.m₀ x) (A.A₁.neg (A.mul₁₀ x A.m₀)))
                      (A.A₁.add (A.A₁.add (A.mul₀₁ (A.d₁ c) x) (A.A₁.neg (A.mul₁₀ c (A.d₁ x))))
                                (A.A₁.add (A.mul₀₁ (A.d₁ x) c) (A.A₁.neg (A.mul₁₀ x (A.d₁ c))))))
            (A.A₁.add (A.A₁.add (A.mul₁₀ c (A.d₁ x))
                                (A.A₁.add (A.mul₀₁ (A.mul₁₁ c c) x) (A.mul₁₀ c (A.mul₁₁ x c))))
                      (A.A₁.add (A.A₁.neg (A.mul₀₁ (A.d₁ x) c))
                                (A.A₁.add (A.A₁.neg (A.mul₁₀ c (A.mul₁₁ x c))) (A.A₁.neg (A.mul₁₀ x (A.mul₁₁ c c))))))
        = A.A₁.add
            (A.A₁.add (A.A₁.add (A.A₁.add (A.mul₀₁ A.m₀ x) (A.mul₀₁ (A.d₁ c) x)) (A.mul₀₁ (A.mul₁₁ c c) x))
                      (A.A₁.add (A.A₁.add (A.A₁.neg (A.mul₁₀ x A.m₀)) (A.A₁.neg (A.mul₁₀ x (A.d₁ c))))
                                (A.A₁.neg (A.mul₁₀ x (A.mul₁₁ c c)))))
            (A.A₁.add (A.A₁.add (A.mul₁₀ c (A.d₁ x)) (A.A₁.neg (A.mul₁₀ c (A.d₁ x))))
                      (A.A₁.add (A.A₁.add (A.mul₀₁ (A.d₁ x) c) (A.A₁.neg (A.mul₀₁ (A.d₁ x) c)))
                                (A.A₁.add (A.mul₁₀ c (A.mul₁₁ x c)) (A.A₁.neg (A.mul₁₀ c (A.mul₁₁ x c)))))) := by ac_rfl
      _ = A.A₁.add (A.A₁.add (A.A₁.add (A.mul₀₁ A.m₀ x) (A.mul₀₁ (A.d₁ c) x)) (A.mul₀₁ (A.mul₁₁ c c) x))
                   (A.A₁.add (A.A₁.add (A.A₁.neg (A.mul₁₀ x A.m₀)) (A.A₁.neg (A.mul₁₀ x (A.d₁ c))))
                             (A.A₁.neg (A.mul₁₀ x (A.mul₁₁ c c)))) := by
          rw [ab_add_right_neg, ab_add_right_neg, ab_add_right_neg,
              A.A₁.zero_add, A.A₁.zero_add, ab_add_zero]
  leib₀₀ a b := by
    have : Std.Associative A.A₁.add := ⟨A.A₁.add_assoc⟩
    have : Std.Commutative A.A₁.add := ⟨A.A₁.add_comm⟩
    dsimp only [AbGrp.sub]
    rw [A.leib₀₀, A.mul₁₀_add_l, A.mul₁₀_add_l, A.mul₀₁_add_r, A.mul₀₁_add_r,
        add_map_neg (fun y => A.mul₁₀ y b) (fun u v => A.mul₁₀_add_l u v b),
        add_map_neg (fun y => A.mul₀₁ a y) (fun u v => A.mul₀₁_add_r a u v),
        A.assoc₁₀₀ c a b, A.assoc₀₁₀ a c b, A.assoc₀₀₁ a b c]
    calc A.A₁.add (A.A₁.add (A.mul₁₀ (A.d₀ a) b) (A.mul₀₁ a (A.d₀ b)))
                  (A.A₁.add (A.mul₁₀ c (A.mul₀₀ a b)) (A.A₁.neg (A.mul₀₁ a (A.mul₀₁ b c))))
        = A.A₁.add
            (A.A₁.add (A.A₁.add (A.mul₁₀ (A.d₀ a) b) (A.mul₀₁ a (A.d₀ b)))
                      (A.A₁.add (A.mul₁₀ c (A.mul₀₀ a b)) (A.A₁.neg (A.mul₀₁ a (A.mul₀₁ b c)))))
            (A.A₁.add (A.mul₀₁ a (A.mul₁₀ c b)) (A.A₁.neg (A.mul₀₁ a (A.mul₁₀ c b)))) := by
          rw [ab_add_right_neg, ab_add_zero]
      _ = A.A₁.add
            (A.A₁.add (A.mul₁₀ (A.d₀ a) b)
                      (A.A₁.add (A.mul₁₀ c (A.mul₀₀ a b)) (A.A₁.neg (A.mul₀₁ a (A.mul₁₀ c b)))))
            (A.A₁.add (A.mul₀₁ a (A.d₀ b))
                      (A.A₁.add (A.mul₀₁ a (A.mul₁₀ c b)) (A.A₁.neg (A.mul₀₁ a (A.mul₀₁ b c))))) := by ac_rfl
  leib₀₁ a y := by
    have : Std.Associative A.A₀.add := ⟨A.A₀.add_assoc⟩
    have : Std.Commutative A.A₀.add := ⟨A.A₀.add_comm⟩
    dsimp only [AbGrp.sub]
    rw [A.leib₀₁, A.mul₁₁_add_l, A.mul₁₁_add_l, A.mul₀₀_add_r, A.mul₀₀_add_r,
        add_map_neg (fun z => A.mul₁₁ z y) (fun u v => A.mul₁₁_add_l u v y),
        A.assoc₁₀₁ c a y, A.assoc₀₁₁ a c y, A.assoc₀₁₁ a y c]
    calc A.A₀.add (A.A₀.add (A.mul₁₁ (A.d₀ a) y) (A.mul₀₀ a (A.d₁ y)))
                  (A.A₀.add (A.mul₁₁ c (A.mul₀₁ a y)) (A.mul₀₀ a (A.mul₁₁ y c)))
        = A.A₀.add
            (A.A₀.add (A.A₀.add (A.mul₁₁ (A.d₀ a) y) (A.mul₀₀ a (A.d₁ y)))
                      (A.A₀.add (A.mul₁₁ c (A.mul₀₁ a y)) (A.mul₀₀ a (A.mul₁₁ y c))))
            (A.A₀.add (A.mul₀₀ a (A.mul₁₁ c y)) (A.A₀.neg (A.mul₀₀ a (A.mul₁₁ c y)))) := by
          rw [ab_add_right_neg, ab_add_zero]
      _ = A.A₀.add
            (A.A₀.add (A.mul₁₁ (A.d₀ a) y)
                      (A.A₀.add (A.mul₁₁ c (A.mul₀₁ a y)) (A.A₀.neg (A.mul₀₀ a (A.mul₁₁ c y)))))
            (A.A₀.add (A.mul₀₀ a (A.d₁ y))
                      (A.A₀.add (A.mul₀₀ a (A.mul₁₁ c y)) (A.mul₀₀ a (A.mul₁₁ y c)))) := by ac_rfl
  leib₁₀ x b := by
    have : Std.Associative A.A₀.add := ⟨A.A₀.add_assoc⟩
    have : Std.Commutative A.A₀.add := ⟨A.A₀.add_comm⟩
    dsimp only [AbGrp.sub]
    rw [A.leib₁₀, A.mul₀₀_add_l, A.mul₀₀_add_l, A.mul₁₁_add_r, A.mul₁₁_add_r,
        add_map_neg (fun y => A.mul₁₁ x y) (fun u v => A.mul₁₁_add_r x u v),
        ab_neg_add, ab_neg_add, ab_neg_neg,
        A.assoc₁₁₀ c x b, A.assoc₁₁₀ x c b, A.assoc₁₀₁ x b c]
    dsimp only [AbGrp.sub]
    calc A.A₀.add (A.A₀.add (A.mul₀₀ (A.d₁ x) b) (A.A₀.neg (A.mul₁₁ x (A.d₀ b))))
                  (A.A₀.add (A.mul₁₁ c (A.mul₁₀ x b)) (A.mul₁₁ x (A.mul₀₁ b c)))
        = A.A₀.add
            (A.A₀.add (A.A₀.add (A.mul₀₀ (A.d₁ x) b) (A.A₀.neg (A.mul₁₁ x (A.d₀ b))))
                      (A.A₀.add (A.mul₁₁ c (A.mul₁₀ x b)) (A.mul₁₁ x (A.mul₀₁ b c))))
            (A.A₀.add (A.mul₁₁ x (A.mul₁₀ c b)) (A.A₀.neg (A.mul₁₁ x (A.mul₁₀ c b)))) := by
          rw [ab_add_right_neg, ab_add_zero]
      _ = A.A₀.add
            (A.A₀.add (A.mul₀₀ (A.d₁ x) b)
                      (A.A₀.add (A.mul₁₁ c (A.mul₁₀ x b)) (A.mul₁₁ x (A.mul₁₀ c b))))
            (A.A₀.add (A.A₀.neg (A.mul₁₁ x (A.d₀ b)))
                      (A.A₀.add (A.A₀.neg (A.mul₁₁ x (A.mul₁₀ c b))) (A.mul₁₁ x (A.mul₀₁ b c)))) := by ac_rfl
  leib₁₁ x y := by
    have : Std.Associative A.A₁.add := ⟨A.A₁.add_assoc⟩
    have : Std.Commutative A.A₁.add := ⟨A.A₁.add_comm⟩
    dsimp only [AbGrp.sub]
    rw [A.leib₁₁, A.mul₀₁_add_l, A.mul₀₁_add_l, A.mul₁₀_add_r, A.mul₁₀_add_r,
        ab_neg_add, ab_neg_add,
        A.assoc₁₁₁ c x y, A.assoc₁₁₁ x c y, A.assoc₁₁₁ x y c]
    dsimp only [AbGrp.sub]
    calc A.A₁.add (A.A₁.add (A.mul₀₁ (A.d₁ x) y) (A.A₁.neg (A.mul₁₀ x (A.d₁ y))))
                  (A.A₁.add (A.mul₁₀ c (A.mul₁₁ x y)) (A.A₁.neg (A.mul₁₀ x (A.mul₁₁ y c))))
        = A.A₁.add
            (A.A₁.add (A.A₁.add (A.mul₀₁ (A.d₁ x) y) (A.A₁.neg (A.mul₁₀ x (A.d₁ y))))
                      (A.A₁.add (A.mul₁₀ c (A.mul₁₁ x y)) (A.A₁.neg (A.mul₁₀ x (A.mul₁₁ y c)))))
            (A.A₁.add (A.mul₁₀ x (A.mul₁₁ c y)) (A.A₁.neg (A.mul₁₀ x (A.mul₁₁ c y)))) := by
          rw [ab_add_right_neg, ab_add_zero]
      _ = A.A₁.add
            (A.A₁.add (A.mul₀₁ (A.d₁ x) y)
                      (A.A₁.add (A.mul₁₀ c (A.mul₁₁ x y)) (A.mul₁₀ x (A.mul₁₁ c y))))
            (A.A₁.add (A.A₁.neg (A.mul₁₀ x (A.d₁ y)))
                      (A.A₁.add (A.A₁.neg (A.mul₁₀ x (A.mul₁₁ c y))) (A.A₁.neg (A.mul₁₀ x (A.mul₁₁ y c))))) := by ac_rfl

private def twistMor (A : CurvedDGA) (c : A.A₁.carrier) :
    CurvedMor (twistCDGA A c) A where
  f₀ := id
  f₁ := id
  c := c
  f₀_add _ _ := rfl
  f₁_add _ _ := rfl
  map_mul₀₀ _ _ := rfl
  map_mul₀₁ _ _ := rfl
  map_mul₁₀ _ _ := rfl
  map_mul₁₁ _ _ := rfl
  compat_d₀ _ := rfl
  compat_d₁ _ := rfl
  compat_m₀ := rfl

private theorem twistMor_isIso (A : CurvedDGA) (c : A.A₁.carrier) :
    IsCurvedIso (twistMor A c) (idMor (twistCDGA A c)) (idMor A) compMor compMor :=
  (isCurvedIso_iff (twistCDGA A c) A (twistMor A c)).mpr
    ⟨⟨id, fun _ => rfl, fun _ => rfl⟩, ⟨id, fun _ => rfl, fun _ => rfl⟩⟩

/-! ## Part 4: Curved Hochschild 0-cohomology invariance -/

private def mapHH0 {A B : CurvedDGA} (f : CurvedMor A B) (g : CurvedMor B A)
    (hfg : compMor f g = idMor B) (x : CurvedHH0 A) : CurvedHH0 B :=
  have hfg₀ : ∀ b, f.f₀ (g.f₀ b) = b := fun b =>
    congrArg (fun m : CurvedMor B B => m.f₀ b) hfg
  have hfg₁ : ∀ y, f.f₁ (g.f₁ y) = y := fun y =>
    congrArg (fun m : CurvedMor B B => m.f₁ y) hfg
  have hc0 : ∀ b : B.A₀.carrier, B.mul₀₀ (f.f₀ x.val) b = B.mul₀₀ b (f.f₀ x.val) := by
    intro b
    rw [← hfg₀ b, ← f.map_mul₀₀, ← f.map_mul₀₀, x.property.2.1]
  have hc1 : ∀ y : B.A₁.carrier, B.mul₀₁ (f.f₀ x.val) y = B.mul₁₀ y (f.f₀ x.val) := by
    intro y
    rw [← hfg₁ y, ← f.map_mul₀₁, ← f.map_mul₁₀, x.property.2.2]
  have hd : B.d₀ (f.f₀ x.val) = B.A₁.zero := by
    have hcomp := f.compat_d₀ x.val
    rw [x.property.1, add_map_zero f.f₁ f.f₁_add, ← hc1 f.c, ab_sub_self, ab_add_zero] at hcomp
    exact hcomp.symm
  ⟨f.f₀ x.val, hd, hc0, hc1⟩

private theorem hh0_invariance (A B : CurvedDGA) (f : CurvedMor A B)
    (hiso : IsCurvedIso f (idMor A) (idMor B) compMor compMor) :
    ∃ (φ : CurvedHH0 A → CurvedHH0 B) (ψ : CurvedHH0 B → CurvedHH0 A),
      (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y) := by
  obtain ⟨g, hgf, hfg⟩ := hiso
  refine ⟨mapHH0 f g hfg, mapHH0 g f hgf, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    exact congrArg (fun m : CurvedMor A A => m.f₀ x.val) hgf
  · intro y
    apply Subtype.ext
    exact congrArg (fun m : CurvedMor B B => m.f₀ y.val) hfg

/-! ## Part 5: Explicit Clifford algebra `Cl₁` separation example -/

private abbrev intAbGrp : AbGrp where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

private abbrev cl1Uncurved : CurvedDGA where
  A₀ := intAbGrp
  A₁ := intAbGrp
  m₀ := 0
  d₀ _ := 0
  d₁ _ := 0
  mul₀₀ := Int.mul
  mul₀₁ := Int.mul
  mul₁₀ := Int.mul
  mul₁₁ := Int.mul
  d₀_add _ _ := rfl
  d₁_add _ _ := rfl
  mul₀₀_add_l := Int.add_mul
  mul₀₀_add_r := Int.mul_add
  mul₀₁_add_l := Int.add_mul
  mul₀₁_add_r := Int.mul_add
  mul₁₀_add_l := Int.add_mul
  mul₁₀_add_r := Int.mul_add
  mul₁₁_add_l := Int.add_mul
  mul₁₁_add_r := Int.mul_add
  assoc₀₀₀ := Int.mul_assoc
  assoc₀₀₁ := Int.mul_assoc
  assoc₀₁₀ := Int.mul_assoc
  assoc₀₁₁ := Int.mul_assoc
  assoc₁₀₀ := Int.mul_assoc
  assoc₁₀₁ := Int.mul_assoc
  assoc₁₁₀ := Int.mul_assoc
  assoc₁₁₁ := Int.mul_assoc
  bianchi := rfl
  sq₀ _ := by simp [AbGrp.sub]; rfl
  sq₁ _ := by simp [AbGrp.sub]; rfl
  leib₀₀ _ _ := by simp
  leib₀₁ _ _ := by simp
  leib₁₀ _ _ := by simp [AbGrp.sub]; rfl
  leib₁₁ _ _ := by simp [AbGrp.sub]; rfl

/-! ## Assembly of `OMA.solution` -/

theorem main_proved :
    ∃ (idMor : ∀ A : CurvedDGA, CurvedMor A A)
      (compMor : ∀ {A B C : CurvedDGA}, CurvedMor B C → CurvedMor A B → CurvedMor A C),
      (∀ (A B : CurvedDGA) (f : CurvedMor A B),
        compMor (idMor B) f = f ∧ compMor f (idMor A) = f) ∧
      (∀ (A B C D : CurvedDGA) (h : CurvedMor C D) (g : CurvedMor B C) (f : CurvedMor A B),
        compMor (compMor h g) f = compMor h (compMor g f)) ∧
      (∀ (A B : CurvedDGA) (f : CurvedMor A B),
        IsCurvedIso f (idMor A) (idMor B) compMor compMor ↔
          (∃ g₀ : B.A₀.carrier → A.A₀.carrier, (∀ a, g₀ (f.f₀ a) = a) ∧ (∀ b, f.f₀ (g₀ b) = b)) ∧
          (∃ g₁ : B.A₁.carrier → A.A₁.carrier, (∀ x, g₁ (f.f₁ x) = x) ∧ (∀ y, f.f₁ (g₁ y) = y))) ∧
      (∀ (A : CurvedDGA) (c : A.A₁.carrier),
        ∃ (B : CurvedDGA) (f : CurvedMor B A),
          IsCurvedIso f (idMor B) (idMor A) compMor compMor ∧
          f.c = c ∧
          f.f₀ B.m₀ = A.A₀.add (A.A₀.add A.m₀ (A.d₁ c)) (A.mul₁₁ c c)) ∧
      (∀ (A B : CurvedDGA) (f : CurvedMor A B),
        IsCurvedIso f (idMor A) (idMor B) compMor compMor →
        ∃ (φ : CurvedHH0 A → CurvedHH0 B) (ψ : CurvedHH0 B → CurvedHH0 A),
          (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y)) ∧
      (∃ (A B : CurvedDGA) (f : CurvedMor A B),
        IsCurvedIso f (idMor A) (idMor B) compMor compMor ∧
        A.m₀ = A.A₀.zero ∧ B.m₀ ≠ B.A₀.zero) := by
  refine ⟨idMor, @compMor, ?_, comp_assoc, isCurvedIso_iff, ?_, hh0_invariance, ?_⟩
  · intro A B f
    exact ⟨comp_id_left A B f, comp_id_right A B f⟩
  · intro A c
    exact ⟨twistCDGA A c, twistMor A c, twistMor_isIso A c, rfl, rfl⟩
  · obtain ⟨g, hgf, hfg⟩ := twistMor_isIso cl1Uncurved (1 : Int)
    refine ⟨cl1Uncurved, twistCDGA cl1Uncurved (1 : Int), g,
      ⟨twistMor cl1Uncurved (1 : Int), hfg, hgf⟩, rfl, ?_⟩
    show (0 + 0 + 1 * 1 : Int) ≠ 0
    decide

end OMA.S_mo_143226.Proof

theorem OMA.solution : type_of% @OMA.S_mo_143226.main :=
  OMA.S_mo_143226.Proof.main_proved
