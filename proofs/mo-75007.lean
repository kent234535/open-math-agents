import OMAStatements.S_mo_75007

/-!
# Proof of MathOverflow 75007 (Sheafification of Arens-Michael Algebra-Valued Presheaves)

Proves all three parts of `OMA.S_mo_75007.main`:
1. Existence of all small products and all equalizers in `ArensMichaelAlg`.
2. Failure of exactness of small filtered colimits in `ArensMichaelAlg`, via the
   sequential Banach-algebra diagrams `D₁(n) = ℝ` and `D₂(n) = c₀(ℕ_≥n)` with
   zero multiplication, where each `α_n : ℝ ↪ c₀(ℕ_≥n)` is the equalizer of
   `(g_n, 0)` (hence a monomorphism), `colim(D₁) = ℝ`, `colim(D₂) = 0`, and the
   induced colimit morphism `ℝ → 0` is not a monomorphism.
3. Failure of the forgetful functor `ArensMichaelAlg → Set` to preserve the
   filtered colimit of `D₂`.
-/

namespace OMA.S_mo_75007

/-! ### 1. Basic Algebraic, Seminorm, and Net Helpers -/

private theorem ralg_add_zero (A : RAlg) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ralg_add_neg_cancel (A : RAlg) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

private theorem ralg_zero_smul (A : RAlg) (x : A.Carrier) : A.smul 0 x = A.zero := by
  have h1 : A.add (A.smul 0 x) (A.smul 0 x) = A.smul 0 x := by
    rw [← A.add_smul, zero_add]
  have h2 := congrArg (fun z => A.add (A.neg (A.smul 0 x)) z) h1
  rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h2
  exact h2

private theorem ralg_smul_zero (A : RAlg) (r : ℝ) : A.smul r A.zero = A.zero := by
  have h1 : A.add (A.smul r A.zero) (A.smul r A.zero) = A.smul r A.zero := by
    rw [← A.smul_add, A.zero_add]
  have h2 := congrArg (fun z => A.add (A.neg (A.smul r A.zero)) z) h1
  rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h2
  exact h2

private theorem ralg_neg_one_smul (A : RAlg) (x : A.Carrier) : A.smul (-1) x = A.neg x := by
  have h1 : A.add (A.smul (-1) x) x = A.zero := by
    conv_lhs => rhs; rw [← A.one_smul x]
    rw [← A.add_smul, neg_add_cancel, ralg_zero_smul]
  have h2 := congrArg (fun z => A.add z (A.neg x)) h1
  rw [A.add_assoc, ralg_add_neg_cancel, ralg_add_zero, A.zero_add] at h2
  exact h2

private theorem ralg_neg_sub (A : RAlg) (x y : A.Carrier) : A.neg (A.sub x y) = A.sub y x := by
  have h1 : A.add (A.sub y x) (A.sub x y) = A.zero := by
    unfold RAlg.sub
    calc
      A.add (A.add y (A.neg x)) (A.add x (A.neg y))
          = A.add y (A.add (A.neg x) (A.add x (A.neg y))) := A.add_assoc _ _ _
      _ = A.add y (A.add (A.add (A.neg x) x) (A.neg y)) := by rw [A.add_assoc]
      _ = A.add y (A.add A.zero (A.neg y)) := by rw [A.neg_add_cancel]
      _ = A.add y (A.neg y) := by rw [A.zero_add]
      _ = A.zero := ralg_add_neg_cancel A y
  have h2 := congrArg (fun z => A.add z (A.neg (A.sub x y))) h1
  rw [A.add_assoc, ralg_add_neg_cancel, ralg_add_zero, A.zero_add] at h2
  exact h2.symm

private theorem ralg_sub_eq_zero (A : RAlg) {x y : A.Carrier} (h : A.sub x y = A.zero) : x = y := by
  have h1 := congrArg (fun z => A.add z y) h
  unfold RAlg.sub at h1
  rw [A.add_assoc, A.neg_add_cancel, ralg_add_zero, A.zero_add] at h1
  exact h1

private theorem ralg_sub_triangle (A : RAlg) (x y z : A.Carrier) :
    A.sub x z = A.add (A.sub x y) (A.sub y z) := by
  unfold RAlg.sub
  calc
    A.add x (A.neg z) = A.add x (A.add A.zero (A.neg z)) := by rw [A.zero_add]
    _ = A.add x (A.add (A.add (A.neg y) y) (A.neg z)) := by rw [A.neg_add_cancel]
    _ = A.add x (A.add (A.neg y) (A.add y (A.neg z))) := by rw [A.add_assoc]
    _ = A.add (A.add x (A.neg y)) (A.add y (A.neg z)) := (A.add_assoc _ _ _).symm

private theorem semi_map_neg {A : RAlg} (p : SubmultSeminorm A) (x : A.Carrier) :
    p.toFun (A.neg x) = p.toFun x := by
  rw [← ralg_neg_one_smul, p.map_smul]
  simp

private theorem semi_sub_comm {A : RAlg} (p : SubmultSeminorm A) (x y : A.Carrier) :
    p.toFun (A.sub x y) = p.toFun (A.sub y x) := by
  rw [← ralg_neg_sub A x y, semi_map_neg]

private theorem semi_sub_triangle {A : RAlg} (p : SubmultSeminorm A) (x y z : A.Carrier) :
    p.toFun (A.sub x z) ≤ p.toFun (A.sub x y) + p.toFun (A.sub y z) := by
  rw [ralg_sub_triangle A x y z]
  exact p.map_add _ _

private theorem amhom_ext {A B : ArensMichaelAlg} {f g : AMHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  have hfun : _ = _ := funext h
  cases hfun
  rfl

private theorem amhom_map_zero {A B : ArensMichaelAlg} (f : AMHom A B) :
    f.toFun A.lmc.alg.zero = B.lmc.alg.zero := by
  rw [← ralg_zero_smul A.lmc.alg A.lmc.alg.zero, f.map_smul, ralg_zero_smul]

private theorem amhom_map_neg {A B : ArensMichaelAlg} (f : AMHom A B) (x : A.lmc.alg.Carrier) :
    f.toFun (A.lmc.alg.neg x) = B.lmc.alg.neg (f.toFun x) := by
  rw [← ralg_neg_one_smul, f.map_smul, ralg_neg_one_smul]

private theorem amhom_map_sub {A B : ArensMichaelAlg} (f : AMHom A B)
    (x y : A.lmc.alg.Carrier) :
    f.toFun (A.lmc.alg.sub x y) = B.lmc.alg.sub (f.toFun x) (f.toFun y) := by
  unfold RAlg.sub
  rw [f.map_add, amhom_map_neg]

private theorem finSemiSum_nonneg (A : LMCAlg) (F : List A.Idx) (x : A.alg.Carrier) :
    0 ≤ finSemiSum A F x := by
  induction F with
  | nil => simp [finSemiSum]
  | cons i rest ih =>
    simp only [finSemiSum, List.map_cons, List.sum_cons]
    exact add_nonneg ((A.semi i).nonneg x) ih

private theorem real_eq_zero_of_lt_pos {r : ℝ} (hr0 : 0 ≤ r) (hlt : ∀ ε : ℝ, 0 < ε → r < ε) :
    r = 0 := by
  rcases eq_or_lt_of_le hr0 with h0 | hpos
  · exact h0.symm
  · exact absurd (hlt r hpos) (lt_irrefl r)

private theorem net_limit_unique (A : LMCAlg) (D : DirectedPreorder)
    (x : D.Dom → A.alg.Carrier) {l₁ l₂ : A.alg.Carrier}
    (h₁ : NetConverges A D x l₁) (h₂ : NetConverges A D x l₂) : l₁ = l₂ := by
  apply ralg_sub_eq_zero A.alg
  apply A.hausdorff
  intro i
  apply real_eq_zero_of_lt_pos ((A.semi i).nonneg _)
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases h₁ i (ε / 2) hε2 with ⟨d₁, hd₁⟩
  rcases h₂ i (ε / 2) hε2 with ⟨d₂, hd₂⟩
  rcases D.directed d₁ d₂ with ⟨d, h₁d, h₂d⟩
  calc
    (A.semi i).toFun (A.alg.sub l₁ l₂)
        ≤ (A.semi i).toFun (A.alg.sub l₁ (x d)) + (A.semi i).toFun (A.alg.sub (x d) l₂) :=
      semi_sub_triangle (A.semi i) l₁ (x d) l₂
    _ = (A.semi i).toFun (A.alg.sub (x d) l₁) + (A.semi i).toFun (A.alg.sub (x d) l₂) := by
      rw [semi_sub_comm]
    _ < ε / 2 + ε / 2 := add_lt_add (hd₁ d h₁d) (hd₂ d h₂d)
    _ = ε := add_halves ε

private theorem finSemiSum_lt_of_converges (A : LMCAlg) (D : DirectedPreorder)
    (x : D.Dom → A.alg.Carrier) (lim : A.alg.Carrier) (hx : NetConverges A D x lim)
    (F : List A.Idx) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d₀ : D.Dom, ∀ d : D.Dom, D.le d₀ d → finSemiSum A F (A.alg.sub (x d) lim) < δ := by
  induction F generalizing δ with
  | nil =>
    rcases D.nonempty with ⟨d₀⟩
    exact ⟨d₀, fun _ _ => by simpa [finSemiSum] using hδ⟩
  | cons i rest ih =>
    have hδ2 : 0 < δ / 2 := half_pos hδ
    rcases hx i (δ / 2) hδ2 with ⟨d₁, hd₁⟩
    rcases ih (δ / 2) hδ2 with ⟨d₂, hd₂⟩
    rcases D.directed d₁ d₂ with ⟨d₀, h₁₀, h₂₀⟩
    refine ⟨d₀, fun d hd => ?_⟩
    simp only [finSemiSum, List.map_cons, List.sum_cons]
    calc
      (A.semi i).toFun (A.alg.sub (x d) lim) + finSemiSum A rest (A.alg.sub (x d) lim)
          < δ / 2 + δ / 2 := add_lt_add (hd₁ d (D.trans h₁₀ hd)) (hd₂ d (D.trans h₂₀ hd))
      _ = δ := add_halves δ

private theorem amhom_preserves_limit {A B : ArensMichaelAlg} (f : AMHom A B)
    (D : DirectedPreorder) (x : D.Dom → A.lmc.alg.Carrier) (lim : A.lmc.alg.Carrier)
    (hx : NetConverges A.lmc D x lim) :
    NetConverges B.lmc D (fun d => f.toFun (x d)) (f.toFun lim) := by
  intro j ε hε
  rcases f.continuous j with ⟨F, C, hC, hcont⟩
  have hC1 : 0 < C + 1 := by linarith
  have hδ : 0 < ε / (C + 1) := div_pos hε hC1
  rcases finSemiSum_lt_of_converges A.lmc D x lim hx F (ε / (C + 1)) hδ with ⟨d₀, hd₀⟩
  refine ⟨d₀, fun d hd => ?_⟩
  rw [← amhom_map_sub f]
  have hsum_nonneg := finSemiSum_nonneg A.lmc F (A.lmc.alg.sub (x d) lim)
  have hsum_lt := hd₀ d hd
  calc
    (B.lmc.semi j).toFun (f.toFun (A.lmc.alg.sub (x d) lim))
        ≤ C * finSemiSum A.lmc F (A.lmc.alg.sub (x d) lim) := hcont _
    _ ≤ (C + 1) * finSemiSum A.lmc F (A.lmc.alg.sub (x d) lim) :=
      mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hsum_lt hC1
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hC1)

/-! ### 2. Part 1a: Small Products in `ArensMichaelAlg` -/

private def prodRAlg {I : Type} (F : I → ArensMichaelAlg) : RAlg where
  Carrier := ∀ i : I, (F i).lmc.alg.Carrier
  zero := fun i => (F i).lmc.alg.zero
  add := fun x y i => (F i).lmc.alg.add (x i) (y i)
  neg := fun x i => (F i).lmc.alg.neg (x i)
  smul := fun r x i => (F i).lmc.alg.smul r (x i)
  mul := fun x y i => (F i).lmc.alg.mul (x i) (y i)
  add_assoc := fun x y z => funext fun i => (F i).lmc.alg.add_assoc (x i) (y i) (z i)
  add_comm := fun x y => funext fun i => (F i).lmc.alg.add_comm (x i) (y i)
  zero_add := fun x => funext fun i => (F i).lmc.alg.zero_add (x i)
  neg_add_cancel := fun x => funext fun i => (F i).lmc.alg.neg_add_cancel (x i)
  smul_add := fun r x y => funext fun i => (F i).lmc.alg.smul_add r (x i) (y i)
  add_smul := fun r s x => funext fun i => (F i).lmc.alg.add_smul r s (x i)
  mul_smul := fun r s x => funext fun i => (F i).lmc.alg.mul_smul r s (x i)
  one_smul := fun x => funext fun i => (F i).lmc.alg.one_smul (x i)
  mul_assoc := fun x y z => funext fun i => (F i).lmc.alg.mul_assoc (x i) (y i) (z i)
  left_distrib := fun x y z => funext fun i => (F i).lmc.alg.left_distrib (x i) (y i) (z i)
  right_distrib := fun x y z => funext fun i => (F i).lmc.alg.right_distrib (x i) (y i) (z i)
  smul_mul := fun r x y => funext fun i => (F i).lmc.alg.smul_mul r (x i) (y i)
  mul_smul_right := fun r x y => funext fun i => (F i).lmc.alg.mul_smul_right r (x i) (y i)

private def prodLMC {I : Type} (F : I → ArensMichaelAlg) : LMCAlg where
  alg := prodRAlg F
  Idx := Σ i : I, (F i).lmc.Idx
  semi := fun ⟨i, α⟩ =>
    { toFun := fun x => ((F i).lmc.semi α).toFun (x i)
      nonneg := fun x => ((F i).lmc.semi α).nonneg (x i)
      map_zero := ((F i).lmc.semi α).map_zero
      map_smul := fun r x => ((F i).lmc.semi α).map_smul r (x i)
      map_add := fun x y => ((F i).lmc.semi α).map_add (x i) (y i)
      map_mul := fun x y => ((F i).lmc.semi α).map_mul (x i) (y i) }
  hausdorff := fun x hx => funext fun i => (F i).lmc.hausdorff (x i) (fun α => hx ⟨i, α⟩)

private def prodAM {I : Type} (F : I → ArensMichaelAlg) : ArensMichaelAlg where
  lmc := prodLMC F
  complete := fun D x hx => by
    have hcoord : ∀ i : I, ∃ l : (F i).lmc.alg.Carrier,
        NetConverges (F i).lmc D (fun d => x d i) l := fun i =>
      (F i).complete D (fun d => x d i) (fun α ε hε => hx ⟨i, α⟩ ε hε)
    refine ⟨fun i => Classical.choose (hcoord i), fun ⟨i, α⟩ ε hε => ?_⟩
    exact Classical.choose_spec (hcoord i) α ε hε

private def prodProj {I : Type} (F : I → ArensMichaelAlg) (i : I) :
    AMHom (prodAM F) (F i) where
  toFun := fun x => x i
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  continuous := fun α =>
    ⟨[⟨i, α⟩], 1, zero_le_one, fun x => by simp [finSemiSum, prodAM, prodLMC]⟩

private theorem hasSmallProduct_all {I : Type} (F : I → ArensMichaelAlg) :
    HasSmallProduct F := by
  refine ⟨prodAM F, prodProj F, fun Z g => ?_⟩
  let u : AMHom Z (prodAM F) :=
    { toFun := fun z i => (g i).toFun z
      map_add := fun x y => funext fun i => (g i).map_add x y
      map_smul := fun r x => funext fun i => (g i).map_smul r x
      map_mul := fun x y => funext fun i => (g i).map_mul x y
      continuous := fun ⟨i, α⟩ => (g i).continuous α }
  refine ⟨u, fun i => amhom_ext (fun _ => rfl), fun v hv => ?_⟩
  apply amhom_ext
  intro z
  funext i
  have hvi := congrArg (fun φ : AMHom Z (F i) => φ.toFun z) (hv i)
  exact hvi

/-! ### 3. Part 1b: Equalizers in `ArensMichaelAlg` -/

private def eqRAlg {A B : ArensMichaelAlg} (f g : AMHom A B) : RAlg where
  Carrier := { x : A.lmc.alg.Carrier // f.toFun x = g.toFun x }
  zero := ⟨A.lmc.alg.zero, by rw [amhom_map_zero, amhom_map_zero]⟩
  add := fun x y => ⟨A.lmc.alg.add x.1 y.1, by rw [f.map_add, g.map_add, x.2, y.2]⟩
  neg := fun x => ⟨A.lmc.alg.neg x.1, by rw [amhom_map_neg, amhom_map_neg, x.2]⟩
  smul := fun r x => ⟨A.lmc.alg.smul r x.1, by rw [f.map_smul, g.map_smul, x.2]⟩
  mul := fun x y => ⟨A.lmc.alg.mul x.1 y.1, by rw [f.map_mul, g.map_mul, x.2, y.2]⟩
  add_assoc := fun x y z => Subtype.ext (A.lmc.alg.add_assoc x.1 y.1 z.1)
  add_comm := fun x y => Subtype.ext (A.lmc.alg.add_comm x.1 y.1)
  zero_add := fun x => Subtype.ext (A.lmc.alg.zero_add x.1)
  neg_add_cancel := fun x => Subtype.ext (A.lmc.alg.neg_add_cancel x.1)
  smul_add := fun r x y => Subtype.ext (A.lmc.alg.smul_add r x.1 y.1)
  add_smul := fun r s x => Subtype.ext (A.lmc.alg.add_smul r s x.1)
  mul_smul := fun r s x => Subtype.ext (A.lmc.alg.mul_smul r s x.1)
  one_smul := fun x => Subtype.ext (A.lmc.alg.one_smul x.1)
  mul_assoc := fun x y z => Subtype.ext (A.lmc.alg.mul_assoc x.1 y.1 z.1)
  left_distrib := fun x y z => Subtype.ext (A.lmc.alg.left_distrib x.1 y.1 z.1)
  right_distrib := fun x y z => Subtype.ext (A.lmc.alg.right_distrib x.1 y.1 z.1)
  smul_mul := fun r x y => Subtype.ext (A.lmc.alg.smul_mul r x.1 y.1)
  mul_smul_right := fun r x y => Subtype.ext (A.lmc.alg.mul_smul_right r x.1 y.1)

private def eqLMC {A B : ArensMichaelAlg} (f g : AMHom A B) : LMCAlg where
  alg := eqRAlg f g
  Idx := A.lmc.Idx
  semi := fun i =>
    { toFun := fun x => (A.lmc.semi i).toFun x.1
      nonneg := fun x => (A.lmc.semi i).nonneg x.1
      map_zero := (A.lmc.semi i).map_zero
      map_smul := fun r x => (A.lmc.semi i).map_smul r x.1
      map_add := fun x y => (A.lmc.semi i).map_add x.1 y.1
      map_mul := fun x y => (A.lmc.semi i).map_mul x.1 y.1 }
  hausdorff := fun x hx => Subtype.ext (A.lmc.hausdorff x.1 hx)

private def eqAM {A B : ArensMichaelAlg} (f g : AMHom A B) : ArensMichaelAlg where
  lmc := eqLMC f g
  complete := fun D x hx => by
    rcases A.complete D (fun d => (x d).1) hx with ⟨lim, hlim⟩
    have hflim : NetConverges B.lmc D (fun d => f.toFun (x d).1) (f.toFun lim) :=
      amhom_preserves_limit f D (fun d => (x d).1) lim hlim
    have hglim : NetConverges B.lmc D (fun d => g.toFun (x d).1) (g.toFun lim) :=
      amhom_preserves_limit g D (fun d => (x d).1) lim hlim
    have hglim' : NetConverges B.lmc D (fun d => f.toFun (x d).1) (g.toFun lim) := by
      have heq : (fun d => f.toFun (x d).1) = (fun d => g.toFun (x d).1) :=
        funext fun d => (x d).2
      rw [heq]
      exact hglim
    have hfg : f.toFun lim = g.toFun lim :=
      net_limit_unique B.lmc D (fun d => f.toFun (x d).1) hflim hglim'
    exact ⟨⟨lim, hfg⟩, hlim⟩

private def eqIncl {A B : ArensMichaelAlg} (f g : AMHom A B) : AMHom (eqAM f g) A where
  toFun := fun x => x.1
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  continuous := fun i => ⟨[i], 1, zero_le_one, fun x => by simp [finSemiSum, eqAM, eqLMC]⟩

private theorem hasEqualizer_all {A B : ArensMichaelAlg} (f g : AMHom A B) :
    HasEqualizer f g := by
  refine ⟨eqAM f g, eqIncl f g, amhom_ext (fun x => x.2), fun Z u hu => ?_⟩
  let v : AMHom Z (eqAM f g) :=
    { toFun := fun z => ⟨u.toFun z, congrArg (fun φ : AMHom Z B => φ.toFun z) hu⟩
      map_add := fun x y => Subtype.ext (u.map_add x y)
      map_smul := fun r x => Subtype.ext (u.map_smul r x)
      map_mul := fun x y => Subtype.ext (u.map_mul x y)
      continuous := fun i => u.continuous i }
  refine ⟨v, amhom_ext (fun _ => rfl), fun w hw => ?_⟩
  apply amhom_ext
  intro z
  apply Subtype.ext
  exact congrArg (fun φ : AMHom Z A => φ.toFun z) hw

/-! ### 4. Completeness of `ℝ` for Cauchy Nets -/

private theorem real_net_complete (D : DirectedPreorder) (a : D.Dom → ℝ)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ d₀ : D.Dom, ∀ d₁ d₂ : D.Dom,
      D.le d₀ d₁ → D.le d₀ d₂ → |a d₁ - a d₂| < ε) :
    ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ d₀ : D.Dom, ∀ d : D.Dom, D.le d₀ d → |a d - L| < ε := by
  let S : Set ℝ := { r : ℝ | ∃ d₀ : D.Dom, ∀ d : D.Dom, D.le d₀ d → r ≤ a d }
  rcases ha 1 zero_lt_one with ⟨d1, hd1⟩
  have hS_nonempty : S.Nonempty := by
    refine ⟨a d1 - 1, d1, fun d hd => ?_⟩
    have hlt := hd1 d1 d (D.refl d1) hd
    rw [abs_lt] at hlt
    linarith
  have hS_bdd : BddAbove S := by
    refine ⟨a d1 + 1, fun r hr => ?_⟩
    rcases hr with ⟨dr, hdr⟩
    rcases D.directed d1 dr with ⟨d, h1d, hrd⟩
    have hlt := hd1 d1 d (D.refl d1) h1d
    rw [abs_lt] at hlt
    linarith [hdr d hrd]
  refine ⟨sSup S, fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases ha (ε / 2) hε2 with ⟨d₀, hd₀⟩
  refine ⟨d₀, fun d hd => ?_⟩
  have hmem : a d - ε / 2 ∈ S := by
    refine ⟨d₀, fun d' hd' => ?_⟩
    have hlt := hd₀ d d' hd hd'
    rw [abs_lt] at hlt
    linarith
  have hle1 : a d - ε / 2 ≤ sSup S := le_csSup hS_bdd hmem
  have hle2 : sSup S ≤ a d + ε / 2 := by
    apply csSup_le hS_nonempty
    intro r hr
    rcases hr with ⟨dr, hdr⟩
    rcases D.directed d dr with ⟨d', hdd', hdr'⟩
    have hlt := hd₀ d d' hd (D.trans hd hdd')
    rw [abs_lt] at hlt
    linarith [hdr d' hdr']
  rw [abs_lt]
  constructor <;> linarith

/-! ### 5. Banach Algebras `ℝ` (Zero Multiplication), `0`, and `c₀(ℕ_≥n)` -/

private abbrev realZeroRAlg : RAlg where
  Carrier := ℝ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  mul := fun _ _ => 0
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  smul_add := mul_add
  add_smul := add_mul
  mul_smul := mul_assoc
  one_smul := one_mul
  mul_assoc := fun _ _ _ => rfl
  left_distrib := fun _ _ _ => (add_zero 0).symm
  right_distrib := fun _ _ _ => (add_zero 0).symm
  smul_mul := fun r _ _ => (mul_zero r).symm
  mul_smul_right := fun r _ _ => (mul_zero r).symm

private abbrev realZeroBanach : BanachAlg where
  alg := realZeroRAlg
  norm :=
    { toFun := fun x => |x|
      nonneg := abs_nonneg
      map_zero := abs_zero
      map_smul := fun r x => abs_mul r x
      map_add := abs_add_le
      map_mul := fun x y => by
        show |(0 : ℝ)| ≤ |x| * |y|
        rw [abs_zero]
        exact mul_nonneg (abs_nonneg x) (abs_nonneg y) }
  hausdorff := fun x hx => abs_eq_zero.mp hx
  complete := fun D x hx => by
    rcases real_net_complete D x (fun ε hε => hx () ε hε) with ⟨L, hL⟩
    exact ⟨L, fun _ ε hε => hL ε hε⟩

private abbrev unitZeroRAlg : RAlg where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  smul := fun _ _ => ()
  mul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  neg_add_cancel := fun _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  mul_smul := fun _ _ _ => rfl
  one_smul := fun _ => rfl
  mul_assoc := fun _ _ _ => rfl
  left_distrib := fun _ _ _ => rfl
  right_distrib := fun _ _ _ => rfl
  smul_mul := fun _ _ _ => rfl
  mul_smul_right := fun _ _ _ => rfl

private abbrev unitZeroBanach : BanachAlg where
  alg := unitZeroRAlg
  norm :=
    { toFun := fun _ => 0
      nonneg := fun _ => le_refl 0
      map_zero := rfl
      map_smul := fun r _ => by simp
      map_add := fun _ _ => by simp
      map_mul := fun _ _ => by simp }
  hausdorff := fun _ _ => rfl
  complete := fun D _ _ =>
    ⟨(), fun _ ε hε => by
      rcases D.nonempty with ⟨d₀⟩
      exact ⟨d₀, fun _ _ => hε⟩⟩

private structure C0Seq (n : Nat) where
  val : Nat → ℝ
  vanish : ∀ k : Nat, k < n → val k = 0
  tendsto_zero : ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ k : Nat, N ≤ k → |val k| < ε

private theorem c0seq_ext {n : Nat} {x y : C0Seq n} (h : ∀ k, x.val k = y.val k) : x = y := by
  cases x; cases y
  have hfun : _ = _ := funext h
  cases hfun
  rfl

private abbrev c0RAlg (n : Nat) : RAlg where
  Carrier := C0Seq n
  zero :=
    { val := fun _ => 0
      vanish := fun _ _ => rfl
      tendsto_zero := fun ε hε => ⟨0, fun _ _ => by simpa using hε⟩ }
  add := fun x y =>
    { val := fun k => x.val k + y.val k
      vanish := fun k hk => by rw [x.vanish k hk, y.vanish k hk, add_zero]
      tendsto_zero := fun ε hε => by
        rcases x.tendsto_zero (ε / 2) (half_pos hε) with ⟨Nx, hNx⟩
        rcases y.tendsto_zero (ε / 2) (half_pos hε) with ⟨Ny, hNy⟩
        refine ⟨max Nx Ny, fun k hk => ?_⟩
        calc
          |x.val k + y.val k| ≤ |x.val k| + |y.val k| := abs_add_le _ _
          _ < ε / 2 + ε / 2 := add_lt_add (hNx k (le_trans (le_max_left _ _) hk))
            (hNy k (le_trans (le_max_right _ _) hk))
          _ = ε := add_halves ε }
  neg := fun x =>
    { val := fun k => -x.val k
      vanish := fun k hk => by rw [x.vanish k hk, neg_zero]
      tendsto_zero := fun ε hε => by
        rcases x.tendsto_zero ε hε with ⟨Nx, hNx⟩
        exact ⟨Nx, fun k hk => by rw [abs_neg]; exact hNx k hk⟩ }
  smul := fun r x =>
    { val := fun k => r * x.val k
      vanish := fun k hk => by rw [x.vanish k hk, mul_zero]
      tendsto_zero := fun ε hε => by
        have hr : 0 < |r| + 1 := by linarith [abs_nonneg r]
        rcases x.tendsto_zero (ε / (|r| + 1)) (div_pos hε hr) with ⟨Nx, hNx⟩
        refine ⟨Nx, fun k hk => ?_⟩
        rw [abs_mul]
        calc
          |r| * |x.val k| ≤ (|r| + 1) * |x.val k| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (|r| + 1) * (ε / (|r| + 1)) := mul_lt_mul_of_pos_left (hNx k hk) hr
          _ = ε := mul_div_cancel₀ ε (ne_of_gt hr) }
  mul := fun _ _ =>
    { val := fun _ => 0
      vanish := fun _ _ => rfl
      tendsto_zero := fun ε hε => ⟨0, fun _ _ => by simpa using hε⟩ }
  add_assoc := fun x y z => c0seq_ext fun k => add_assoc (x.val k) (y.val k) (z.val k)
  add_comm := fun x y => c0seq_ext fun k => add_comm (x.val k) (y.val k)
  zero_add := fun x => c0seq_ext fun k => zero_add (x.val k)
  neg_add_cancel := fun x => c0seq_ext fun k => neg_add_cancel (x.val k)
  smul_add := fun r x y => c0seq_ext fun k => mul_add r (x.val k) (y.val k)
  add_smul := fun r s x => c0seq_ext fun k => add_mul r s (x.val k)
  mul_smul := fun r s x => c0seq_ext fun k => mul_assoc r s (x.val k)
  one_smul := fun x => c0seq_ext fun k => one_mul (x.val k)
  mul_assoc := fun _ _ _ => c0seq_ext fun _ => rfl
  left_distrib := fun _ _ _ => c0seq_ext fun _ => (add_zero 0).symm
  right_distrib := fun _ _ _ => c0seq_ext fun _ => (add_zero 0).symm
  smul_mul := fun r _ _ => c0seq_ext fun _ => (mul_zero r).symm
  mul_smul_right := fun r _ _ => c0seq_ext fun _ => (mul_zero r).symm

private def finBound (f : Nat → ℝ) : Nat → ℝ
  | 0 => 0
  | m + 1 => max (finBound f m) |f m|

private theorem abs_le_finBound (f : Nat → ℝ) {k m : Nat} (hk : k < m) :
    |f k| ≤ finBound f m := by
  induction m with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · exact le_trans (ih hlt) (le_max_left _ _)
    · rw [heq]; exact le_max_right _ _

private theorem c0seq_bdd {n : Nat} (x : C0Seq n) :
    BddAbove { r : ℝ | ∃ k : Nat, r = |x.val k| } := by
  rcases x.tendsto_zero 1 zero_lt_one with ⟨N, hN⟩
  refine ⟨max 1 (finBound x.val N), fun r hr => ?_⟩
  rcases hr with ⟨k, rfl⟩
  by_cases hk : k < N
  · exact le_trans (abs_le_finBound x.val hk) (le_max_right _ _)
  · exact le_trans (le_of_lt (hN k (Nat.le_of_not_lt hk))) (le_max_left _ _)

private noncomputable def supNorm {n : Nat} (x : C0Seq n) : ℝ :=
  sSup { r : ℝ | ∃ k : Nat, r = |x.val k| }

private theorem abs_le_supNorm {n : Nat} (x : C0Seq n) (k : Nat) : |x.val k| ≤ supNorm x :=
  le_csSup (c0seq_bdd x) ⟨k, rfl⟩

private theorem supNorm_nonneg {n : Nat} (x : C0Seq n) : 0 ≤ supNorm x :=
  le_trans (abs_nonneg (x.val 0)) (abs_le_supNorm x 0)

private theorem supNorm_le {n : Nat} {x : C0Seq n} {B : ℝ} (hB : ∀ k : Nat, |x.val k| ≤ B) :
    supNorm x ≤ B := by
  have hne : ({ r : ℝ | ∃ k : Nat, r = |x.val k| }).Nonempty := ⟨|x.val 0|, 0, rfl⟩
  apply csSup_le hne
  intro r hr
  rcases hr with ⟨k, rfl⟩
  exact hB k

private noncomputable def c0Norm (n : Nat) : SubmultSeminorm (c0RAlg n) where
  toFun := supNorm
  nonneg := supNorm_nonneg
  map_zero := by
    apply le_antisymm
    · exact supNorm_le fun _ => by simp
    · exact supNorm_nonneg _
  map_smul := fun r x => by
    apply le_antisymm
    · apply supNorm_le
      intro k
      show |r * x.val k| ≤ |r| * supNorm x
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le_supNorm x k) (abs_nonneg r)
    · by_cases hr : r = 0
      · subst hr; rw [abs_zero, zero_mul]; exact supNorm_nonneg _
      · have hrpos : 0 < |r| := abs_pos.mpr hr
        have h1 : supNorm x ≤ supNorm ((c0RAlg n).smul r x) / |r| := by
          apply supNorm_le
          intro k
          have hk := abs_le_supNorm ((c0RAlg n).smul r x) k
          have hk' : |r| * |x.val k| ≤ supNorm ((c0RAlg n).smul r x) := by
            simpa [c0RAlg, abs_mul] using hk
          exact (le_div_iff₀ hrpos).mpr (by linarith)
        have h2 := (le_div_iff₀ hrpos).mp h1
        linarith
  map_add := fun x y => by
    apply supNorm_le
    intro k
    show |x.val k + y.val k| ≤ supNorm x + supNorm y
    exact le_trans (abs_add_le _ _) (add_le_add (abs_le_supNorm x k) (abs_le_supNorm y k))
  map_mul := fun x y => by
    have hz : supNorm ((c0RAlg n).mul x y) = 0 := by
      apply le_antisymm
      · exact supNorm_le fun _ => by simp
      · exact supNorm_nonneg _
    rw [hz]
    exact mul_nonneg (supNorm_nonneg x) (supNorm_nonneg y)

private theorem c0_complete (n : Nat) :
    IsComplete
      { alg := c0RAlg n
        Idx := Unit
        semi := fun _ => c0Norm n
        hausdorff := fun x hx => c0seq_ext fun k => by
          have hk : |x.val k| ≤ 0 := by
            calc |x.val k| ≤ supNorm x := abs_le_supNorm x k
            _ = 0 := hx ()
          exact abs_eq_zero.mp (le_antisymm hk (abs_nonneg _)) } := by
  intro D x hx
  have hcoord : ∀ k : Nat, ∃ L : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ d₀ : D.Dom, ∀ d : D.Dom, D.le d₀ d → |(x d).val k - L| < ε := by
    intro k
    apply real_net_complete D (fun d => (x d).val k)
    intro ε hε
    rcases hx () ε hε with ⟨d₀, hd₀⟩
    refine ⟨d₀, fun d₁ d₂ h₁ h₂ => ?_⟩
    have hlt := hd₀ d₁ d₂ h₁ h₂
    have hk := abs_le_supNorm ((c0RAlg n).sub (x d₁) (x d₂)) k
    have hsub : ((c0RAlg n).sub (x d₁) (x d₂)).val k = (x d₁).val k - (x d₂).val k := by
      simp [RAlg.sub, sub_eq_add_neg]
    rw [hsub] at hk
    exact lt_of_le_of_lt hk hlt
  let yval : Nat → ℝ := fun k => Classical.choose (hcoord k)
  have hy_lim : ∀ k ε, 0 < ε → ∃ d₀, ∀ d, D.le d₀ d → |(x d).val k - yval k| < ε :=
    fun k => Classical.choose_spec (hcoord k)
  have hy_vanish : ∀ k : Nat, k < n → yval k = 0 := by
    intro k hk
    apply abs_eq_zero.mp
    apply real_eq_zero_of_lt_pos (abs_nonneg _)
    intro ε hε
    rcases hy_lim k ε hε with ⟨d₀, hd₀⟩
    have h0 := hd₀ d₀ (D.refl d₀)
    rw [(x d₀).vanish k hk, zero_sub, abs_neg] at h0
    exact h0
  have hunif : ∀ ε : ℝ, 0 < ε → ∃ d₀ : D.Dom, ∀ d : D.Dom, D.le d₀ d →
      ∀ k : Nat, |(x d).val k - yval k| ≤ ε := by
    intro ε hε
    rcases hx () (ε / 2) (half_pos hε) with ⟨d₀, hd₀⟩
    refine ⟨d₀, fun d hd k => ?_⟩
    rcases hy_lim k (ε / 2) (half_pos hε) with ⟨dk, hdk⟩
    rcases D.directed d₀ dk with ⟨d₂, h₀₂, hk₂⟩
    have h1 := hd₀ d d₂ hd h₀₂
    have h1k := abs_le_supNorm ((c0RAlg n).sub (x d) (x d₂)) k
    have hsub : ((c0RAlg n).sub (x d) (x d₂)).val k = (x d).val k - (x d₂).val k := by
      simp [RAlg.sub, sub_eq_add_neg]
    rw [hsub] at h1k
    have h2 := hdk d₂ hk₂
    have htri : (x d).val k - yval k = ((x d).val k - (x d₂).val k) + ((x d₂).val k - yval k) := by
      ring
    rw [htri]
    calc
      |((x d).val k - (x d₂).val k) + ((x d₂).val k - yval k)|
          ≤ |(x d).val k - (x d₂).val k| + |(x d₂).val k - yval k| := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (le_of_lt (lt_of_le_of_lt h1k h1)) (le_of_lt h2)
      _ = ε := add_halves ε
  let y : C0Seq n :=
    { val := yval
      vanish := hy_vanish
      tendsto_zero := fun ε hε => by
        rcases hunif (ε / 2) (half_pos hε) with ⟨d₀, hd₀⟩
        rcases (x d₀).tendsto_zero (ε / 2) (half_pos hε) with ⟨N, hN⟩
        refine ⟨N, fun k hk => ?_⟩
        have htri : yval k = (x d₀).val k - ((x d₀).val k - yval k) := by ring
        rw [htri]
        calc
          |(x d₀).val k - ((x d₀).val k - yval k)|
              ≤ |(x d₀).val k| + |(x d₀).val k - yval k| := abs_sub _ _
          _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hN k hk) (hd₀ d₀ (D.refl d₀) k)
          _ = ε := add_halves ε }
  refine ⟨y, fun _ ε hε => ?_⟩
  rcases hunif (ε / 2) (half_pos hε) with ⟨d₀, hd₀⟩
  refine ⟨d₀, fun d hd => ?_⟩
  have hle : supNorm ((c0RAlg n).sub (x d) y) ≤ ε / 2 := by
    apply supNorm_le
    intro k
    have hsub : ((c0RAlg n).sub (x d) y).val k = (x d).val k - yval k := by
      change (x d).val k + -(yval k) = (x d).val k - yval k
      rw [sub_eq_add_neg]
    rw [hsub]
    exact hd₀ d hd k
  exact lt_of_le_of_lt hle (half_lt_self hε)

private noncomputable abbrev c0Banach (n : Nat) : BanachAlg where
  alg := c0RAlg n
  norm := c0Norm n
  hausdorff := fun x hx => c0seq_ext fun k => by
    have hk : |x.val k| ≤ 0 := by
      calc |x.val k| ≤ supNorm x := abs_le_supNorm x k
      _ = 0 := hx
    exact abs_eq_zero.mp (le_antisymm hk (abs_nonneg _))
  complete := c0_complete n

/-! ### 6. Diagrams `D₁` (`ℝ`) and `D₂` (`c₀(ℕ_≥n)`), and Natural Transformations -/

private abbrev diag1 : SeqDiagram where
  obj := fun _ => realZeroBanach.toArensMichael
  step := fun _ => AMHom.id realZeroBanach.toArensMichael

private noncomputable def truncStep (n : Nat) :
    AMHom (c0Banach n).toArensMichael (c0Banach (n + 1)).toArensMichael where
  toFun := fun x =>
    { val := fun k => if k < n + 1 then 0 else x.val k
      vanish := fun k hk => if_pos hk
      tendsto_zero := fun ε hε => by
        rcases x.tendsto_zero ε hε with ⟨N, hN⟩
        refine ⟨N, fun k hk => ?_⟩
        by_cases hkn : k < n + 1
        · rw [if_pos hkn, abs_zero]; exact hε
        · rw [if_neg hkn]; exact hN k hk }
  map_add := fun x y => c0seq_ext fun k => by
    by_cases h : k < n + 1 <;> simp [c0Banach, BanachAlg.toArensMichael, c0RAlg, h]
  map_smul := fun r x => c0seq_ext fun k => by
    by_cases h : k < n + 1 <;> simp [c0Banach, BanachAlg.toArensMichael, c0RAlg, h]
  map_mul := fun _ _ => c0seq_ext fun k => by
    by_cases h : k < n + 1 <;> simp [c0Banach, BanachAlg.toArensMichael, c0RAlg, h]
  continuous := fun _ => by
    refine ⟨[()], 1, zero_le_one, fun x => ?_⟩
    change supNorm _ ≤ 1 * (supNorm x + 0)
    rw [add_zero, one_mul]
    apply supNorm_le
    intro k
    by_cases h : k < n + 1
    · simp only [h, ↓reduceIte, abs_zero]
      exact supNorm_nonneg x
    · simp only [h, ↓reduceIte]
      exact abs_le_supNorm x k

private noncomputable abbrev diag2 : SeqDiagram where
  obj := fun n => (c0Banach n).toArensMichael
  step := truncStep

private theorem half_pow_tendsto_zero :
    ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ k : Nat, N ≤ k → |(1 / 2 : ℝ) ^ k| < ε := by
  intro ε hε
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  rw [abs_of_nonneg hpos]
  have hpow_all : ∀ m : Nat, (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      push_cast
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have h2 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m + (2 : ℝ) ^ m := by ring
      linarith
  have hpow := hpow_all k
  have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hinv : 1 / ε < (2 : ℝ) ^ k := by linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul : 1 < (2 : ℝ) ^ k * ε := (div_lt_iff₀ hε).mp hinv
  have hdiv : (1 : ℝ) / (2 : ℝ) ^ k < ε := (div_lt_iff₀ h2pos).mpr (by linarith)
  simpa [one_div, inv_pow] using hdiv

private noncomputable def eSeq (n : Nat) : C0Seq n where
  val := fun k => if k < n then 0 else (1 / 2 : ℝ) ^ k
  vanish := fun k hk => if_pos hk
  tendsto_zero := fun ε hε => by
    rcases half_pow_tendsto_zero ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    by_cases hkn : k < n
    · rw [if_pos hkn, abs_zero]; exact hε
    · rw [if_neg hkn]; exact hN k hk

private noncomputable def alphaApp (n : Nat) :
    AMHom realZeroBanach.toArensMichael (c0Banach n).toArensMichael where
  toFun := fun t => (c0RAlg n).smul t (eSeq n)
  map_add := fun r s => (c0RAlg n).add_smul r s (eSeq n)
  map_smul := fun r s => (c0RAlg n).mul_smul r s (eSeq n)
  map_mul := fun _ _ => ralg_zero_smul (c0RAlg n) (eSeq n)
  continuous := fun _ => by
    refine ⟨[()], 1, zero_le_one, fun (t : ℝ) => ?_⟩
    change supNorm _ ≤ 1 * (|t| + 0)
    rw [add_zero, one_mul]
    apply supNorm_le
    intro k
    show |t * (eSeq n).val k| ≤ |t|
    rw [abs_mul]
    have hek : |(eSeq n).val k| ≤ 1 := by
      unfold eSeq
      by_cases hkn : k < n
      · simp [hkn]
      · simp only [hkn, ↓reduceIte]
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        rw [abs_of_nonneg hpos]
        exact pow_le_one₀ (by norm_num) (by norm_num)
    calc
      |t| * |(eSeq n).val k| ≤ |t| * 1 := mul_le_mul_of_nonneg_left hek (abs_nonneg t)
      _ = |t| := mul_one |t|

private noncomputable def alphaNat : SeqNatTrans diag1 diag2 where
  app := alphaApp
  naturality := fun n => by
    apply amhom_ext
    intro (t : ℝ)
    apply c0seq_ext
    intro k
    change (if k < n + 1 then 0 else t * (if k < n then 0 else (1 / 2 : ℝ) ^ k)) =
      t * (if k < n + 1 then 0 else (1 / 2 : ℝ) ^ k)
    by_cases h1 : k < n + 1
    · simp [h1]
    · have h0 : ¬ k < n := fun hlt => h1 (Nat.lt_succ_of_lt hlt)
      simp [h1, h0]

private noncomputable def shiftDiffApp (n : Nat) :
    AMHom (c0Banach n).toArensMichael (c0Banach n).toArensMichael where
  toFun := fun x =>
    { val := fun k => if k < n then 0 else x.val (k + 1) - (1 / 2 : ℝ) * x.val k
      vanish := fun k hk => if_pos hk
      tendsto_zero := fun ε hε => by
        rcases x.tendsto_zero (ε / 2) (half_pos hε) with ⟨N, hN⟩
        refine ⟨N, fun k hk => ?_⟩
        by_cases hkn : k < n
        · rw [if_pos hkn, abs_zero]; exact hε
        · rw [if_neg hkn]
          have h1 := hN (k + 1) (Nat.le_succ_of_le hk)
          have h2 := hN k hk
          calc
            |x.val (k + 1) - (1 / 2 : ℝ) * x.val k|
                ≤ |x.val (k + 1)| + |(1 / 2 : ℝ) * x.val k| := abs_sub _ _
            _ = |x.val (k + 1)| + (1 / 2 : ℝ) * |x.val k| := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            _ < ε / 2 + (1 / 2 : ℝ) * (ε / 2) :=
              add_lt_add h1 (mul_lt_mul_of_pos_left h2 (by norm_num))
            _ < ε := by linarith }
  map_add := fun x y => c0seq_ext fun k => by
    by_cases h : k < n
    · simp [c0Banach, BanachAlg.toArensMichael, c0RAlg, h]
    · simp only [c0Banach, BanachAlg.toArensMichael, c0RAlg, h, ↓reduceIte]
      ring
  map_smul := fun r x => c0seq_ext fun k => by
    by_cases h : k < n
    · simp [c0Banach, BanachAlg.toArensMichael, c0RAlg, h]
    · simp only [c0Banach, BanachAlg.toArensMichael, c0RAlg, h, ↓reduceIte]
      ring
  map_mul := fun _ _ => c0seq_ext fun k => by
    by_cases h : k < n <;> simp [c0Banach, BanachAlg.toArensMichael, c0RAlg, h]
  continuous := fun _ => by
    refine ⟨[()], 2, by norm_num, fun (x : C0Seq n) => ?_⟩
    change supNorm _ ≤ 2 * (supNorm x + 0)
    rw [add_zero (supNorm x)]
    apply supNorm_le
    intro k
    by_cases h : k < n
    · simp only [h, ↓reduceIte, abs_zero]
      linarith [supNorm_nonneg x]
    · simp only [h, ↓reduceIte]
      calc
        |x.val (k + 1) - (1 / 2 : ℝ) * x.val k|
            ≤ |x.val (k + 1)| + |(1 / 2 : ℝ) * x.val k| := abs_sub _ _
        _ = |x.val (k + 1)| + (1 / 2 : ℝ) * |x.val k| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ supNorm x + (1 / 2 : ℝ) * supNorm x :=
          add_le_add (abs_le_supNorm x (k + 1))
            (mul_le_mul_of_nonneg_left (abs_le_supNorm x k) (by norm_num))
        _ ≤ 2 * supNorm x := by linarith [supNorm_nonneg x]

private noncomputable def zeroHom (A B : ArensMichaelAlg) : AMHom A B where
  toFun := fun _ => B.lmc.alg.zero
  map_add := fun _ _ => (B.lmc.alg.zero_add B.lmc.alg.zero).symm
  map_smul := fun r _ => (ralg_smul_zero B.lmc.alg r).symm
  map_mul := fun _ _ => by
    have h0 : B.lmc.alg.mul B.lmc.alg.zero B.lmc.alg.zero = B.lmc.alg.zero := by
      have h1 := B.lmc.alg.smul_mul 0 B.lmc.alg.zero B.lmc.alg.zero
      rw [ralg_zero_smul, ralg_zero_smul] at h1
      exact h1
    exact h0.symm
  continuous := fun j =>
    ⟨[], 0, le_refl 0, fun _ => by simp [finSemiSum, (B.lmc.semi j).map_zero]⟩

private noncomputable def gNat : SeqNatTrans diag2 diag2 where
  app := shiftDiffApp
  naturality := fun n => by
    apply amhom_ext
    intro x
    apply c0seq_ext
    intro k
    change (if k < n + 1 then 0 else
      if k < n then 0 else x.val (k + 1) - (1 / 2 : ℝ) * x.val k) =
      (if k < n + 1 then 0 else
        (if k + 1 < n + 1 then 0 else x.val (k + 1)) -
        (1 / 2 : ℝ) * (if k < n + 1 then 0 else x.val k))
    by_cases h1 : k < n + 1
    · simp [h1]
    · have h0 : ¬ k < n := fun hlt => h1 (Nat.lt_succ_of_lt hlt)
      have h2 : ¬ k + 1 < n + 1 := fun hlt => h0 (Nat.lt_of_succ_lt_succ hlt)
      simp [h1, h0, h2]

private noncomputable def hNat : SeqNatTrans diag2 diag2 where
  app := fun n => zeroHom (c0Banach n).toArensMichael (c0Banach n).toArensMichael
  naturality := fun n => amhom_ext fun _ => c0seq_ext fun k => by
    change (if k < n + 1 then 0 else (0 : ℝ)) = 0
    split_ifs <;> rfl

/-! ### 7. Equalizer, Monomorphism, and Filtered Colimit Proofs -/

private theorem alpha_isEqualizer_and_mono (n : Nat) :
    IsEqualizer (gNat.app n) (hNat.app n) (alphaNat.app n) ∧ IsMono (alphaNat.app n) := by
  have heq_comm : AMHom.comp (gNat.app n) (alphaNat.app n) =
      AMHom.comp (hNat.app n) (alphaNat.app n) := by
    apply amhom_ext
    intro (t : ℝ)
    apply c0seq_ext
    intro k
    change (if k < n then 0 else
      t * (if k + 1 < n then 0 else (1 / 2 : ℝ) ^ (k + 1)) -
      (1 / 2 : ℝ) * (t * (if k < n then 0 else (1 / 2 : ℝ) ^ k))) = 0
    by_cases hk : k < n
    · simp [hk]
    · have hk1 : ¬ k + 1 < n := fun hlt => hk (Nat.lt_of_succ_lt hlt)
      simp only [hk, hk1, ↓reduceIte]
      ring
  have hIsEq : IsEqualizer (gNat.app n) (hNat.app n) (alphaNat.app n) := by
    refine ⟨heq_comm, fun Z u hu => ?_⟩
    have hrec : ∀ (z : Z.lmc.alg.Carrier) (d : Nat),
        (u.toFun z).val (n + d) = (1 / 2 : ℝ) ^ d * (u.toFun z).val n := by
      intro z d
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep := congrArg (fun φ : AMHom Z (c0Banach n).toArensMichael =>
          (φ.toFun z).val (n + d)) hu
        have hnotlt : ¬ (n + d < n) := Nat.not_lt.mpr (Nat.le_add_right n d)
        change (if n + d < n then 0 else
          (u.toFun z).val (n + d + 1) - (1 / 2 : ℝ) * (u.toFun z).val (n + d)) = 0 at hstep
        rw [if_neg hnotlt] at hstep
        have hsucc : (u.toFun z).val (n + (d + 1)) = (1 / 2 : ℝ) * (u.toFun z).val (n + d) := by
          have : n + (d + 1) = n + d + 1 := by omega
          rw [this]
          linarith
        rw [hsucc, ih]
        ring
    let v : AMHom Z realZeroBanach.toArensMichael :=
      { toFun := fun z => (2 : ℝ) ^ n * (u.toFun z).val n
        map_add := fun x y => by
          have h := congrArg (fun s : C0Seq n => s.val n) (u.map_add x y)
          change (2 : ℝ) ^ n * (u.toFun (Z.lmc.alg.add x y)).val n =
            (2 : ℝ) ^ n * (u.toFun x).val n + (2 : ℝ) ^ n * (u.toFun y).val n
          rw [h]
          change (2 : ℝ) ^ n * ((u.toFun x).val n + (u.toFun y).val n) = _
          ring
        map_smul := fun r x => by
          have h := congrArg (fun s : C0Seq n => s.val n) (u.map_smul r x)
          change (2 : ℝ) ^ n * (u.toFun (Z.lmc.alg.smul r x)).val n =
            r * ((2 : ℝ) ^ n * (u.toFun x).val n)
          rw [h]
          change (2 : ℝ) ^ n * (r * (u.toFun x).val n) = _
          ring
        map_mul := fun x y => by
          have h := congrArg (fun s : C0Seq n => s.val n) (u.map_mul x y)
          change (2 : ℝ) ^ n * (u.toFun (Z.lmc.alg.mul x y)).val n = 0
          rw [h]
          change (2 : ℝ) ^ n * 0 = 0
          ring
        continuous := fun _ => by
          rcases u.continuous () with ⟨F, C, hC, hcont⟩
          refine ⟨F, (2 : ℝ) ^ n * C, mul_nonneg (by positivity) hC, fun z => ?_⟩
          show |(2 : ℝ) ^ n * (u.toFun z).val n| ≤ (2 : ℝ) ^ n * C * finSemiSum Z.lmc F z
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
          have h1 : |(u.toFun z).val n| ≤ supNorm (u.toFun z) := abs_le_supNorm (u.toFun z) n
          have h2 : supNorm (u.toFun z) ≤ C * finSemiSum Z.lmc F z := hcont z
          calc
            (2 : ℝ) ^ n * |(u.toFun z).val n|
                ≤ (2 : ℝ) ^ n * (C * finSemiSum Z.lmc F z) :=
              mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity)
            _ = (2 : ℝ) ^ n * C * finSemiSum Z.lmc F z := (mul_assoc _ _ _).symm }
    refine ⟨v, ?_, ?_⟩
    · apply amhom_ext
      intro z
      apply c0seq_ext
      intro k
      dsimp [AMHom.comp, alphaNat, alphaApp, c0RAlg, eSeq, v]
      by_cases hk : k < n
      · rw [if_pos hk, mul_zero, (u.toFun z).vanish k hk]
      · rw [if_neg hk]
        have hnk : n ≤ k := Nat.le_of_not_lt hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
        rw [hrec z d]
        have hpow : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + d) = (1 / 2 : ℝ) ^ d := by
          rw [pow_add, ← mul_assoc, ← mul_pow]
          norm_num
        calc
          (2 : ℝ) ^ n * (u.toFun z).val n * (1 / 2 : ℝ) ^ (n + d)
              = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + d)) * (u.toFun z).val n := by ring
          _ = (1 / 2 : ℝ) ^ d * (u.toFun z).val n := by rw [hpow]
    · intro w hw
      apply amhom_ext
      intro z
      have hwn := congrArg (fun φ : AMHom Z (c0Banach n).toArensMichael => (φ.toFun z).val n) hw
      let wz : ℝ := w.toFun z
      have hwn' : wz * (if n < n then 0 else (1 / 2 : ℝ) ^ n) = (u.toFun z).val n := hwn
      rw [if_neg (Nat.lt_irrefl n)] at hwn'
      have hpow : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
        rw [← mul_pow]; norm_num
      show wz = (2 : ℝ) ^ n * (u.toFun z).val n
      calc
        wz = wz * 1 := (mul_one _).symm
        _ = wz * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by rw [hpow]
        _ = (2 : ℝ) ^ n * (wz * (1 / 2 : ℝ) ^ n) := by ring
        _ = (2 : ℝ) ^ n * (u.toFun z).val n := by rw [hwn']
  refine ⟨hIsEq, fun Z u₁ u₂ hcomp => ?_⟩
  apply amhom_ext
  intro z
  have h1 := congrArg (fun φ : AMHom Z (c0Banach n).toArensMichael => (φ.toFun z).val n) hcomp
  let a₁ : ℝ := u₁.toFun z
  let a₂ : ℝ := u₂.toFun z
  have h1' : a₁ * (if n < n then 0 else (1 / 2 : ℝ) ^ n) =
      a₂ * (if n < n then 0 else (1 / 2 : ℝ) ^ n) := h1
  rw [if_neg (Nat.lt_irrefl n)] at h1'
  have hne : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
  show a₁ = a₂
  exact mul_right_cancel₀ hne h1'

private def coc1 : SeqCocone diag1 realZeroBanach.toArensMichael where
  inj := fun _ => AMHom.id realZeroBanach.toArensMichael
  comm := fun _ => amhom_ext (fun _ => rfl)

private theorem diag1_isColimit : IsSeqColimit diag1 realZeroBanach.toArensMichael coc1 := by
  intro B other
  have hconst : ∀ n : Nat, other.inj n = other.inj 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      have h := other.comm k
      have h' : other.inj (k + 1) = other.inj k := by
        apply amhom_ext
        intro x
        exact congrArg (fun φ => φ.toFun x) h
      rw [h', ih]
  refine ⟨other.inj 0, fun n => ?_, fun v hv => ?_⟩
  · rw [hconst n]
    exact amhom_ext (fun _ => rfl)
  · have hv0 := hv 0
    apply amhom_ext
    intro x
    exact congrArg (fun φ => φ.toFun x) hv0

private theorem diag2_trans_val {m n : Nat} (h : m ≤ n) (x : C0Seq m) (k : Nat) :
    ((diag2.trans h).toFun x).val k = if k < n then 0 else x.val k := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    simp [SeqDiagram.trans, AMHom.id]
  | succ n ih =>
    by_cases hmeq : m = n + 1
    · subst hmeq
      simp only [SeqDiagram.trans, ↓reduceDIte, AMHom.id]
      by_cases hk : k < n + 1
      · rw [if_pos hk, x.vanish k hk]
      · rw [if_neg hk]
    · have hmn : m ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmeq)
      have hstep : diag2.trans h = AMHom.comp (diag2.step n) (diag2.trans hmn) := by
        conv_lhs => unfold SeqDiagram.trans
        rw [dif_neg hmeq]
      rw [hstep]
      change (if k < n + 1 then 0 else ((diag2.trans hmn).toFun x).val k) =
        if k < n + 1 then 0 else x.val k
      by_cases hk1 : k < n + 1
      · simp [hk1]
      · have hkn : ¬ k < n := fun hlt => hk1 (Nat.lt_succ_of_lt hlt)
        rw [if_neg hk1, if_neg hk1, ih hmn, if_neg hkn]

private theorem seqCocone_trans {D : SeqDiagram} {B : ArensMichaelAlg} (coc : SeqCocone D B)
    {m n : Nat} (h : m ≤ n) : AMHom.comp (coc.inj n) (D.trans h) = coc.inj m := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    apply amhom_ext
    intro x
    simp [SeqDiagram.trans, AMHom.id, AMHom.comp]
  | succ n ih =>
    by_cases hmeq : m = n + 1
    · subst hmeq
      apply amhom_ext
      intro x
      simp [SeqDiagram.trans, AMHom.id, AMHom.comp]
    · have hmn : m ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmeq)
      have hstep : D.trans h = AMHom.comp (D.step n) (D.trans hmn) := by
        conv_lhs => unfold SeqDiagram.trans
        rw [dif_neg hmeq]
      rw [hstep]
      have hassoc : AMHom.comp (coc.inj (n + 1)) (AMHom.comp (D.step n) (D.trans hmn)) =
          AMHom.comp (AMHom.comp (coc.inj (n + 1)) (D.step n)) (D.trans hmn) :=
        amhom_ext (fun _ => rfl)
      rw [hassoc, coc.comm n, ih hmn]

private theorem finSemiSum_c0 (n : Nat) (L : List (diag2.obj n).lmc.Idx) (x : C0Seq n) :
    finSemiSum (diag2.obj n).lmc L x = (L.length : ℝ) * supNorm x := by
  induction L with
  | nil => simp [finSemiSum]
  | cons _ rest ih =>
    simp only [finSemiSum, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    change supNorm x + (rest.map (fun i => ((diag2.obj n).lmc.semi i).toFun x)).sum = _
    rw [ih]
    ring

private theorem diag2_cocone_vanishes (B : ArensMichaelAlg) (coc : SeqCocone diag2 B)
    (n : Nat) (x : C0Seq n) : (coc.inj n).toFun x = B.lmc.alg.zero := by
  apply B.lmc.hausdorff
  intro j
  rcases (coc.inj n).continuous j with ⟨F, C, hC, hcont⟩
  apply real_eq_zero_of_lt_pos ((B.lmc.semi j).nonneg _)
  intro ε hε
  have hKpos : 0 < C * (F.length : ℝ) + 1 := by
    have hlen : (0 : ℝ) ≤ (F.length : ℝ) := Nat.cast_nonneg F.length
    linarith [mul_nonneg hC hlen]
  have hδ : 0 < ε / (C * (F.length : ℝ) + 1) := div_pos hε hKpos
  rcases x.tendsto_zero (ε / (C * (F.length : ℝ) + 1)) hδ with ⟨N, hN⟩
  let m : Nat := max n N
  have hnm : n ≤ m := le_max_left n N
  let xTail : C0Seq n :=
    { val := fun k => if k < m then 0 else x.val k
      vanish := fun k hk => if_pos (lt_of_lt_of_le hk hnm)
      tendsto_zero := fun δ' hδ' => by
        rcases x.tendsto_zero δ' hδ' with ⟨M, hM⟩
        refine ⟨M, fun k hk => ?_⟩
        by_cases hkm : k < m
        · rw [if_pos hkm, abs_zero]; exact hδ'
        · rw [if_neg hkm]; exact hM k hk }
  have htrans_eq : (diag2.trans hnm).toFun x = (diag2.trans hnm).toFun xTail := by
    apply c0seq_ext
    intro k
    rw [diag2_trans_val hnm x k, diag2_trans_val hnm xTail k]
    by_cases hkm : k < m
    · simp [hkm]
    · simp [xTail, hkm]
  have hcoc_eq : (coc.inj n).toFun x = (coc.inj n).toFun xTail := by
    have h1 := congrArg (fun φ => φ.toFun x) (seqCocone_trans coc hnm)
    have h2 := congrArg (fun φ => φ.toFun xTail) (seqCocone_trans coc hnm)
    change (coc.inj m).toFun ((diag2.trans hnm).toFun x) = (coc.inj n).toFun x at h1
    change (coc.inj m).toFun ((diag2.trans hnm).toFun xTail) = (coc.inj n).toFun xTail at h2
    rw [← h1, htrans_eq, h2]
  have hfinSum : finSemiSum (diag2.obj n).lmc F xTail = (F.length : ℝ) * supNorm xTail :=
    finSemiSum_c0 n F xTail
  have htail_norm : supNorm xTail ≤ ε / (C * (F.length : ℝ) + 1) := by
    apply supNorm_le
    intro k
    by_cases hkm : k < m
    · simp only [xTail, hkm, ↓reduceIte, abs_zero]
      exact le_of_lt hδ
    · simp only [xTail, hkm, ↓reduceIte]
      exact le_of_lt (hN k (le_trans (le_max_right n N) (Nat.le_of_not_lt hkm)))
  have hcont_tail := hcont xTail
  rw [← hcoc_eq, hfinSum] at hcont_tail
  have hsn : 0 ≤ supNorm xTail := supNorm_nonneg xTail
  have hmul_le : C * ((F.length : ℝ) * supNorm xTail) ≤
      (C * (F.length : ℝ) + 1) * supNorm xTail := by
    nlinarith
  have hlt_eps : (C * (F.length : ℝ) + 1) * supNorm xTail ≤ ε := by
    calc
      (C * (F.length : ℝ) + 1) * supNorm xTail
          ≤ (C * (F.length : ℝ) + 1) * (ε / (C * (F.length : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left htail_norm (le_of_lt hKpos)
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hKpos)
  have hstrict : supNorm xTail < ε / (C * (F.length : ℝ) + 1) ∨
      C * ((F.length : ℝ) * supNorm xTail) < (C * (F.length : ℝ) + 1) * supNorm xTail := by
    by_cases h0 : supNorm xTail = 0
    · left; rw [h0]; exact hδ
    · right
      have hpos : 0 < supNorm xTail := lt_of_le_of_ne hsn (Ne.symm h0)
      nlinarith
  rcases hstrict with hlt1 | hlt2
  · calc
      (B.lmc.semi j).toFun ((coc.inj n).toFun x)
          ≤ (C * (F.length : ℝ) + 1) * supNorm xTail := le_trans hcont_tail hmul_le
      _ < (C * (F.length : ℝ) + 1) * (ε / (C * (F.length : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hlt1 hKpos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hKpos)
  · exact lt_of_le_of_lt hcont_tail (lt_of_lt_of_le hlt2 hlt_eps)

private noncomputable def coc2 : SeqCocone diag2 unitZeroBanach.toArensMichael where
  inj := fun n => zeroHom (c0Banach n).toArensMichael unitZeroBanach.toArensMichael
  comm := fun _ => amhom_ext (fun _ => rfl)

private theorem diag2_isColimit : IsSeqColimit diag2 unitZeroBanach.toArensMichael coc2 := by
  intro B other
  refine ⟨zeroHom unitZeroBanach.toArensMichael B, fun n => ?_, fun v _ => ?_⟩
  · apply amhom_ext
    intro x
    exact (diag2_cocone_vanishes B other n x).symm
  · apply amhom_ext
    intro x
    cases x
    exact amhom_map_zero v

private theorem part2 :
    ∃ (B₁ B₂ : Nat → BanachAlg)
      (D₁ D₂ : SeqDiagram)
      (α : SeqNatTrans D₁ D₂)
      (g h : SeqNatTrans D₂ D₂)
      (C₁ C₂ : ArensMichaelAlg)
      (coc₁ : SeqCocone D₁ C₁)
      (coc₂ : SeqCocone D₂ C₂),
      (∀ n, D₁.obj n = (B₁ n).toArensMichael) ∧
      (∀ n, D₂.obj n = (B₂ n).toArensMichael) ∧
      (∀ n, IsEqualizer (g.app n) (h.app n) (α.app n) ∧ IsMono (α.app n)) ∧
      IsSeqColimit D₁ C₁ coc₁ ∧
      IsSeqColimit D₂ C₂ coc₂ ∧
      (∃ x y : C₁.lmc.alg.Carrier, x ≠ y) ∧
      (∀ x y : C₂.lmc.alg.Carrier, x = y) ∧
      (∀ u : AMHom C₁ C₂,
        (∀ n, AMHom.comp u (coc₁.inj n) = AMHom.comp (coc₂.inj n) (α.app n)) →
        ¬ IsMono u) ∧
      (∃ e₀ : (D₂.obj 0).lmc.alg.Carrier,
        (∀ n : Nat, (D₂.trans (Nat.zero_le n)).toFun e₀ ≠ (D₂.obj n).lmc.alg.zero) ∧
        (∀ (B : ArensMichaelAlg) (coc : SeqCocone D₂ B),
          (coc.inj 0).toFun e₀ = B.lmc.alg.zero)) := by
  refine ⟨fun _ => realZeroBanach, c0Banach, diag1, diag2, alphaNat, gNat, hNat,
    realZeroBanach.toArensMichael, unitZeroBanach.toArensMichael, coc1, coc2,
    fun _ => rfl, fun _ => rfl, alpha_isEqualizer_and_mono,
    diag1_isColimit, diag2_isColimit,
    (by show ∃ x y : ℝ, x ≠ y; exact ⟨0, 1, zero_ne_one⟩),
    fun _ _ => rfl,
    ?_, ?_⟩
  · intro u _ hmono
    have hcomp : AMHom.comp u (AMHom.id realZeroBanach.toArensMichael) =
        AMHom.comp u (zeroHom realZeroBanach.toArensMichael realZeroBanach.toArensMichael) :=
      amhom_ext fun _ => rfl
    have heq := hmono realZeroBanach.toArensMichael
      (AMHom.id realZeroBanach.toArensMichael)
      (zeroHom realZeroBanach.toArensMichael realZeroBanach.toArensMichael) hcomp
    have h10 : (1 : ℝ) = (0 : ℝ) :=
      congrArg (fun φ => φ.toFun (1 : ℝ)) heq
    exact one_ne_zero h10
  · refine ⟨eSeq 0, fun n hzero => ?_, fun B coc => diag2_cocone_vanishes B coc 0 (eSeq 0)⟩
    have hn := congrArg (fun s : C0Seq n => s.val n) hzero
    rw [diag2_trans_val (Nat.zero_le n) (eSeq 0) n, if_neg (Nat.lt_irrefl n)] at hn
    change (if n < 0 then 0 else (1 / 2 : ℝ) ^ n) = 0 at hn
    rw [if_neg (Nat.not_lt_zero n)] at hn
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    exact ne_of_gt hpos hn

end OMA.S_mo_75007

theorem OMA.solution : type_of% @OMA.S_mo_75007.main :=
  ⟨fun F => OMA.S_mo_75007.hasSmallProduct_all F,
   fun f g => OMA.S_mo_75007.hasEqualizer_all f g,
   OMA.S_mo_75007.part2⟩
