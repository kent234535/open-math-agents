/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import OMAStatements.S_mo_343710

/-!
# Proof of Casson–Gordon's Rational Homology Ball Theorem (`mo-343710`)

Direct proof of the three algebraic-topological steps of Casson–Gordon's theorem:
1. Diagram chase on the Smith short exact sequence over `𝔽₂` (`smith_f2_acyclic`);
2. Lifting mod-2 bounding chains to integral chains and dividing by `2` in torsion-free `ℤ`-chains
   (`mod2_acyclic_to_two_div`);
3. Constructive Gaussian-elimination induction on the number of generators `m` for Nakayama's
   lemma over `ℤ_{(2)}` (`nakayama_odd_annihilator`).
-/

namespace OMA.S_mo_343710

/-! ### Part 1: Smith short exact sequence & `𝔽₂`-acyclicity -/

private theorem f2Add_self {α : Type} (u : α → Bool) : f2Add u u = f2Zero := by
  funext x
  simp [f2Add, f2Zero]

private theorem f2Add_zero {α : Type} (u : α → Bool) : f2Add u f2Zero = u := by
  funext x
  simp [f2Add, f2Zero]

private theorem f2Add_assoc {α : Type} (u v w : α → Bool) :
    f2Add (f2Add u v) w = f2Add u (f2Add v w) := by
  funext x
  simp [f2Add]

private theorem f2Add_comm {α : Type} (u v : α → Bool) :
    f2Add u v = f2Add v u := by
  funext x
  simp [f2Add, Bool.xor_comm]

private theorem addW_zero_left {D F : Type} (u : ChainW D F) : addW zeroW u = u := by
  rcases u with ⟨d, x, y⟩
  simp only [addW, zeroW]
  rw [f2Add_comm f2Zero d, f2Add_zero, f2Add_comm f2Zero x, f2Add_zero,
    f2Add_comm f2Zero y, f2Add_zero]

private theorem addW_cancel_left {D F : Type} (u v : ChainW D F) :
    addW u (addW v u) = v := by
  rcases u with ⟨d₁, x₁, y₁⟩
  rcases v with ⟨d₂, x₂, y₂⟩
  simp only [addW]
  rw [f2Add_comm d₂ d₁, ← f2Add_assoc, f2Add_self, f2Add_comm f2Zero d₂, f2Add_zero,
    f2Add_comm x₂ x₁, ← f2Add_assoc, f2Add_self, f2Add_comm f2Zero x₂, f2Add_zero,
    f2Add_comm y₂ y₁, ← f2Add_assoc, f2Add_self, f2Add_comm f2Zero y₂, f2Add_zero]

private theorem smithProj_add {D F : Type} (u v : ChainW D F) :
    smithProj (addW u v) = f2Add (smithProj u) (smithProj v) := by
  funext x
  simp only [smithProj, addW, f2Add]
  cases u.2.1 x <;> cases v.2.1 x <;> cases u.2.2 x <;> cases v.2.2 x <;> rfl

private theorem smithProj_zero {D F : Type} : smithProj (zeroW : ChainW D F) = f2Zero := by
  funext x
  rfl

private theorem smithTransfer_inj {D F : Type} {b₁ b₂ : ChainB D F}
    (h : smithTransfer b₁ = smithTransfer b₂) : b₁ = b₂ := by
  rcases b₁ with ⟨d₁, x₁⟩
  rcases b₂ with ⟨d₂, x₂⟩
  simp only [smithTransfer, Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2.1

private theorem smithProj_surj {D F : Type} (r : F → Bool) :
    ∃ w : ChainW D F, smithProj w = r := by
  refine ⟨(f2Zero, r, f2Zero), ?_⟩
  exact f2Add_zero r

private theorem smith_exact {D F : Type} (w : ChainW D F)
    (h : smithProj w = f2Zero) : ∃ b : ChainB D F, smithTransfer b = w := by
  rcases w with ⟨d, x, y⟩
  refine ⟨(d, x), ?_⟩
  simp only [smithTransfer, Prod.mk.injEq, true_and]
  funext t
  have ht := congrFun h t
  simp only [smithProj, f2Add, f2Zero] at ht
  cases hx : x t <;> cases hy : y t <;> simp [hx, hy] at ht ⊢

private theorem smith_f2_acyclic
    (D₀ F₀ D₁ F₁ D₂ F₂ : Type)
    (dW₁ : ChainW D₁ F₁ → ChainW D₀ F₀) (dW₂ : ChainW D₂ F₂ → ChainW D₁ F₁)
    (dB₁ : ChainB D₁ F₁ → ChainB D₀ F₀) (dB₂ : ChainB D₂ F₂ → ChainB D₁ F₁)
    (dR₁ : (F₁ → Bool) → (F₀ → Bool)) (dR₂ : (F₂ → Bool) → (F₁ → Bool))
    (hdW₁_add : ∀ u v, dW₁ (addW u v) = addW (dW₁ u) (dW₁ v))
    (hdW₂_add : ∀ u v, dW₂ (addW u v) = addW (dW₂ u) (dW₂ v))
    (hdW_comp : ∀ w, dW₁ (dW₂ w) = zeroW)
    (htr₁ : ∀ b, dW₁ (smithTransfer b) = smithTransfer (dB₁ b))
    (htr₂ : ∀ b, dW₂ (smithTransfer b) = smithTransfer (dB₂ b))
    (hpr₁ : ∀ w, smithProj (dW₁ w) = dR₁ (smithProj w))
    (hpr₂ : ∀ w, smithProj (dW₂ w) = dR₂ (smithProj w))
    (hB_acyc : ∀ b, dB₁ b = zeroB → ∃ b', dB₂ b' = b)
    (hR_acyc : ∀ r, dR₁ r = f2Zero → ∃ r', dR₂ r' = r) :
    ∀ w, dW₁ w = zeroW → ∃ w', dW₂ w' = w := by
  intro w hw
  have hr : dR₁ (smithProj w) = f2Zero := by
    rw [← hpr₁ w, hw, smithProj_zero]
  rcases hR_acyc (smithProj w) hr with ⟨r', hr'⟩
  rcases smithProj_surj (D := D₂) r' with ⟨w₁, hw₁⟩
  let u : ChainW D₁ F₁ := addW w (dW₂ w₁)
  have hu_proj : smithProj u = f2Zero := by
    dsimp only [u]
    rw [smithProj_add, hpr₂, hw₁, hr', f2Add_self]
  rcases smith_exact u hu_proj with ⟨b, hb⟩
  have hb_cyc : dB₁ b = zeroB := by
    apply smithTransfer_inj
    rw [← htr₁ b, hb]
    dsimp only [u]
    rw [hdW₁_add, hw, hdW_comp, addW_zero_left]
    rfl
  rcases hB_acyc b hb_cyc with ⟨b', hb'⟩
  refine ⟨addW w₁ (smithTransfer b'), ?_⟩
  rw [hdW₂_add, htr₂, hb', hb]
  exact addW_cancel_left (dW₂ w₁) w

/-! ### Part 2: Mod-2 acyclicity implies 2-divisibility of `H_k(W; ℤ)` -/

private theorem mod2_acyclic_to_two_div
    (I₀ I₁ I₂ : Type)
    (d₁ : (I₁ → Int) → (I₀ → Int)) (d₂ : (I₂ → Int) → (I₁ → Int))
    (d₁_f2 : (I₁ → Bool) → (I₀ → Bool)) (d₂_f2 : (I₂ → Bool) → (I₁ → Bool))
    (hd₁_add : ∀ u v, d₁ (addIntChain u v) = addIntChain (d₁ u) (d₁ v))
    (hd₁_neg : ∀ u, d₁ (negIntChain u) = negIntChain (d₁ u))
    (hd_comp : ∀ w, d₁ (d₂ w) = zeroIntChain)
    (hmod₁ : ∀ z, mod2Chain (d₁ z) = d₁_f2 (mod2Chain z))
    (hmod₂ : ∀ w, mod2Chain (d₂ w) = d₂_f2 (mod2Chain w))
    (hacyc : ∀ y, d₁_f2 y = f2Zero → ∃ y', d₂_f2 y' = y) :
    ∀ z, d₁ z = zeroIntChain →
      ∃ (w : I₂ → Int) (z' : I₁ → Int),
        d₁ z' = zeroIntChain ∧ ∀ i, z i = d₂ w i + 2 * z' i := by
  intro z hz
  have hzf2 : d₁_f2 (mod2Chain z) = f2Zero := by
    rw [← hmod₁ z, hz]
    funext i
    simp [mod2Chain, zeroIntChain, f2Zero]
  rcases hacyc (mod2Chain z) hzf2 with ⟨y', hy'⟩
  let w : I₂ → Int := fun j => match y' j with | true => 1 | false => 0
  have hw_mod2 : mod2Chain w = y' := by
    funext j
    have haux : ∀ b : Bool, decide ((match b with | true => (1 : Int) | false => 0) % 2 = 1) = b := by
      intro b; cases b <;> rfl
    exact haux (y' j)
  have hcong : ∀ i, (d₂ w i) % 2 = (z i) % 2 := by
    intro i
    have hEq := congrFun (hmod₂ w) i
    rw [hw_mod2, hy'] at hEq
    simp only [mod2Chain] at hEq
    have hmod_w : d₂ w i % 2 = 0 ∨ d₂ w i % 2 = 1 := by omega
    have hmod_z : z i % 2 = 0 ∨ z i % 2 = 1 := by omega
    rcases hmod_w with hw0 | hw1 <;> rcases hmod_z with hz0 | hz1
    · omega
    · simp [hw0, hz1] at hEq
    · simp [hw1, hz0] at hEq
    · omega
  let z' : I₁ → Int := fun i => (z i - d₂ w i) / 2
  have hdecomp : ∀ i, z i = d₂ w i + 2 * z' i := by
    intro i
    have hc := hcong i
    dsimp only [z']
    omega
  have h2z' : addIntChain z' z' = addIntChain z (negIntChain (d₂ w)) := by
    funext i
    have hd := hdecomp i
    simp only [addIntChain, negIntChain]
    omega
  have hz'_cyc : d₁ z' = zeroIntChain := by
    funext i
    have hadd := congrFun (hd₁_add z' z') i
    rw [h2z', hd₁_add, hd₁_neg, hz, hd_comp] at hadd
    simp only [addIntChain, negIntChain, zeroIntChain] at hadd ⊢
    omega
  exact ⟨w, z', hz'_cyc, hdecomp⟩

/-! ### Part 3: Nakayama odd-order annihilator for 2-divisible finitely generated homology -/

private theorem B_smul_nat {I : Type} (B : (I → Int) → Prop)
    (h0 : B zeroIntChain)
    (hadd : ∀ u v, B u → B v → B (addIntChain u v))
    (u : I → Int) (hu : B u) :
    ∀ n : Nat, B (smulIntChain (n : Int) u) := by
  intro n
  induction n with
  | zero =>
    have heq : smulIntChain ((0 : Nat) : Int) u = zeroIntChain := by
      funext i
      simp [smulIntChain, zeroIntChain]
    rw [heq]
    exact h0
  | succ n ih =>
    have heq : smulIntChain ((n + 1 : Nat) : Int) u =
        addIntChain (smulIntChain (n : Int) u) u := by
      funext i
      simp only [smulIntChain, addIntChain]
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    rw [heq]
    exact hadd _ _ ih hu

private theorem B_smul {I : Type} (B : (I → Int) → Prop)
    (h0 : B zeroIntChain)
    (hadd : ∀ u v, B u → B v → B (addIntChain u v))
    (hneg : ∀ u, B u → B (negIntChain u))
    (k : Int) (u : I → Int) (hu : B u) :
    B (smulIntChain k u) := by
  match k with
  | Int.ofNat n => exact B_smul_nat B h0 hadd u hu n
  | Int.negSucc n =>
    have heq : smulIntChain (Int.negSucc n) u =
        negIntChain (smulIntChain ((n + 1 : Nat) : Int) u) := by
      funext i
      simp only [smulIntChain, negIntChain, Int.negSucc_eq, Int.natCast_add, Int.natCast_one,
        Int.neg_mul]
    rw [heq]
    exact hneg _ (B_smul_nat B h0 hadd u hu (n + 1))

private theorem B_intLinComb {I : Type} (B : (I → Int) → Prop)
    (h0 : B zeroIntChain)
    (hadd : ∀ u v, B u → B v → B (addIntChain u v))
    (hneg : ∀ u, B u → B (negIntChain u))
    (c : Nat → Int) (g : Nat → (I → Int)) (m : Nat)
    (hg : ∀ j, j < m → B (g j)) :
    B (intLinComb c g m) := by
  induction m with
  | zero => exact h0
  | succ m ih =>
    simp only [intLinComb]
    exact hadd _ _ (ih (fun j hj => hg j (by omega)))
      (B_smul B h0 hadd hneg (c m) (g m) (hg m (by omega)))

private theorem intLinComb_linear {I : Type} (a b : Int) (c₁ c₂ : Nat → Int)
    (g : Nat → (I → Int)) (m : Nat) (x : I) :
    intLinComb (fun j => a * c₁ j + b * c₂ j) g m x =
    a * intLinComb c₁ g m x + b * intLinComb c₂ g m x := by
  induction m with
  | zero =>
    simp [intLinComb, zeroIntChain]
  | succ m ih =>
    simp only [intLinComb, addIntChain, smulIntChain, ih]
    rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc]
    omega

private theorem intLinComb_smul_arg {I : Type} (a : Int) (c : Nat → Int)
    (g : Nat → (I → Int)) (m : Nat) (x : I) :
    intLinComb c (fun j => smulIntChain a (g j)) m x = a * intLinComb c g m x := by
  induction m with
  | zero =>
    simp [intLinComb, zeroIntChain]
  | succ m ih =>
    simp only [intLinComb, addIntChain, smulIntChain, ih]
    rw [Int.mul_add, Int.mul_left_comm (c m) a (g m x)]

private theorem odd_mul_odd {a b : Int} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b) % 2 = 1 := by
  rw [Int.mul_emod, ha, hb]
  rfl

private theorem nakayama_odd_aux {I : Type} (B : (I → Int) → Prop)
    (h0 : B zeroIntChain)
    (hadd : ∀ u v, B u → B v → B (addIntChain u v))
    (hneg : ∀ u, B u → B (negIntChain u)) :
    ∀ (m : Nat) (D : Int) (g : Nat → (I → Int)) (c : Nat → Nat → Int),
      D % 2 = 1 →
      (∀ i, i < m →
        B (addIntChain (smulIntChain D (g i))
          (negIntChain (smulIntChain 2 (intLinComb (c i) g m))))) →
      ∃ N : Int, N % 2 = 1 ∧ ∀ i, i < m → B (smulIntChain N (g i)) := by
  intro m
  induction m with
  | zero =>
    intro D g c _ _
    refine ⟨1, rfl, ?_⟩
    intro i hi
    omega
  | succ m ih =>
    intro D g c hD hrel
    let D' : Int := D - 2 * c m m
    have hD' : D' % 2 = 1 := by
      dsimp only [D']
      omega
    have hD2 : (D' * D) % 2 = 1 := odd_mul_odd hD' hD
    have hm_raw := hrel m (Nat.lt_succ_self m)
    have hm_eq :
        addIntChain (smulIntChain D (g m))
          (negIntChain (smulIntChain 2 (intLinComb (c m) g (m + 1)))) =
        addIntChain (smulIntChain D' (g m))
          (negIntChain (smulIntChain 2 (intLinComb (c m) g m))) := by
      funext x
      simp only [addIntChain, negIntChain, smulIntChain, intLinComb, D']
      rw [Int.sub_mul, Int.mul_add, Int.mul_assoc]
      omega
    have hm : B (addIntChain (smulIntChain D' (g m))
        (negIntChain (smulIntChain 2 (intLinComb (c m) g m)))) := by
      rw [← hm_eq]
      exact hm_raw
    let c' : Nat → Nat → Int := fun i j => D' * c i j + (2 * c i m) * c m j
    have hrel' : ∀ i, i < m →
        B (addIntChain (smulIntChain (D' * D) (g i))
          (negIntChain (smulIntChain 2 (intLinComb (c' i) g m)))) := by
      intro i hi
      have h1 := B_smul B h0 hadd hneg D' _ (hrel i (by omega))
      have h2 := B_smul B h0 hadd hneg (2 * c i m) _ hm
      have hsum := hadd _ _ h1 h2
      have hsum_eq :
          addIntChain
            (smulIntChain D' (addIntChain (smulIntChain D (g i))
              (negIntChain (smulIntChain 2 (intLinComb (c i) g (m + 1))))))
            (smulIntChain (2 * c i m) (addIntChain (smulIntChain D' (g m))
              (negIntChain (smulIntChain 2 (intLinComb (c m) g m))))) =
          addIntChain (smulIntChain (D' * D) (g i))
            (negIntChain (smulIntChain 2 (intLinComb (c' i) g m))) := by
        funext x
        simp only [addIntChain, negIntChain, smulIntChain, intLinComb]
        have hlin := intLinComb_linear D' (2 * c i m) (c i) (c m) g m x
        dsimp only [c']
        rw [hlin]
        have hc1 : D' * (D * g i x) = D' * D * g i x := (Int.mul_assoc D' D (g i x)).symm
        have hc2 : D' * (2 * (c i m * g m x)) = 2 * c i m * (D' * g m x) := by
          rw [Int.mul_left_comm D' 2, Int.mul_left_comm D' (c i m), ← Int.mul_assoc 2 (c i m)]
        have hc3 : D' * (2 * intLinComb (c i) g m x) =
            2 * (D' * intLinComb (c i) g m x) := by
          rw [Int.mul_left_comm]
        have hc4 : 2 * c i m * (2 * intLinComb (c m) g m x) =
            2 * (2 * c i m * intLinComb (c m) g m x) := by
          rw [Int.mul_left_comm]
        rw [Int.mul_add, Int.mul_neg, Int.mul_add 2, Int.mul_add D',
          Int.mul_add (2 * c i m), Int.mul_neg, Int.mul_add 2, hc1, hc2, hc3, hc4]
        omega
      rw [← hsum_eq]
      exact hsum
    rcases ih (D' * D) g c' hD2 hrel' with ⟨N₀, hN₀, hN₀g⟩
    have hcomb : B (smulIntChain N₀ (smulIntChain 2 (intLinComb (c m) g m))) := by
      have hBcomb := B_intLinComb B h0 hadd hneg (fun j => 2 * c m j)
        (fun j => smulIntChain N₀ (g j)) m hN₀g
      have heq :
          intLinComb (fun j => 2 * c m j) (fun j => smulIntChain N₀ (g j)) m =
          smulIntChain N₀ (smulIntChain 2 (intLinComb (c m) g m)) := by
        funext x
        rw [intLinComb_smul_arg]
        have h2 := intLinComb_linear 2 0 (c m) (fun _ => 0) g m x
        have h2' : intLinComb (fun j => 2 * c m j) g m x = 2 * intLinComb (c m) g m x := by
          have hfun : (fun j => 2 * c m j) = (fun j => 2 * c m j + 0 * (0 : Int)) := by
            funext j; simp
          rw [hfun, h2, Int.zero_mul, Int.add_zero]
        simp only [smulIntChain]
        rw [h2']
      rw [← heq]
      exact hBcomb
    have hN₀m : B (smulIntChain (N₀ * D') (g m)) := by
      have h1 := B_smul B h0 hadd hneg N₀ _ hm
      have hsum := hadd _ _ h1 hcomb
      have heq :
          addIntChain
            (smulIntChain N₀ (addIntChain (smulIntChain D' (g m))
              (negIntChain (smulIntChain 2 (intLinComb (c m) g m)))))
            (smulIntChain N₀ (smulIntChain 2 (intLinComb (c m) g m))) =
          smulIntChain (N₀ * D') (g m) := by
        funext x
        simp only [addIntChain, negIntChain, smulIntChain]
        rw [Int.mul_add, Int.mul_neg, Int.mul_assoc]
        omega
      rw [← heq]
      exact hsum
    refine ⟨N₀ * D', odd_mul_odd hN₀ hD', ?_⟩
    intro i hi
    if him : i < m then
      have h1 := B_smul B h0 hadd hneg D' _ (hN₀g i him)
      have heq : smulIntChain D' (smulIntChain N₀ (g i)) = smulIntChain (N₀ * D') (g i) := by
        funext x
        simp only [smulIntChain]
        rw [← Int.mul_assoc, Int.mul_comm D' N₀]
      rw [← heq]
      exact h1
    else
      have hieq : i = m := by omega
      subst hieq
      exact hN₀m

private theorem nakayama_odd_annihilator
    (I : Type) (B : (I → Int) → Prop) (m : Nat) (g : Nat → (I → Int))
    (c : Nat → Nat → Int)
    (h0 : B zeroIntChain)
    (hadd : ∀ u v, B u → B v → B (addIntChain u v))
    (hneg : ∀ u, B u → B (negIntChain u))
    (hrel : ∀ i, i < m →
      B (addIntChain (g i) (negIntChain (smulIntChain 2 (intLinComb (c i) g m))))) :
    ∃ N : Int, N % 2 = 1 ∧ ∀ i, i < m → B (smulIntChain N (g i)) := by
  apply nakayama_odd_aux B h0 hadd hneg m 1 g c rfl
  intro i hi
  have heq : smulIntChain 1 (g i) = g i := by
    funext x
    simp [smulIntChain]
  rw [heq]
  exact hrel i hi

end OMA.S_mo_343710

theorem OMA.solution : type_of% @OMA.S_mo_343710.main :=
  ⟨OMA.S_mo_343710.smith_f2_acyclic,
   OMA.S_mo_343710.mod2_acyclic_to_two_div,
   OMA.S_mo_343710.nakayama_odd_annihilator⟩
