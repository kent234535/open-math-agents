import OMAStatements.S_mo_360904
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_360904

namespace OMA.P_mo_360904

/-! ### Part 1: Abelianization, subgroup structure, and permutation homomorphism -/

private theorem abVec_one (g p : ℕ) (s : SurfaceGen g p) :
    abVec g p 1 s = 0 := by
  unfold abVec
  rw [map_one]
  rfl

private theorem abVec_mul (g p : ℕ) (u v : SurfacePi1 g p) (s : SurfaceGen g p) :
    abVec g p (u * v) s = abVec g p u s + abVec g p v s := by
  unfold abVec
  rw [map_mul, toAdd_mul]
  rfl

private theorem abVec_inv (g p : ℕ) (u : SurfacePi1 g p) (s : SurfaceGen g p) :
    abVec g p u⁻¹ s = -abVec g p u s := by
  unfold abVec
  rw [map_inv, toAdd_inv]
  rfl

private theorem abVec_of (g p : ℕ) (t s : SurfaceGen g p) :
    abVec g p (FreeGroup.of t) s = if s = t then 1 else 0 := by
  unfold abVec abHom
  rw [FreeGroup.lift_apply_of]
  rfl

private theorem abVec_conj (g p : ℕ) (w u : SurfacePi1 g p) (s : SurfaceGen g p) :
    abVec g p (w * u * w⁻¹) s = abVec g p u s := by
  rw [abVec_mul, abVec_mul, abVec_inv]
  ring

private theorem inducesPerm_unique (g p : ℕ) (φ : MulAut (SurfacePi1 g p))
    (σ τ : Equiv.Perm (Fin p)) (hσ : InducesPerm g p φ σ) (hτ : InducesPerm g p φ τ) :
    σ = τ := by
  ext i
  rcases hσ i with ⟨u, hu⟩
  rcases hτ i with ⟨v, hv⟩
  have heq : u * genX g p (σ i) * u⁻¹ = v * genX g p (τ i) * v⁻¹ := hu.symm.trans hv
  have hab := congrArg (fun z => abVec g p z (.x (σ i))) heq
  rw [abVec_conj, abVec_conj] at hab
  unfold genX at hab
  rw [abVec_of, abVec_of, if_pos rfl] at hab
  by_contra hne
  have hne' : SurfaceGen.x (g := g) (σ i) ≠ SurfaceGen.x (g := g) (τ i) := by
    intro h
    exact hne (congrArg Fin.val (SurfaceGen.x.inj h))
  rw [if_neg hne'] at hab
  exact one_ne_zero hab

private theorem inducesPerm_one (g p : ℕ) :
    InducesPerm g p 1 1 := by
  intro i
  refine ⟨1, ?_⟩
  simp

private theorem inducesPerm_mul (g p : ℕ) (φ ψ : MulAut (SurfacePi1 g p))
    (σ τ : Equiv.Perm (Fin p)) (hσ : InducesPerm g p φ σ) (hτ : InducesPerm g p ψ τ) :
    InducesPerm g p (φ * ψ) (σ * τ) := by
  intro i
  rcases hτ i with ⟨v, hv⟩
  rcases hσ (τ i) with ⟨u, hu⟩
  refine ⟨φ v * u, ?_⟩
  change φ (ψ (genX g p i)) = (φ v * u) * genX g p (σ (τ i)) * (φ v * u)⁻¹
  rw [hv, map_mul, map_mul, map_inv, hu]
  group

private theorem inducesPerm_inv (g p : ℕ) (φ : MulAut (SurfacePi1 g p))
    (σ : Equiv.Perm (Fin p)) (hσ : InducesPerm g p φ σ) :
    InducesPerm g p φ⁻¹ σ⁻¹ := by
  intro i
  rcases hσ (σ⁻¹ i) with ⟨u, hu⟩
  have hσi : σ (σ⁻¹ i) = i := Equiv.apply_symm_apply σ i
  rw [hσi] at hu
  refine ⟨φ⁻¹ u⁻¹, ?_⟩
  have h1 : φ⁻¹ (φ (genX g p (σ⁻¹ i))) = φ⁻¹ (u * genX g p i * u⁻¹) := congrArg (fun z => φ⁻¹ z) hu
  have h2 : genX g p (σ⁻¹ i) = φ⁻¹ u * φ⁻¹ (genX g p i) * (φ⁻¹ u)⁻¹ := by
    simpa [map_mul, map_inv] using h1
  calc
    φ⁻¹ (genX g p i) = (φ⁻¹ u)⁻¹ * (φ⁻¹ u * φ⁻¹ (genX g p i) * (φ⁻¹ u)⁻¹) * φ⁻¹ u := by group
    _ = (φ⁻¹ u)⁻¹ * genX g p (σ⁻¹ i) * φ⁻¹ u := by rw [← h2]
    _ = φ⁻¹ u⁻¹ * genX g p (σ⁻¹ i) * (φ⁻¹ u⁻¹)⁻¹ := by rw [map_inv]; group

private theorem modImage_one (g p : ℕ) :
    (1 : MulAut (SurfacePi1 g p)) ∈ ModImageCarrier g p :=
  ⟨rfl, 1, inducesPerm_one g p⟩

private theorem modImage_mul (g p : ℕ) (φ ψ : MulAut (SurfacePi1 g p))
    (hφ : φ ∈ ModImageCarrier g p) (hψ : ψ ∈ ModImageCarrier g p) :
    φ * ψ ∈ ModImageCarrier g p := by
  rcases hφ with ⟨hbφ, σ, hσ⟩
  rcases hψ with ⟨hbψ, τ, hτ⟩
  refine ⟨?_, σ * τ, inducesPerm_mul g p φ ψ σ τ hσ hτ⟩
  change φ (ψ (boundaryElem g p)) = boundaryElem g p
  rw [hbψ, hbφ]

private theorem modImage_inv (g p : ℕ) (φ : MulAut (SurfacePi1 g p))
    (hφ : φ ∈ ModImageCarrier g p) :
    φ⁻¹ ∈ ModImageCarrier g p := by
  rcases hφ with ⟨hbφ, σ, hσ⟩
  refine ⟨?_, σ⁻¹, inducesPerm_inv g p φ σ hσ⟩
  change φ⁻¹ (boundaryElem g p) = boundaryElem g p
  have h := congrArg (fun z => φ⁻¹ z) hbφ
  simpa using h.symm

private theorem pmodImage_one (g p : ℕ) :
    (1 : MulAut (SurfacePi1 g p)) ∈ PModImageCarrier g p :=
  ⟨rfl, inducesPerm_one g p⟩

private theorem pmodImage_mul (g p : ℕ) (φ ψ : MulAut (SurfacePi1 g p))
    (hφ : φ ∈ PModImageCarrier g p) (hψ : ψ ∈ PModImageCarrier g p) :
    φ * ψ ∈ PModImageCarrier g p := by
  rcases hφ with ⟨hbφ, hσ⟩
  rcases hψ with ⟨hbψ, hτ⟩
  refine ⟨?_, ?_⟩
  · change φ (ψ (boundaryElem g p)) = boundaryElem g p
    rw [hbψ, hbφ]
  · simpa using inducesPerm_mul g p φ ψ 1 1 hσ hτ

private theorem pmodImage_inv (g p : ℕ) (φ : MulAut (SurfacePi1 g p))
    (hφ : φ ∈ PModImageCarrier g p) :
    φ⁻¹ ∈ PModImageCarrier g p := by
  rcases hφ with ⟨hbφ, hσ⟩
  refine ⟨?_, ?_⟩
  · change φ⁻¹ (boundaryElem g p) = boundaryElem g p
    have h := congrArg (fun z => φ⁻¹ z) hbφ
    simpa using h.symm
  · simpa using inducesPerm_inv g p φ 1 hσ

private theorem pmodImage_subset (g p : ℕ) :
    PModImageCarrier g p ⊆ ModImageCarrier g p :=
  fun _ h => ⟨h.1, 1, h.2⟩

/-! ### Part 2: Artin braid automorphisms, braid relations, handle twists, and boundary twist -/

private theorem artinBraidFwd_a (g p k : ℕ) (hk : k + 1 < p) (j : Fin g) :
    artinBraidFwd g p k hk (genA g p j) = genA g p j := by
  unfold artinBraidFwd genA
  rw [FreeGroup.lift_apply_of]

private theorem artinBraidFwd_b (g p k : ℕ) (hk : k + 1 < p) (j : Fin g) :
    artinBraidFwd g p k hk (genB g p j) = genB g p j := by
  unfold artinBraidFwd genB
  rw [FreeGroup.lift_apply_of]

private theorem artinBraidFwd_x_eq (g p k : ℕ) (hk : k + 1 < p) :
    artinBraidFwd g p k hk (genX g p ⟨k, Nat.lt_of_succ_lt hk⟩) =
      genX g p ⟨k, Nat.lt_of_succ_lt hk⟩ * genX g p ⟨k + 1, hk⟩ *
        (genX g p ⟨k, Nat.lt_of_succ_lt hk⟩)⁻¹ := by
  unfold artinBraidFwd genX
  rw [FreeGroup.lift_apply_of]
  simp

private theorem artinBraidFwd_x_succ (g p k : ℕ) (hk : k + 1 < p) :
    artinBraidFwd g p k hk (genX g p ⟨k + 1, hk⟩) =
      genX g p ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  unfold artinBraidFwd genX
  rw [FreeGroup.lift_apply_of]
  simp

private theorem artinBraidFwd_x_ne (g p k : ℕ) (hk : k + 1 < p) (i : Fin p)
    (h1 : i.1 ≠ k) (h2 : i.1 ≠ k + 1) :
    artinBraidFwd g p k hk (genX g p i) = genX g p i := by
  unfold artinBraidFwd genX
  rw [FreeGroup.lift_apply_of]
  simp [h1, h2]

private theorem artinBraidInv_a (g p k : ℕ) (hk : k + 1 < p) (j : Fin g) :
    artinBraidInv g p k hk (genA g p j) = genA g p j := by
  unfold artinBraidInv genA
  rw [FreeGroup.lift_apply_of]

private theorem artinBraidInv_b (g p k : ℕ) (hk : k + 1 < p) (j : Fin g) :
    artinBraidInv g p k hk (genB g p j) = genB g p j := by
  unfold artinBraidInv genB
  rw [FreeGroup.lift_apply_of]

private theorem artinBraidInv_x_eq (g p k : ℕ) (hk : k + 1 < p) :
    artinBraidInv g p k hk (genX g p ⟨k, Nat.lt_of_succ_lt hk⟩) =
      genX g p ⟨k + 1, hk⟩ := by
  unfold artinBraidInv genX
  rw [FreeGroup.lift_apply_of]
  simp

private theorem artinBraidInv_x_succ (g p k : ℕ) (hk : k + 1 < p) :
    artinBraidInv g p k hk (genX g p ⟨k + 1, hk⟩) =
      (genX g p ⟨k + 1, hk⟩)⁻¹ * genX g p ⟨k, Nat.lt_of_succ_lt hk⟩ * genX g p ⟨k + 1, hk⟩ := by
  unfold artinBraidInv genX
  rw [FreeGroup.lift_apply_of]
  simp

private theorem artinBraidInv_x_ne (g p k : ℕ) (hk : k + 1 < p) (i : Fin p)
    (h1 : i.1 ≠ k) (h2 : i.1 ≠ k + 1) :
    artinBraidInv g p k hk (genX g p i) = genX g p i := by
  unfold artinBraidInv genX
  rw [FreeGroup.lift_apply_of]
  simp [h1, h2]

private def artinBraidAut (g p k : ℕ) (hk : k + 1 < p) : MulAut (SurfacePi1 g p) where
  toFun := artinBraidFwd g p k hk
  invFun := artinBraidInv g p k hk
  map_mul' := (artinBraidFwd g p k hk).map_mul
  left_inv := by
    have hcomp : (artinBraidInv g p k hk).comp (artinBraidFwd g p k hk) = MonoidHom.id _ := by
      ext s
      cases s with
      | a j =>
        change artinBraidInv g p k hk (artinBraidFwd g p k hk (genA g p j)) = genA g p j
        rw [artinBraidFwd_a, artinBraidInv_a]
      | b j =>
        change artinBraidInv g p k hk (artinBraidFwd g p k hk (genB g p j)) = genB g p j
        rw [artinBraidFwd_b, artinBraidInv_b]
      | x i =>
        change artinBraidInv g p k hk (artinBraidFwd g p k hk (genX g p i)) = genX g p i
        by_cases h1 : i.1 = k
        · have hi : i = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext h1
          subst hi
          rw [artinBraidFwd_x_eq, map_mul, map_mul, map_inv, artinBraidInv_x_eq, artinBraidInv_x_succ]
          group
        · by_cases h2 : i.1 = k + 1
          · have hi : i = ⟨k + 1, hk⟩ := Fin.ext h2
            subst hi
            rw [artinBraidFwd_x_succ, artinBraidInv_x_eq]
          · rw [artinBraidFwd_x_ne g p k hk i h1 h2, artinBraidInv_x_ne g p k hk i h1 h2]
    intro w
    exact DFunLike.congr_fun hcomp w
  right_inv := by
    have hcomp : (artinBraidFwd g p k hk).comp (artinBraidInv g p k hk) = MonoidHom.id _ := by
      ext s
      cases s with
      | a j =>
        change artinBraidFwd g p k hk (artinBraidInv g p k hk (genA g p j)) = genA g p j
        rw [artinBraidInv_a, artinBraidFwd_a]
      | b j =>
        change artinBraidFwd g p k hk (artinBraidInv g p k hk (genB g p j)) = genB g p j
        rw [artinBraidInv_b, artinBraidFwd_b]
      | x i =>
        change artinBraidFwd g p k hk (artinBraidInv g p k hk (genX g p i)) = genX g p i
        by_cases h1 : i.1 = k
        · have hi : i = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext h1
          subst hi
          rw [artinBraidInv_x_eq, artinBraidFwd_x_succ]
        · by_cases h2 : i.1 = k + 1
          · have hi : i = ⟨k + 1, hk⟩ := Fin.ext h2
            subst hi
            rw [artinBraidInv_x_succ, map_mul, map_mul, map_inv, artinBraidFwd_x_succ, artinBraidFwd_x_eq]
            group
          · rw [artinBraidInv_x_ne g p k hk i h1 h2, artinBraidFwd_x_ne g p k hk i h1 h2]
    intro w
    exact DFunLike.congr_fun hcomp w

private theorem list_prod_ofFn_succ {G : Type*} [Monoid G] {n : ℕ} (f : Fin (n + 1) → G) :
    (List.ofFn f).prod = (List.ofFn (fun i : Fin n => f i.castSucc)).prod * f (Fin.last n) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

private theorem artinBraidFwd_genusPart (g p k : ℕ) (hk : k + 1 < p) :
    artinBraidFwd g p k hk (genusPart g p) = genusPart g p := by
  unfold genusPart
  rw [map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  change artinBraidFwd g p k hk (comm (genA g p j) (genB g p j)) = comm (genA g p j) (genB g p j)
  unfold S_mo_360904.comm
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, artinBraidFwd_a, artinBraidFwd_b]

private theorem artinBraidFwd_punctureTail (g p k : ℕ) (hk : k + 1 < p) :
    ∀ (d : ℕ) (hd : k + 2 + d ≤ p),
      artinBraidFwd g p k hk
        (List.ofFn fun i : Fin (k + 2 + d) => genX g p ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩).prod =
        (List.ofFn fun i : Fin (k + 2 + d) => genX g p ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩).prod := by
  intro d
  induction d with
  | zero =>
    intro hd
    have hpref : artinBraidFwd g p k hk
        (List.ofFn fun i : Fin k => genX g p ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩).prod =
        (List.ofFn fun i : Fin k => genX g p ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩).prod := by
      rw [map_list_prod, List.map_ofFn]
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext i
      exact artinBraidFwd_x_ne g p k hk ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩
        (by dsimp; omega) (by dsimp; omega)
    rw [list_prod_ofFn_succ, list_prod_ofFn_succ]
    rw [map_mul, map_mul]
    simp only [Fin.castSucc, Fin.last, Fin.val_castAdd]
    rw [hpref, mul_assoc, mul_assoc]
    congr 1
    rw [artinBraidFwd_x_eq, artinBraidFwd_x_succ]
    group
  | succ m ih =>
    intro hd
    have hprev := ih (Nat.le_of_succ_le hd)
    change artinBraidFwd g p k hk
        (List.ofFn fun i : Fin ((k + 2 + m) + 1) =>
          genX g p ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩).prod =
        (List.ofFn fun i : Fin ((k + 2 + m) + 1) =>
          genX g p ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩).prod
    rw [list_prod_ofFn_succ, map_mul]
    simp only [Fin.castSucc, Fin.last, Fin.val_castAdd]
    have hlast : artinBraidFwd g p k hk (genX g p ⟨k + 2 + m, by omega⟩) =
        genX g p ⟨k + 2 + m, by omega⟩ :=
      artinBraidFwd_x_ne g p k hk ⟨k + 2 + m, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    rw [hprev, hlast]

private theorem artinBraidFwd_puncturePart (g p k : ℕ) (hk : k + 1 < p) :
    artinBraidFwd g p k hk (puncturePart g p) = puncturePart g p := by
  have h := artinBraidFwd_punctureTail g p k hk (p - (k + 2)) (by omega)
  have hL : (List.ofFn fun i : Fin (k + 2 + (p - (k + 2))) =>
      genX g p ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩) =
      List.ofFn (fun i : Fin p => genX g p i) := by
    apply List.ext_getElem
    · simp; omega
    · intro n hn _
      simp
  unfold puncturePart
  rw [← hL]
  exact h

private theorem artinBraidAut_inducesPerm (g p k : ℕ) (hk : k + 1 < p) :
    InducesPerm g p (artinBraidAut g p k hk)
      (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩) := by
  intro i
  change ∃ w, artinBraidFwd g p k hk (genX g p i) =
    w * genX g p (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ i) * w⁻¹
  by_cases h1 : i.1 = k
  · have hi : i = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext h1
    subst hi
    refine ⟨genX g p ⟨k, Nat.lt_of_succ_lt hk⟩, ?_⟩
    rw [Equiv.swap_apply_left, artinBraidFwd_x_eq]
  · by_cases h2 : i.1 = k + 1
    · have hi : i = ⟨k + 1, hk⟩ := Fin.ext h2
      subst hi
      refine ⟨1, ?_⟩
      rw [Equiv.swap_apply_right, artinBraidFwd_x_succ]
      simp
    · refine ⟨1, ?_⟩
      have hne1 : i ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := fun h => h1 (congrArg Fin.val h)
      have hne2 : i ≠ ⟨k + 1, hk⟩ := fun h => h2 (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, artinBraidFwd_x_ne g p k hk i h1 h2]
      simp

private theorem artinBraidAut_mem (g p k : ℕ) (hk : k + 1 < p) :
    artinBraidAut g p k hk ∈ ModImageCarrier g p := by
  refine ⟨?_, Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩, artinBraidAut_inducesPerm g p k hk⟩
  change artinBraidFwd g p k hk (genusPart g p * puncturePart g p) = genusPart g p * puncturePart g p
  rw [map_mul, artinBraidFwd_genusPart, artinBraidFwd_puncturePart]

private theorem artinBraidAut_sq_mem (g p k : ℕ) (hk : k + 1 < p) :
    artinBraidAut g p k hk * artinBraidAut g p k hk ∈ PModImageCarrier g p := by
  have hm := artinBraidAut_mem g p k hk
  have hp := inducesPerm_mul g p _ _ _ _ (artinBraidAut_inducesPerm g p k hk)
    (artinBraidAut_inducesPerm g p k hk)
  rw [Equiv.swap_mul_self] at hp
  exact ⟨(modImage_mul g p _ _ hm hm).1, hp⟩

private theorem artinBraid_far_comm (g p k l : ℕ) (hk : k + 1 < p) (hl : l + 1 < p)
    (hkl : k + 2 ≤ l) :
    (artinBraidFwd g p k hk).comp (artinBraidFwd g p l hl) =
      (artinBraidFwd g p l hl).comp (artinBraidFwd g p k hk) := by
  ext s
  cases s with
  | a j =>
    change artinBraidFwd g p k hk (artinBraidFwd g p l hl (genA g p j)) =
      artinBraidFwd g p l hl (artinBraidFwd g p k hk (genA g p j))
    simp only [artinBraidFwd_a]
  | b j =>
    change artinBraidFwd g p k hk (artinBraidFwd g p l hl (genB g p j)) =
      artinBraidFwd g p l hl (artinBraidFwd g p k hk (genB g p j))
    simp only [artinBraidFwd_b]
  | x i =>
    change artinBraidFwd g p k hk (artinBraidFwd g p l hl (genX g p i)) =
      artinBraidFwd g p l hl (artinBraidFwd g p k hk (genX g p i))
    by_cases hik : i.1 = k
    · have hi : i = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext hik
      subst hi
      rw [artinBraidFwd_x_ne g p l hl ⟨k, Nat.lt_of_succ_lt hk⟩ (by dsimp; omega) (by dsimp; omega),
          artinBraidFwd_x_eq]
      rw [map_mul, map_mul, map_inv]
      rw [artinBraidFwd_x_ne g p l hl ⟨k, Nat.lt_of_succ_lt hk⟩ (by dsimp; omega) (by dsimp; omega),
          artinBraidFwd_x_ne g p l hl ⟨k + 1, hk⟩ (by dsimp; omega) (by dsimp; omega)]
    · by_cases hik1 : i.1 = k + 1
      · have hi : i = ⟨k + 1, hk⟩ := Fin.ext hik1
        subst hi
        rw [artinBraidFwd_x_ne g p l hl ⟨k + 1, hk⟩ (by dsimp; omega) (by dsimp; omega),
            artinBraidFwd_x_succ]
        rw [artinBraidFwd_x_ne g p l hl ⟨k, Nat.lt_of_succ_lt hk⟩ (by dsimp; omega) (by dsimp; omega)]
      · by_cases hil : i.1 = l
        · have hi : i = ⟨l, Nat.lt_of_succ_lt hl⟩ := Fin.ext hil
          subst hi
          rw [artinBraidFwd_x_ne g p k hk ⟨l, Nat.lt_of_succ_lt hl⟩ (by dsimp; omega) (by dsimp; omega),
              artinBraidFwd_x_eq]
          rw [map_mul, map_mul, map_inv]
          rw [artinBraidFwd_x_ne g p k hk ⟨l, Nat.lt_of_succ_lt hl⟩ (by dsimp; omega) (by dsimp; omega),
              artinBraidFwd_x_ne g p k hk ⟨l + 1, hl⟩ (by dsimp; omega) (by dsimp; omega)]
        · by_cases hil1 : i.1 = l + 1
          · have hi : i = ⟨l + 1, hl⟩ := Fin.ext hil1
            subst hi
            rw [artinBraidFwd_x_ne g p k hk ⟨l + 1, hl⟩ (by dsimp; omega) (by dsimp; omega),
                artinBraidFwd_x_succ]
            rw [artinBraidFwd_x_ne g p k hk ⟨l, Nat.lt_of_succ_lt hl⟩ (by dsimp; omega) (by dsimp; omega)]
          · rw [artinBraidFwd_x_ne g p l hl i hil hil1, artinBraidFwd_x_ne g p k hk i hik hik1,
                artinBraidFwd_x_ne g p l hl i hil hil1]

private theorem artinBraid_yang_baxter (g p k : ℕ) (hk2 : k + 2 < p) :
    ((artinBraidFwd g p k (Nat.lt_of_succ_lt hk2)).comp
      (artinBraidFwd g p (k + 1) hk2)).comp
        (artinBraidFwd g p k (Nat.lt_of_succ_lt hk2)) =
    ((artinBraidFwd g p (k + 1) hk2).comp
      (artinBraidFwd g p k (Nat.lt_of_succ_lt hk2))).comp
        (artinBraidFwd g p (k + 1) hk2) := by
  have hk1 : k + 1 < p := Nat.lt_of_succ_lt hk2
  have hk0 : k < p := Nat.lt_of_succ_lt hk1
  let f0 := artinBraidFwd g p k hk1
  let f1 := artinBraidFwd g p (k + 1) hk2
  have hf0_0 : f0 (genX g p ⟨k, hk0⟩) = genX g p ⟨k, hk0⟩ * genX g p ⟨k + 1, hk1⟩ * (genX g p ⟨k, hk0⟩)⁻¹ :=
    artinBraidFwd_x_eq g p k hk1
  have hf0_1 : f0 (genX g p ⟨k + 1, hk1⟩) = genX g p ⟨k, hk0⟩ :=
    artinBraidFwd_x_succ g p k hk1
  have hf0_2 : f0 (genX g p ⟨k + 2, hk2⟩) = genX g p ⟨k + 2, hk2⟩ :=
    artinBraidFwd_x_ne g p k hk1 ⟨k + 2, hk2⟩ (by dsimp; omega) (by dsimp; omega)
  have hf1_0 : f1 (genX g p ⟨k, hk0⟩) = genX g p ⟨k, hk0⟩ :=
    artinBraidFwd_x_ne g p (k + 1) hk2 ⟨k, hk0⟩ (by dsimp; omega) (by dsimp; omega)
  have hf1_1 : f1 (genX g p ⟨k + 1, hk1⟩) = genX g p ⟨k + 1, hk1⟩ * genX g p ⟨k + 2, hk2⟩ * (genX g p ⟨k + 1, hk1⟩)⁻¹ :=
    artinBraidFwd_x_eq g p (k + 1) hk2
  have hf1_2 : f1 (genX g p ⟨k + 2, hk2⟩) = genX g p ⟨k + 1, hk1⟩ :=
    artinBraidFwd_x_succ g p (k + 1) hk2
  ext s
  cases s with
  | a j =>
    change f0 (f1 (f0 (genA g p j))) = f1 (f0 (f1 (genA g p j)))
    simp only [f0, f1, artinBraidFwd_a]
  | b j =>
    change f0 (f1 (f0 (genB g p j))) = f1 (f0 (f1 (genB g p j)))
    simp only [f0, f1, artinBraidFwd_b]
  | x i =>
    change f0 (f1 (f0 (genX g p i))) = f1 (f0 (f1 (genX g p i)))
    by_cases h0 : i.1 = k
    · have hi : i = ⟨k, hk0⟩ := Fin.ext h0
      subst hi
      simp only [hf0_0, hf1_0, map_mul, map_inv, hf1_1, hf0_1, hf0_2]
      group
    · by_cases h1 : i.1 = k + 1
      · have hi : i = ⟨k + 1, hk1⟩ := Fin.ext h1
        subst hi
        rw [hf0_1, hf1_0, hf0_0, hf1_1, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
            hf0_1, hf0_2, hf1_0, hf1_2]
      · by_cases h2 : i.1 = k + 2
        · have hi : i = ⟨k + 2, hk2⟩ := Fin.ext h2
          subst hi
          simp only [hf0_2, hf1_2, hf0_1, hf1_0]
        · have hne0 : f0 (genX g p i) = genX g p i := artinBraidFwd_x_ne g p k hk1 i h0 h1
          have hne1 : f1 (genX g p i) = genX g p i := artinBraidFwd_x_ne g p (k + 1) hk2 i h1 h2
          rw [hne0, hne1, hne0, hne1]

/-! ### Surjectivity of the permutation homomorphism onto `Equiv.Perm (Fin p)` -/

private theorem adj_chain_realize (g p : ℕ) :
    ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < p),
      ∃ φ ∈ ModImageCarrier g p, ∃ τ : Equiv.Perm (Fin p),
        InducesPerm g p φ τ ∧
        τ ⟨a, Nat.lt_of_le_of_lt hab hb⟩ = ⟨b, hb⟩ ∧
        ∀ i : Fin p, b < i.1 → τ i = i := by
  intro a b
  induction b with
  | zero =>
    intro hab hb
    have ha : a = 0 := by omega
    subst ha
    exact ⟨1, modImage_one g p, 1, inducesPerm_one g p, rfl, fun _ _ => rfl⟩
  | succ m ih =>
    intro hab hb
    by_cases heq : a = m + 1
    · subst heq
      exact ⟨1, modImage_one g p, 1, inducesPerm_one g p, rfl, fun _ _ => rfl⟩
    · have ham : a ≤ m := by omega
      rcases ih ham (Nat.lt_of_succ_lt hb) with ⟨φ1, hφ1, τ1, hτ1, hτ1a, hτ1fix⟩
      let σm := artinBraidAut g p m hb
      let sw := Equiv.swap (⟨m, Nat.lt_of_succ_lt hb⟩ : Fin p) ⟨m + 1, hb⟩
      refine ⟨σm * φ1, modImage_mul g p σm φ1 (artinBraidAut_mem g p m hb) hφ1,
        sw * τ1, inducesPerm_mul g p σm φ1 sw τ1 (artinBraidAut_inducesPerm g p m hb) hτ1, ?_, ?_⟩
      · change sw (τ1 ⟨a, Nat.lt_of_le_of_lt hab hb⟩) = ⟨m + 1, hb⟩
        rw [hτ1a]
        exact Equiv.swap_apply_left _ _
      · intro i hi
        change sw (τ1 i) = i
        rw [hτ1fix i (by omega)]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega) (fun h => by have := congrArg Fin.val h; dsimp at this; omega)

private theorem perm_surj_aux (g p : ℕ) :
    ∀ n : ℕ, ∀ σ : Equiv.Perm (Fin p), (∀ i : Fin p, n ≤ i.1 → σ i = i) →
      ∃ φ ∈ ModImageCarrier g p, InducesPerm g p φ σ := by
  intro n
  induction n with
  | zero =>
    intro σ hfix
    have hσ : σ = 1 := by
      ext i
      exact congrArg Fin.val (hfix i (Nat.zero_le _))
    subst hσ
    exact ⟨1, modImage_one g p, inducesPerm_one g p⟩
  | succ m ih =>
    intro σ hfix
    by_cases hm : m < p
    · let a := (σ ⟨m, hm⟩).1
      have ham : a ≤ m := by
        by_contra hgt
        have hgt' : m + 1 ≤ a := by omega
        have h1 : σ (σ ⟨m, hm⟩) = σ ⟨m, hm⟩ := hfix (σ ⟨m, hm⟩) hgt'
        have h2 : σ ⟨m, hm⟩ = ⟨m, hm⟩ := σ.injective h1
        have h3 : a = m := congrArg Fin.val h2
        omega
      rcases adj_chain_realize g p a m ham hm with ⟨ψ, hψ, τ, hτ, hτa, hτfix⟩
      have htsfix : ∀ i : Fin p, m ≤ i.1 → (τ * σ) i = i := by
        intro i hi
        change τ (σ i) = i
        by_cases him : i.1 = m
        · have hi' : i = ⟨m, hm⟩ := Fin.ext him
          subst hi'
          exact hτa
        · have him1 : m + 1 ≤ i.1 := by omega
          rw [hfix i him1, hτfix i (by omega)]
      rcases ih (τ * σ) htsfix with ⟨χ, hχ, hχp⟩
      refine ⟨ψ⁻¹ * χ, modImage_mul g p ψ⁻¹ χ (modImage_inv g p ψ hψ) hχ, ?_⟩
      have hp := inducesPerm_mul g p ψ⁻¹ χ τ⁻¹ (τ * σ) (inducesPerm_inv g p ψ τ hτ) hχp
      simpa using hp
    · apply ih σ
      intro i hi
      exact hfix i (by omega)

private theorem perm_surj (g p : ℕ) (σ : Equiv.Perm (Fin p)) :
    ∃ φ ∈ ModImageCarrier g p, InducesPerm g p φ σ :=
  perm_surj_aux g p p σ fun i hi => absurd hi (not_le_of_gt i.2)

/-! ### Handle Dehn twists and boundary Dehn twist -/

private def handleTwistAInv (g p : ℕ) (j₀ : Fin g) : SurfacePi1 g p →* SurfacePi1 g p :=
  FreeGroup.lift fun s =>
    match s with
    | .a j => genA g p j
    | .b j => if j = j₀ then genB g p j * (genA g p j)⁻¹ else genB g p j
    | .x i => genX g p i

private def handleTwistBInv (g p : ℕ) (j₀ : Fin g) : SurfacePi1 g p →* SurfacePi1 g p :=
  FreeGroup.lift fun s =>
    match s with
    | .a j => if j = j₀ then genA g p j * (genB g p j)⁻¹ else genA g p j
    | .b j => genB g p j
    | .x i => genX g p i

private def handleTwistAAut (g p : ℕ) (j₀ : Fin g) : MulAut (SurfacePi1 g p) where
  toFun := handleTwistAFwd g p j₀
  invFun := handleTwistAInv g p j₀
  map_mul' := (handleTwistAFwd g p j₀).map_mul
  left_inv := by
    have hcomp : (handleTwistAInv g p j₀).comp (handleTwistAFwd g p j₀) = MonoidHom.id _ := by
      ext s
      cases s with
      | a j =>
        change handleTwistAInv g p j₀ (handleTwistAFwd g p j₀ (genA g p j)) = genA g p j
        simp [handleTwistAFwd, handleTwistAInv, genA]
      | b j =>
        change handleTwistAInv g p j₀ (handleTwistAFwd g p j₀ (genB g p j)) = genB g p j
        unfold handleTwistAFwd genB
        rw [FreeGroup.lift_apply_of]
        by_cases hj : j = j₀
        · subst hj
          simp only [ite_true, map_mul]
          unfold handleTwistAInv genA genB
          rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
          simp only [ite_true]
          group
        · simp only [hj, ite_false]
          unfold handleTwistAInv genB
          rw [FreeGroup.lift_apply_of]
          simp [hj]
      | x i =>
        change handleTwistAInv g p j₀ (handleTwistAFwd g p j₀ (genX g p i)) = genX g p i
        simp [handleTwistAFwd, handleTwistAInv, genX]
    intro w
    exact DFunLike.congr_fun hcomp w
  right_inv := by
    have hcomp : (handleTwistAFwd g p j₀).comp (handleTwistAInv g p j₀) = MonoidHom.id _ := by
      ext s
      cases s with
      | a j =>
        change handleTwistAFwd g p j₀ (handleTwistAInv g p j₀ (genA g p j)) = genA g p j
        simp [handleTwistAFwd, handleTwistAInv, genA]
      | b j =>
        change handleTwistAFwd g p j₀ (handleTwistAInv g p j₀ (genB g p j)) = genB g p j
        unfold handleTwistAInv genB
        rw [FreeGroup.lift_apply_of]
        by_cases hj : j = j₀
        · subst hj
          simp only [ite_true, map_mul, map_inv]
          unfold handleTwistAFwd genA genB
          rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
          simp only [ite_true]
          group
        · simp only [hj, ite_false]
          unfold handleTwistAFwd genB
          rw [FreeGroup.lift_apply_of]
          simp [hj]
      | x i =>
        change handleTwistAFwd g p j₀ (handleTwistAInv g p j₀ (genX g p i)) = genX g p i
        simp [handleTwistAFwd, handleTwistAInv, genX]
    intro w
    exact DFunLike.congr_fun hcomp w

private def handleTwistBAut (g p : ℕ) (j₀ : Fin g) : MulAut (SurfacePi1 g p) where
  toFun := handleTwistBFwd g p j₀
  invFun := handleTwistBInv g p j₀
  map_mul' := (handleTwistBFwd g p j₀).map_mul
  left_inv := by
    have hcomp : (handleTwistBInv g p j₀).comp (handleTwistBFwd g p j₀) = MonoidHom.id _ := by
      ext s
      cases s with
      | a j =>
        change handleTwistBInv g p j₀ (handleTwistBFwd g p j₀ (genA g p j)) = genA g p j
        unfold handleTwistBFwd genA
        rw [FreeGroup.lift_apply_of]
        by_cases hj : j = j₀
        · subst hj
          simp only [ite_true, map_mul]
          unfold handleTwistBInv genA genB
          rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
          simp only [ite_true]
          group
        · simp only [hj, ite_false]
          unfold handleTwistBInv genA
          rw [FreeGroup.lift_apply_of]
          simp [hj]
      | b j =>
        change handleTwistBInv g p j₀ (handleTwistBFwd g p j₀ (genB g p j)) = genB g p j
        simp [handleTwistBFwd, handleTwistBInv, genB]
      | x i =>
        change handleTwistBInv g p j₀ (handleTwistBFwd g p j₀ (genX g p i)) = genX g p i
        simp [handleTwistBFwd, handleTwistBInv, genX]
    intro w
    exact DFunLike.congr_fun hcomp w
  right_inv := by
    have hcomp : (handleTwistBFwd g p j₀).comp (handleTwistBInv g p j₀) = MonoidHom.id _ := by
      ext s
      cases s with
      | a j =>
        change handleTwistBFwd g p j₀ (handleTwistBInv g p j₀ (genA g p j)) = genA g p j
        unfold handleTwistBInv genA
        rw [FreeGroup.lift_apply_of]
        by_cases hj : j = j₀
        · subst hj
          simp only [ite_true, map_mul, map_inv]
          unfold handleTwistBFwd genA genB
          rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
          simp only [ite_true]
          group
        · simp only [hj, ite_false]
          unfold handleTwistBFwd genA
          rw [FreeGroup.lift_apply_of]
          simp [hj]
      | b j =>
        change handleTwistBFwd g p j₀ (handleTwistBInv g p j₀ (genB g p j)) = genB g p j
        simp [handleTwistBFwd, handleTwistBInv, genB]
      | x i =>
        change handleTwistBFwd g p j₀ (handleTwistBInv g p j₀ (genX g p i)) = genX g p i
        simp [handleTwistBFwd, handleTwistBInv, genX]
    intro w
    exact DFunLike.congr_fun hcomp w

private theorem handleTwistAAut_mem (g p : ℕ) (j₀ : Fin g) :
    handleTwistAAut g p j₀ ∈ PModImageCarrier g p := by
  constructor
  · change handleTwistAFwd g p j₀ (genusPart g p * puncturePart g p) = genusPart g p * puncturePart g p
    rw [map_mul]
    congr 1
    · unfold genusPart
      rw [map_list_prod, List.map_ofFn]
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext j
      change handleTwistAFwd g p j₀ (comm (genA g p j) (genB g p j)) = comm (genA g p j) (genB g p j)
      unfold S_mo_360904.comm handleTwistAFwd genA genB
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      by_cases hj : j = j₀
      · subst hj
        simp only [ite_true]
        group
      · simp [hj]
    · unfold puncturePart
      rw [map_list_prod, List.map_ofFn]
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext i
      change handleTwistAFwd g p j₀ (genX g p i) = genX g p i
      unfold handleTwistAFwd genX
      rw [FreeGroup.lift_apply_of]
  · intro i
    refine ⟨1, ?_⟩
    change handleTwistAFwd g p j₀ (genX g p i) = 1 * genX g p i * 1⁻¹
    unfold handleTwistAFwd genX
    rw [FreeGroup.lift_apply_of]
    simp

private theorem handleTwistBAut_mem (g p : ℕ) (j₀ : Fin g) :
    handleTwistBAut g p j₀ ∈ PModImageCarrier g p := by
  constructor
  · change handleTwistBFwd g p j₀ (genusPart g p * puncturePart g p) = genusPart g p * puncturePart g p
    rw [map_mul]
    congr 1
    · unfold genusPart
      rw [map_list_prod, List.map_ofFn]
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext j
      change handleTwistBFwd g p j₀ (comm (genA g p j) (genB g p j)) = comm (genA g p j) (genB g p j)
      unfold S_mo_360904.comm handleTwistBFwd genA genB
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      by_cases hj : j = j₀
      · subst hj
        simp only [ite_true]
        group
      · simp [hj]
    · unfold puncturePart
      rw [map_list_prod, List.map_ofFn]
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext i
      change handleTwistBFwd g p j₀ (genX g p i) = genX g p i
      unfold handleTwistBFwd genX
      rw [FreeGroup.lift_apply_of]
  · intro i
    refine ⟨1, ?_⟩
    change handleTwistBFwd g p j₀ (genX g p i) = 1 * genX g p i * 1⁻¹
    unfold handleTwistBFwd genX
    rw [FreeGroup.lift_apply_of]
    simp

private theorem bdryTwist_mem (g p : ℕ) :
    bdryTwist g p ∈ PModImageCarrier g p := by
  constructor
  · change boundaryElem g p * boundaryElem g p * (boundaryElem g p)⁻¹ = boundaryElem g p
    group
  · intro i
    exact ⟨boundaryElem g p, rfl⟩

/-! ### Part 3: Puncture-capping forgetful map and splitting -/

private theorem capHom_inclGenusHom (g p : ℕ) (w : SurfacePi1 g 0) :
    capHom g p (inclGenusHom g p w) = w := by
  have hcomp : (capHom g p).comp (inclGenusHom g p) = MonoidHom.id _ := by
    ext s
    cases s with
    | a j =>
      change capHom g p (inclGenusHom g p (genA g 0 j)) = genA g 0 j
      unfold inclGenusHom capHom genA
      rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    | b j =>
      change capHom g p (inclGenusHom g p (genB g 0 j)) = genB g 0 j
      unfold inclGenusHom capHom genB
      rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    | x i => exact Fin.elim0 i
  exact DFunLike.congr_fun hcomp w

private theorem capHom_boundaryElem (g p : ℕ) :
    capHom g p (boundaryElem g p) = boundaryElem g 0 := by
  unfold boundaryElem
  rw [map_mul]
  have hp : capHom g p (puncturePart g p) = 1 := by
    unfold puncturePart
    rw [map_list_prod, List.map_ofFn]
    have h1 : (List.ofFn fun i : Fin p => capHom g p (genX g p i)) = List.replicate p 1 := by
      apply List.ext_getElem
      · simp
      · intro n hn _
        simp only [List.getElem_ofFn, List.getElem_replicate]
        unfold capHom genX
        rw [FreeGroup.lift_apply_of]
    change (List.ofFn fun i : Fin p => capHom g p (genX g p i)).prod = 1
    rw [h1, List.prod_replicate, one_pow]
  have hg : capHom g p (genusPart g p) = genusPart g 0 := by
    unfold genusPart
    rw [map_list_prod, List.map_ofFn]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    change capHom g p (comm (genA g p j) (genB g p j)) = comm (genA g 0 j) (genB g 0 j)
    unfold S_mo_360904.comm capHom genA genB
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  have hp0 : puncturePart g 0 = 1 := by
    unfold puncturePart
    simp
  rw [hg, hp, hp0]

private theorem capHom_commutes_of_mem (g p : ℕ) (φ : MulAut (SurfacePi1 g p))
    (hφ : φ ∈ ModImageCarrier g p) (w : SurfacePi1 g p) :
    capHom g p (φ w) =
      ((capHom g p).comp (φ.toMonoidHom.comp (inclGenusHom g p))) (capHom g p w) := by
  have hcomp : (capHom g p).comp φ.toMonoidHom =
      ((capHom g p).comp (φ.toMonoidHom.comp (inclGenusHom g p))).comp (capHom g p) := by
    ext s
    cases s with
    | a j =>
      change capHom g p (φ (genA g p j)) =
        capHom g p (φ (inclGenusHom g p (capHom g p (genA g p j))))
      have h1 : inclGenusHom g p (capHom g p (genA g p j)) = genA g p j := by
        unfold capHom inclGenusHom genA
        rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      rw [h1]
    | b j =>
      change capHom g p (φ (genB g p j)) =
        capHom g p (φ (inclGenusHom g p (capHom g p (genB g p j))))
      have h1 : inclGenusHom g p (capHom g p (genB g p j)) = genB g p j := by
        unfold capHom inclGenusHom genB
        rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      rw [h1]
    | x i =>
      rcases hφ.2 with ⟨σ, hσ⟩
      rcases hσ i with ⟨u, hu⟩
      change capHom g p (φ (genX g p i)) =
        capHom g p (φ (inclGenusHom g p (capHom g p (genX g p i))))
      have hx0 : capHom g p (genX g p i) = 1 := by
        unfold capHom genX
        rw [FreeGroup.lift_apply_of]
      have hx1 : capHom g p (genX g p (σ i)) = 1 := by
        unfold capHom genX
        rw [FreeGroup.lift_apply_of]
      rw [hu, map_mul, map_mul, map_inv, hx1, hx0, map_one, map_one, map_one]
      group
  exact DFunLike.congr_fun hcomp w

private theorem cap_descent (g p : ℕ) (φ : MulAut (SurfacePi1 g p))
    (hφ : φ ∈ ModImageCarrier g p) :
    ∃! ψ : MulAut (SurfacePi1 g 0),
      ψ ∈ ModImageCarrier g 0 ∧
      ∀ w : SurfacePi1 g p, capHom g p (φ w) = ψ (capHom g p w) := by
  let fFwd : SurfacePi1 g 0 →* SurfacePi1 g 0 :=
    (capHom g p).comp (φ.toMonoidHom.comp (inclGenusHom g p))
  let fInv : SurfacePi1 g 0 →* SurfacePi1 g 0 :=
    (capHom g p).comp (φ⁻¹.toMonoidHom.comp (inclGenusHom g p))
  have hφinv : φ⁻¹ ∈ ModImageCarrier g p := modImage_inv g p φ hφ
  let ψ : MulAut (SurfacePi1 g 0) :=
    { toFun := fFwd
      invFun := fInv
      map_mul' := fFwd.map_mul
      left_inv := fun u => by
        have h1 := capHom_commutes_of_mem g p φ⁻¹ hφinv (φ (inclGenusHom g p u))
        have h2 : fInv (capHom g p (φ (inclGenusHom g p u))) = capHom g p (φ⁻¹ (φ (inclGenusHom g p u))) :=
          h1.symm
        simpa [fFwd, capHom_inclGenusHom] using h2
      right_inv := fun u => by
        have h1 := capHom_commutes_of_mem g p φ hφ (φ⁻¹ (inclGenusHom g p u))
        have h2 : fFwd (capHom g p (φ⁻¹ (inclGenusHom g p u))) = capHom g p (φ (φ⁻¹ (inclGenusHom g p u))) :=
          h1.symm
        simpa [fInv, capHom_inclGenusHom] using h2 }
  refine ⟨ψ, ⟨⟨?_, 1, fun i => Fin.elim0 i⟩, fun w => capHom_commutes_of_mem g p φ hφ w⟩, ?_⟩
  · change fFwd (boundaryElem g 0) = boundaryElem g 0
    rw [← capHom_boundaryElem g p, ← capHom_commutes_of_mem g p φ hφ (boundaryElem g p), hφ.1,
        capHom_boundaryElem]
  · intro ψ' ⟨_, hcomm'⟩
    ext u
    have h1 := hcomm' (inclGenusHom g p u)
    rw [capHom_inclGenusHom] at h1
    exact h1.symm

private def extendGenusHom (g p : ℕ) (ψ : MulAut (SurfacePi1 g 0)) :
    SurfacePi1 g p →* SurfacePi1 g p :=
  FreeGroup.lift fun s =>
    match s with
    | .a j => inclGenusHom g p (ψ (genA g 0 j))
    | .b j => inclGenusHom g p (ψ (genB g 0 j))
    | .x i => genX g p i

private theorem extendGenusHom_incl (g p : ℕ) (ψ : MulAut (SurfacePi1 g 0)) (w : SurfacePi1 g 0) :
    extendGenusHom g p ψ (inclGenusHom g p w) = inclGenusHom g p (ψ w) := by
  have hcomp : (extendGenusHom g p ψ).comp (inclGenusHom g p) =
      (inclGenusHom g p).comp ψ.toMonoidHom := by
    ext s
    cases s with
    | a j =>
      change extendGenusHom g p ψ (inclGenusHom g p (genA g 0 j)) = inclGenusHom g p (ψ (genA g 0 j))
      unfold inclGenusHom extendGenusHom genA
      rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      rfl
    | b j =>
      change extendGenusHom g p ψ (inclGenusHom g p (genB g 0 j)) = inclGenusHom g p (ψ (genB g 0 j))
      unfold inclGenusHom extendGenusHom genB
      rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      rfl
    | x i => exact Fin.elim0 i
  exact DFunLike.congr_fun hcomp w

private theorem extendGenusHom_comp (g p : ℕ) (ψ₁ ψ₂ : MulAut (SurfacePi1 g 0)) :
    (extendGenusHom g p ψ₁).comp (extendGenusHom g p ψ₂) = extendGenusHom g p (ψ₁ * ψ₂) := by
  ext s
  cases s with
  | a j =>
    change extendGenusHom g p ψ₁ (extendGenusHom g p ψ₂ (genA g p j)) =
      extendGenusHom g p (ψ₁ * ψ₂) (genA g p j)
    unfold extendGenusHom genA
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact extendGenusHom_incl g p ψ₁ (ψ₂ (genA g 0 j))
  | b j =>
    change extendGenusHom g p ψ₁ (extendGenusHom g p ψ₂ (genB g p j)) =
      extendGenusHom g p (ψ₁ * ψ₂) (genB g p j)
    unfold extendGenusHom genB
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact extendGenusHom_incl g p ψ₁ (ψ₂ (genB g 0 j))
  | x i =>
    change extendGenusHom g p ψ₁ (extendGenusHom g p ψ₂ (genX g p i)) =
      extendGenusHom g p (ψ₁ * ψ₂) (genX g p i)
    unfold extendGenusHom genX
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]

private theorem extendGenusHom_one (g p : ℕ) :
    extendGenusHom g p 1 = MonoidHom.id _ := by
  ext s
  cases s with
  | a j =>
    change extendGenusHom g p 1 (genA g p j) = genA g p j
    unfold extendGenusHom inclGenusHom genA
    rw [FreeGroup.lift_apply_of]
    exact FreeGroup.lift_apply_of
  | b j =>
    change extendGenusHom g p 1 (genB g p j) = genB g p j
    unfold extendGenusHom inclGenusHom genB
    rw [FreeGroup.lift_apply_of]
    exact FreeGroup.lift_apply_of
  | x i =>
    change extendGenusHom g p 1 (genX g p i) = genX g p i
    unfold extendGenusHom genX
    rw [FreeGroup.lift_apply_of]

private theorem cap_splitting (g p : ℕ) (ψ : MulAut (SurfacePi1 g 0))
    (hψ : ψ ∈ ModImageCarrier g 0) :
    ∃ φ ∈ PModImageCarrier g p,
      (∀ w : SurfacePi1 g 0, φ (inclGenusHom g p w) = inclGenusHom g p (ψ w)) ∧
      (∀ i : Fin p, φ (genX g p i) = genX g p i) ∧
      (∀ w : SurfacePi1 g p, capHom g p (φ w) = ψ (capHom g p w)) := by
  let φ : MulAut (SurfacePi1 g p) :=
    { toFun := extendGenusHom g p ψ
      invFun := extendGenusHom g p ψ⁻¹
      map_mul' := (extendGenusHom g p ψ).map_mul
      left_inv := fun w => by
        have h := extendGenusHom_comp g p ψ⁻¹ ψ
        rw [inv_mul_cancel, extendGenusHom_one] at h
        exact DFunLike.congr_fun h w
      right_inv := fun w => by
        have h := extendGenusHom_comp g p ψ ψ⁻¹
        rw [mul_inv_cancel, extendGenusHom_one] at h
        exact DFunLike.congr_fun h w }
  have hgen : inclGenusHom g p (genusPart g 0) = genusPart g p := by
    unfold genusPart
    rw [map_list_prod, List.map_ofFn]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    change inclGenusHom g p (comm (genA g 0 j) (genB g 0 j)) = comm (genA g p j) (genB g p j)
    unfold S_mo_360904.comm inclGenusHom genA genB
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  have hp0 : boundaryElem g 0 = genusPart g 0 := by
    unfold boundaryElem puncturePart
    simp
  have hpx : φ (puncturePart g p) = puncturePart g p := by
    unfold puncturePart
    rw [map_list_prod, List.map_ofFn]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    change extendGenusHom g p ψ (genX g p i) = genX g p i
    unfold extendGenusHom genX
    rw [FreeGroup.lift_apply_of]
  refine ⟨φ, ⟨?_, ?_⟩, fun w => extendGenusHom_incl g p ψ w, ?_, ?_⟩
  · change φ (genusPart g p * puncturePart g p) = genusPart g p * puncturePart g p
    rw [map_mul, hpx, ← hgen]
    change extendGenusHom g p ψ (inclGenusHom g p (genusPart g 0)) * puncturePart g p = _
    rw [extendGenusHom_incl g p ψ (genusPart g 0)]
    have hb : ψ (genusPart g 0) = genusPart g 0 := by
      rw [← hp0]
      exact hψ.1
    rw [hb]
  · intro i
    refine ⟨1, ?_⟩
    change extendGenusHom g p ψ (genX g p i) = 1 * genX g p i * 1⁻¹
    unfold extendGenusHom genX
    rw [FreeGroup.lift_apply_of]
    simp
  · intro i
    change extendGenusHom g p ψ (genX g p i) = genX g p i
    unfold extendGenusHom genX
    rw [FreeGroup.lift_apply_of]
  · intro w
    have hcomp : (capHom g p).comp (extendGenusHom g p ψ) = ψ.toMonoidHom.comp (capHom g p) := by
      ext s
      cases s with
      | a j =>
        change capHom g p (extendGenusHom g p ψ (genA g p j)) = ψ (capHom g p (genA g p j))
        unfold extendGenusHom genA
        rw [FreeGroup.lift_apply_of, capHom_inclGenusHom]
        unfold capHom
        rw [FreeGroup.lift_apply_of]
        rfl
      | b j =>
        change capHom g p (extendGenusHom g p ψ (genB g p j)) = ψ (capHom g p (genB g p j))
        unfold extendGenusHom genB
        rw [FreeGroup.lift_apply_of, capHom_inclGenusHom]
        unfold capHom
        rw [FreeGroup.lift_apply_of]
        rfl
      | x i =>
        change capHom g p (extendGenusHom g p ψ (genX g p i)) = ψ (capHom g p (genX g p i))
        unfold extendGenusHom genX
        rw [FreeGroup.lift_apply_of]
        unfold capHom
        rw [FreeGroup.lift_apply_of, map_one]
    exact DFunLike.congr_fun hcomp w

/-! ### Part 4: Symplectic invariance via 2-step nilpotent Heisenberg group & orientation reversal -/

private structure Nilp2 (g : ℕ) where
  vec : Fin g ⊕ Fin g → ℤ
  mat : (Fin g ⊕ Fin g) → (Fin g ⊕ Fin g) → ℤ

private instance (g : ℕ) : Group (Nilp2 g) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.vec + y.vec, fun r s => x.mat r s + y.mat r s + x.vec r * y.vec s⟩
  inv x := ⟨-x.vec, fun r s => -x.mat r s + x.vec r * x.vec s⟩
  mul_assoc x y z := by
    cases x with | mk vx mx =>
    cases y with | mk vy my =>
    cases z with | mk vz mz =>
    change Nilp2.mk _ _ = Nilp2.mk _ _
    congr 1
    · funext r; change (vx r + vy r) + vz r = vx r + (vy r + vz r); ring
    · funext r s
      change (mx r s + my r s + vx r * vy s) + mz r s + (vx r + vy r) * vz s =
        mx r s + (my r s + mz r s + vy r * vz s) + vx r * (vy s + vz s)
      ring
  one_mul x := by
    cases x with | mk vx mx =>
    change Nilp2.mk _ _ = Nilp2.mk _ _
    congr 1
    · funext r; change 0 + vx r = vx r; ring
    · funext r s; change 0 + mx r s + 0 * vx s = mx r s; ring
  mul_one x := by
    cases x with | mk vx mx =>
    change Nilp2.mk _ _ = Nilp2.mk _ _
    congr 1
    · funext r; change vx r + 0 = vx r; ring
    · funext r s; change mx r s + 0 + vx r * 0 = mx r s; ring
  inv_mul_cancel x := by
    cases x with | mk vx mx =>
    change Nilp2.mk _ _ = Nilp2.mk _ _
    congr 1
    · funext r; change -vx r + vx r = 0; ring
    · funext r s; change (-mx r s + vx r * vx s) + mx r s + (-vx r) * vx s = 0; ring

private theorem nilp2_comm_vec {g : ℕ} (x y : Nilp2 g) (r : Fin g ⊕ Fin g) :
    (x * y * x⁻¹ * y⁻¹).vec r = 0 := by
  change (((x.vec r + y.vec r) + -x.vec r) + -y.vec r) = 0
  ring

private theorem nilp2_comm_mat {g : ℕ} (x y : Nilp2 g) (r s : Fin g ⊕ Fin g) :
    (x * y * x⁻¹ * y⁻¹).mat r s = x.vec r * y.vec s - y.vec r * x.vec s := by
  change ((((x.mat r s + y.mat r s + x.vec r * y.vec s) +
      (-x.mat r s + x.vec r * x.vec s) + (x.vec r + y.vec r) * (-x.vec s)) +
      (-y.mat r s + y.vec r * y.vec s) + (x.vec r + y.vec r + -x.vec r) * (-y.vec s))) =
    x.vec r * y.vec s - y.vec r * x.vec s
  ring

private def nilp2Hom (g : ℕ) : SurfacePi1 g 0 →* Nilp2 g :=
  FreeGroup.lift fun s =>
    match s with
    | .a j => ⟨fun r => if r = .inl j then 1 else 0, 0⟩
    | .b j => ⟨fun r => if r = .inr j then 1 else 0, 0⟩
    | .x i => Fin.elim0 i

private theorem nilp2Hom_vec (g : ℕ) (w : SurfacePi1 g 0) (r : Fin g ⊕ Fin g) :
    (nilp2Hom g w).vec r = abVec g 0 w (genusIdxToGen g r) := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    rw [map_one, abVec_one]
    rfl
  | of s =>
    cases s with
    | a j =>
      unfold nilp2Hom
      rw [FreeGroup.lift_apply_of, abVec_of]
      cases r with
      | inl k =>
        change (if Sum.inl k = Sum.inl j then (1 : ℤ) else 0) =
          if SurfaceGen.a (p := 0) k = SurfaceGen.a j then 1 else 0
        by_cases h : k = j <;> simp [h]
      | inr k =>
        change (if Sum.inr k = Sum.inl j then (1 : ℤ) else 0) =
          if SurfaceGen.b (p := 0) k = SurfaceGen.a j then 1 else 0
        simp
    | b j =>
      unfold nilp2Hom
      rw [FreeGroup.lift_apply_of, abVec_of]
      cases r with
      | inl k =>
        change (if Sum.inl k = Sum.inr j then (1 : ℤ) else 0) =
          if SurfaceGen.a (p := 0) k = SurfaceGen.b j then 1 else 0
        simp
      | inr k =>
        change (if Sum.inr k = Sum.inr j then (1 : ℤ) else 0) =
          if SurfaceGen.b (p := 0) k = SurfaceGen.b j then 1 else 0
        by_cases h : k = j <;> simp [h]
    | x i => exact Fin.elim0 i
  | inv_of s ih =>
    rw [map_inv, abVec_inv]
    change -(nilp2Hom g (FreeGroup.of s)).vec r = -abVec g 0 (FreeGroup.of s) (genusIdxToGen g r)
    rw [ih]
  | mul u v ihu ihv =>
    rw [map_mul, abVec_mul]
    change (nilp2Hom g u).vec r + (nilp2Hom g v).vec r =
      abVec g 0 u (genusIdxToGen g r) + abVec g 0 v (genusIdxToGen g r)
    rw [ihu, ihv]

private theorem nilp2_list_prod_zero_vec {g : ℕ} (l : List (Nilp2 g))
    (hl : ∀ x ∈ l, ∀ r, x.vec r = 0) :
    (∀ r, l.prod.vec r = 0) ∧ (∀ r s, l.prod.mat r s = (l.map fun x => x.mat r s).sum) := by
  induction l with
  | nil =>
    exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | cons x xs ih =>
    have hx : ∀ r, x.vec r = 0 := hl x List.mem_cons_self
    have hxs : ∀ y ∈ xs, ∀ r, y.vec r = 0 := fun y hy => hl y (List.mem_cons_of_mem x hy)
    rcases ih hxs with ⟨ihv, ihm⟩
    constructor
    · intro r
      rw [List.prod_cons]
      change x.vec r + xs.prod.vec r = 0
      rw [hx r, ihv r, add_zero]
    · intro r s
      rw [List.prod_cons, List.map_cons, List.sum_cons]
      change x.mat r s + xs.prod.mat r s + x.vec r * xs.prod.vec s =
        x.mat r s + (xs.map fun y => y.mat r s).sum
      rw [hx r, zero_mul, add_zero, ihm r s]

private theorem list_sum_ofFn {n : ℕ} (f : Fin n → ℤ) :
    (List.ofFn f).sum = ∑ j : Fin n, f j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.sum_append, List.sum_singleton,
        Fin.sum_univ_castSucc, ih]

private theorem nilp2Hom_phi_boundaryElem (g : ℕ) (φ : MulAut (SurfacePi1 g 0))
    (r s : Fin g ⊕ Fin g) :
    (nilp2Hom g (φ (boundaryElem g 0))).mat r s =
      ∑ j : Fin g,
        (abMatrix g φ r (.inl j) * abMatrix g φ s (.inr j) -
         abMatrix g φ r (.inr j) * abMatrix g φ s (.inl j)) := by
  have hb : boundaryElem g 0 = genusPart g 0 := by
    unfold boundaryElem puncturePart
    simp
  rw [hb]
  unfold genusPart
  rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  let fl : Fin g → Nilp2 g := fun j =>
    nilp2Hom g (φ (comm (genA g 0 j) (genB g 0 j)))
  have hzero : ∀ x ∈ List.ofFn fl, ∀ t, x.vec t = 0 := by
    intro x hx t
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨j, rfl⟩
    change (nilp2Hom g (φ (genA g 0 j * genB g 0 j * (genA g 0 j)⁻¹ * (genB g 0 j)⁻¹))).vec t = 0
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_mul, map_inv, map_inv]
    exact nilp2_comm_vec _ _ t
  have hsum := (nilp2_list_prod_zero_vec (List.ofFn fl) hzero).2 r s
  change (List.ofFn fl).prod.mat r s = _
  rw [hsum, List.map_ofFn, list_sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  change (nilp2Hom g (φ (genA g 0 j * genB g 0 j * (genA g 0 j)⁻¹ * (genB g 0 j)⁻¹))).mat r s = _
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_mul, map_inv, map_inv,
      nilp2_comm_mat, nilp2Hom_vec, nilp2Hom_vec, nilp2Hom_vec, nilp2Hom_vec]
  rfl

private theorem abMatrix_one (g : ℕ) (r c : Fin g ⊕ Fin g) :
    abMatrix g 1 r c = if r = c then 1 else 0 := by
  unfold abMatrix
  change abVec g 0 (FreeGroup.of (genusIdxToGen g c)) (genusIdxToGen g r) = if r = c then 1 else 0
  rw [abVec_of]
  cases r <;> cases c <;> simp [genusIdxToGen]

private theorem nilp2Hom_boundaryElem_mat (g : ℕ) (r s : Fin g ⊕ Fin g) :
    (nilp2Hom g (boundaryElem g 0)).mat r s = sympJ g r s := by
  have h1 := nilp2Hom_phi_boundaryElem g 1 r s
  change (nilp2Hom g (boundaryElem g 0)).mat r s = _ at h1
  rw [h1]
  simp_rw [abMatrix_one]
  cases r with
  | inl a =>
    cases s with
    | inl b => simp [sympJ]
    | inr b =>
      simp only [sympJ, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, mul_zero, sub_zero]
      have : ∀ j : Fin g, ((if a = j then (1 : ℤ) else 0) * if b = j then 1 else 0) =
          if j = a then (if a = b then 1 else 0) else 0 := by
        intro j
        by_cases hja : j = a
        · subst hja
          by_cases hab : j = b
          · subst hab; simp
          · have hba : b ≠ j := Ne.symm hab; simp [hab, hba]
        · have haj : a ≠ j := Ne.symm hja
          simp [hja, haj]
      simp_rw [this]
      simp
  | inr a =>
    cases s with
    | inl b =>
      simp only [sympJ, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, zero_mul, zero_sub]
      have : ∀ j : Fin g, -((if a = j then (1 : ℤ) else 0) * if b = j then 1 else 0) =
          if j = a then (if a = b then -1 else 0) else 0 := by
        intro j
        by_cases hja : j = a
        · subst hja
          by_cases hab : j = b
          · subst hab; simp
          · have hba : b ≠ j := Ne.symm hab; simp [hab, hba]
        · have haj : a ≠ j := Ne.symm hja
          simp [hja, haj]
      simp_rw [this]
      simp
    | inr b => simp [sympJ]

private theorem modImage_preservesSympJ (g : ℕ) (φ : MulAut (SurfacePi1 g 0))
    (hφ : φ ∈ ModImageCarrier g 0) :
    PreservesSympJ g (abMatrix g φ) := by
  intro r s
  rw [← nilp2Hom_phi_boundaryElem g φ r s, hφ.1, nilp2Hom_boundaryElem_mat]

private def orientRevAut (g : ℕ) : MulAut (SurfacePi1 g 0) where
  toFun := orientRevFwd g
  invFun := orientRevFwd g
  map_mul' := (orientRevFwd g).map_mul
  left_inv := by
    have hcomp : (orientRevFwd g).comp (orientRevFwd g) = MonoidHom.id _ := by
      ext s
      cases s with
      | a j =>
        change orientRevFwd g (orientRevFwd g (genA g 0 j)) = genA g 0 j
        unfold orientRevFwd genA genB
        rw [FreeGroup.lift_apply_of]
        dsimp only
        rw [FreeGroup.lift_apply_of]
        dsimp only
        rw [Fin.rev_rev]
      | b j =>
        change orientRevFwd g (orientRevFwd g (genB g 0 j)) = genB g 0 j
        unfold orientRevFwd genA genB
        rw [FreeGroup.lift_apply_of]
        dsimp only
        rw [FreeGroup.lift_apply_of]
        dsimp only
        rw [Fin.rev_rev]
      | x i => exact Fin.elim0 i
    intro w
    exact DFunLike.congr_fun hcomp w
  right_inv := by
    have hcomp : (orientRevFwd g).comp (orientRevFwd g) = MonoidHom.id _ := by
      ext s
      cases s with
      | a j =>
        change orientRevFwd g (orientRevFwd g (genA g 0 j)) = genA g 0 j
        unfold orientRevFwd genA genB
        rw [FreeGroup.lift_apply_of]
        dsimp only
        rw [FreeGroup.lift_apply_of]
        dsimp only
        rw [Fin.rev_rev]
      | b j =>
        change orientRevFwd g (orientRevFwd g (genB g 0 j)) = genB g 0 j
        unfold orientRevFwd genA genB
        rw [FreeGroup.lift_apply_of]
        dsimp only
        rw [FreeGroup.lift_apply_of]
        dsimp only
        rw [Fin.rev_rev]
      | x i => exact Fin.elim0 i
    intro w
    exact DFunLike.congr_fun hcomp w

private theorem list_prod_inv_reverse {G : Type*} [Group G] (l : List G) :
    l.prod⁻¹ = (l.reverse.map Inv.inv).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons, mul_inv_rev, ih, List.reverse_cons, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton]

private theorem orientRevAut_boundaryElem (g : ℕ) :
    orientRevAut g (boundaryElem g 0) = (boundaryElem g 0)⁻¹ := by
  have hb : boundaryElem g 0 = genusPart g 0 := by
    unfold boundaryElem puncturePart
    simp
  rw [hb]
  unfold genusPart
  change orientRevFwd g (List.ofFn fun j : Fin g => comm (genA g 0 j) (genB g 0 j)).prod =
    (List.ofFn fun j : Fin g => comm (genA g 0 j) (genB g 0 j)).prod⁻¹
  rw [map_list_prod, List.map_ofFn, list_prod_inv_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n hn _
    have hn' : n < g := by simpa using hn
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_reverse, List.length_ofFn]
    change orientRevFwd g (S_mo_360904.comm (genA g 0 ⟨n, hn'⟩) (genB g 0 ⟨n, hn'⟩)) =
      (S_mo_360904.comm (genA g 0 ⟨g - 1 - n, by omega⟩) (genB g 0 ⟨g - 1 - n, by omega⟩))⁻¹
    have hrev : (⟨n, hn'⟩ : Fin g).rev = ⟨g - 1 - n, by omega⟩ := by
      ext
      simp [Fin.val_rev]
      omega
    unfold S_mo_360904.comm orientRevFwd genA genB
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    dsimp only
    rw [hrev]
    group

private theorem orientRevAut_not_preservesSympJ (g : ℕ) (hg : 1 ≤ g) :
    ¬ PreservesSympJ g (abMatrix g (orientRevAut g)) := by
  intro hpres
  let z : Fin g := ⟨0, hg⟩
  have h1 := hpres (.inl z) (.inr z)
  have hsymp : sympJ g (.inl z) (.inr z) = 1 := by
    simp [sympJ]
  rw [hsymp] at h1
  have hmat := nilp2Hom_phi_boundaryElem g (orientRevAut g) (.inl z) (.inr z)
  rw [orientRevAut_boundaryElem] at hmat
  have hinv_mat : (nilp2Hom g (boundaryElem g 0)⁻¹).mat (.inl z) (.inr z) = -1 := by
    rw [map_inv]
    have hvec : (nilp2Hom g (boundaryElem g 0)).vec (.inl z) = 0 := by
      have hb : boundaryElem g 0 = genusPart g 0 := by
        unfold boundaryElem puncturePart
        simp
      rw [hb]
      unfold genusPart
      rw [map_list_prod, List.map_ofFn]
      have hz : ∀ x ∈ List.ofFn (fun j : Fin g => nilp2Hom g (comm (genA g 0 j) (genB g 0 j))),
          ∀ t, x.vec t = 0 := by
        intro x hx t
        rw [List.mem_ofFn] at hx
        rcases hx with ⟨j, rfl⟩
        unfold S_mo_360904.comm
        rw [map_mul, map_mul, map_mul, map_inv, map_inv]
        exact nilp2_comm_vec _ _ t
      exact (nilp2_list_prod_zero_vec _ hz).1 (.inl z)
    change -(nilp2Hom g (boundaryElem g 0)).mat (.inl z) (.inr z) +
      (nilp2Hom g (boundaryElem g 0)).vec (.inl z) *
        (nilp2Hom g (boundaryElem g 0)).vec (.inr z) = -1
    rw [hvec, zero_mul, add_zero, nilp2Hom_boundaryElem_mat, hsymp]
  rw [hinv_mat] at hmat
  have hcontra : (-1 : ℤ) = 1 := hmat.trans h1
  omega

/-! ### Part 5: Low-complexity exact cases S_{0,1}^1, S_{0,2}^1, and S_{1,0}^1 -/

private theorem modImage_0_1_trivial (φ : MulAut (SurfacePi1 0 1))
    (hφ : φ ∈ ModImageCarrier 0 1) :
    φ = 1 := by
  have hb : boundaryElem 0 1 = genX 0 1 ⟨0, by omega⟩ := by
    unfold boundaryElem genusPart puncturePart
    simp
  have hfix : φ (genX 0 1 ⟨0, by omega⟩) = genX 0 1 ⟨0, by omega⟩ := by
    rw [← hb]
    exact hφ.1
  ext w
  change φ.toMonoidHom w = (MonoidHom.id _) w
  have hcomp : φ.toMonoidHom = MonoidHom.id _ := by
    ext s
    cases s with
    | a j => exact Fin.elim0 j
    | b j => exact Fin.elim0 j
    | x i =>
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      exact hfix
  exact DFunLike.congr_fun hcomp w

private theorem modImage_0_2_case :
    ∃ σ0 : MulAut (SurfacePi1 0 2),
      (∀ w, σ0 w = artinBraidFwd 0 2 0 (by omega) w) ∧
      σ0 ∈ ModImageCarrier 0 2 ∧
      σ0 ≠ 1 ∧
      σ0 * σ0 = bdryTwist 0 2 := by
  let σ0 := artinBraidAut 0 2 0 (by omega)
  refine ⟨σ0, fun _ => rfl, artinBraidAut_mem 0 2 0 (by omega), ?_, ?_⟩
  · intro heq
    have h0 : σ0 (genX 0 2 ⟨0, by omega⟩) = genX 0 2 ⟨0, by omega⟩ := by
      rw [heq]
      rfl
    have hab := congrArg (fun z => abVec 0 2 z (.x ⟨1, by omega⟩)) h0
    change abVec 0 2 (artinBraidFwd 0 2 0 (by omega) (genX 0 2 ⟨0, by omega⟩)) (.x ⟨1, by omega⟩) =
      abVec 0 2 (genX 0 2 ⟨0, by omega⟩) (.x ⟨1, by omega⟩) at hab
    rw [artinBraidFwd_x_eq, abVec_conj] at hab
    unfold genX at hab
    rw [abVec_of, abVec_of] at hab
    simp at hab
  · have hb : boundaryElem 0 2 = genX 0 2 ⟨0, by omega⟩ * genX 0 2 ⟨1, by omega⟩ := by
      unfold boundaryElem genusPart puncturePart
      simp [List.ofFn_succ]
    ext w
    change (σ0 * σ0).toMonoidHom w = (bdryTwist 0 2).toMonoidHom w
    have hcomp : (σ0 * σ0).toMonoidHom = (bdryTwist 0 2).toMonoidHom := by
      ext s
      cases s with
      | a j => exact Fin.elim0 j
      | b j => exact Fin.elim0 j
      | x i =>
        have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
          rcases i with ⟨v, hv⟩
          by_cases h : v = 0
          · left; exact Fin.ext h
          · right; exact Fin.ext (show v = 1 by omega)
        rcases hi with rfl | rfl
        · change artinBraidFwd 0 2 0 (by omega) (artinBraidFwd 0 2 0 (by omega) (genX 0 2 ⟨0, by omega⟩)) =
            boundaryElem 0 2 * genX 0 2 ⟨0, by omega⟩ * (boundaryElem 0 2)⁻¹
          rw [hb, artinBraidFwd_x_eq, map_mul, map_mul, map_inv, artinBraidFwd_x_eq, artinBraidFwd_x_succ]
          group
        · change artinBraidFwd 0 2 0 (by omega) (artinBraidFwd 0 2 0 (by omega) (genX 0 2 ⟨1, by omega⟩)) =
            boundaryElem 0 2 * genX 0 2 ⟨1, by omega⟩ * (boundaryElem 0 2)⁻¹
          rw [hb, artinBraidFwd_x_succ, artinBraidFwd_x_eq]
          group
    exact DFunLike.congr_fun hcomp w

private theorem modImage_1_0_case :
    ∃ ta tb : MulAut (SurfacePi1 1 0),
      ta ∈ ModImageCarrier 1 0 ∧
      tb ∈ ModImageCarrier 1 0 ∧
      (∀ w, ta w = handleTwistAFwd 1 0 ⟨0, by omega⟩ w) ∧
      (∀ w, tb w = handleTwistBFwd 1 0 ⟨0, by omega⟩ w) ∧
      abMatrix 1 ta (.inl ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = 1 ∧
      abMatrix 1 ta (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) = 1 ∧
      abMatrix 1 ta (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = 0 ∧
      abMatrix 1 ta (.inr ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) = 1 ∧
      abMatrix 1 tb (.inl ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = 1 ∧
      abMatrix 1 tb (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) = 0 ∧
      abMatrix 1 tb (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = 1 ∧
      abMatrix 1 tb (.inr ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) = 1 := by
  let z : Fin 1 := ⟨0, by omega⟩
  let ta := handleTwistAAut 1 0 z
  let tb := handleTwistBAut 1 0 z
  refine ⟨ta, tb,
    pmodImage_subset 1 0 (handleTwistAAut_mem 1 0 z),
    pmodImage_subset 1 0 (handleTwistBAut_mem 1 0 z),
    fun _ => rfl, fun _ => rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change abVec 1 0 (handleTwistAFwd 1 0 z (genA 1 0 z)) (.a z) = 1
    unfold handleTwistAFwd genA
    rw [FreeGroup.lift_apply_of, abVec_of]
    simp
  · change abVec 1 0 (handleTwistAFwd 1 0 z (genB 1 0 z)) (.a z) = 1
    unfold handleTwistAFwd genB
    rw [FreeGroup.lift_apply_of]
    simp only [ite_true]
    rw [abVec_mul]
    unfold genA
    rw [abVec_of, abVec_of]
    simp
  · change abVec 1 0 (handleTwistAFwd 1 0 z (genA 1 0 z)) (.b z) = 0
    unfold handleTwistAFwd genA
    rw [FreeGroup.lift_apply_of, abVec_of]
    simp
  · change abVec 1 0 (handleTwistAFwd 1 0 z (genB 1 0 z)) (.b z) = 1
    unfold handleTwistAFwd genB
    rw [FreeGroup.lift_apply_of]
    simp only [ite_true]
    rw [abVec_mul]
    unfold genA
    rw [abVec_of, abVec_of]
    simp
  · change abVec 1 0 (handleTwistBFwd 1 0 z (genA 1 0 z)) (.a z) = 1
    unfold handleTwistBFwd genA
    rw [FreeGroup.lift_apply_of]
    simp only [ite_true]
    rw [abVec_mul]
    unfold genB
    rw [abVec_of, abVec_of]
    simp
  · change abVec 1 0 (handleTwistBFwd 1 0 z (genB 1 0 z)) (.a z) = 0
    unfold handleTwistBFwd genB
    rw [FreeGroup.lift_apply_of, abVec_of]
    simp
  · change abVec 1 0 (handleTwistBFwd 1 0 z (genA 1 0 z)) (.b z) = 1
    unfold handleTwistBFwd genA
    rw [FreeGroup.lift_apply_of]
    simp only [ite_true]
    rw [abVec_mul]
    unfold genB
    rw [abVec_of, abVec_of]
    simp
  · change abVec 1 0 (handleTwistBFwd 1 0 z (genB 1 0 z)) (.b z) = 1
    unfold handleTwistBFwd genB
    rw [FreeGroup.lift_apply_of, abVec_of]
    simp

end OMA.P_mo_360904

theorem OMA.solution : type_of% @OMA.S_mo_360904.main :=
  ⟨fun g p =>
     ⟨OMA.P_mo_360904.modImage_one g p,
      OMA.P_mo_360904.modImage_mul g p,
      OMA.P_mo_360904.modImage_inv g p,
      OMA.P_mo_360904.pmodImage_one g p,
      OMA.P_mo_360904.pmodImage_mul g p,
      OMA.P_mo_360904.pmodImage_inv g p,
      OMA.P_mo_360904.pmodImage_subset g p,
      OMA.P_mo_360904.inducesPerm_unique g p,
      OMA.P_mo_360904.inducesPerm_mul g p,
      OMA.P_mo_360904.inducesPerm_inv g p,
      OMA.P_mo_360904.perm_surj g p⟩,
   fun g p =>
     ⟨fun k hk =>
        ⟨OMA.P_mo_360904.artinBraidAut g p k hk,
         fun _ => rfl,
         fun _ => rfl,
         OMA.P_mo_360904.artinBraidAut_mem g p k hk,
         OMA.P_mo_360904.artinBraidAut_inducesPerm g p k hk,
         OMA.P_mo_360904.artinBraidAut_sq_mem g p k hk⟩,
      OMA.P_mo_360904.artinBraid_far_comm g p,
      OMA.P_mo_360904.artinBraid_yang_baxter g p,
      fun j =>
        ⟨⟨OMA.P_mo_360904.handleTwistAAut g p j,
          fun _ => rfl,
          OMA.P_mo_360904.handleTwistAAut_mem g p j⟩,
         ⟨OMA.P_mo_360904.handleTwistBAut g p j,
          fun _ => rfl,
          OMA.P_mo_360904.handleTwistBAut_mem g p j⟩⟩,
      OMA.P_mo_360904.bdryTwist_mem g p⟩,
   fun g p =>
     ⟨OMA.P_mo_360904.cap_descent g p,
      OMA.P_mo_360904.cap_splitting g p⟩,
   fun g =>
     ⟨OMA.P_mo_360904.modImage_preservesSympJ g,
      ⟨OMA.P_mo_360904.orientRevAut g,
       fun _ => rfl,
       OMA.P_mo_360904.orientRevAut_boundaryElem g,
       fun hg =>
         ⟨fun hmem => OMA.P_mo_360904.orientRevAut_not_preservesSympJ g hg
            (OMA.P_mo_360904.modImage_preservesSympJ g (OMA.P_mo_360904.orientRevAut g) hmem),
          OMA.P_mo_360904.orientRevAut_not_preservesSympJ g hg⟩⟩⟩,
   ⟨OMA.P_mo_360904.modImage_0_1_trivial,
    OMA.P_mo_360904.modImage_0_2_case,
    OMA.P_mo_360904.modImage_1_0_case⟩⟩
