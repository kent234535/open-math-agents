import OMAStatements.S_mo_395976

/-!
# Proof of MathOverflow 395976: Galois Action on Néron–Severi Groups & Kawamata–Morrison Descent

Standard axioms (`[propext, Classical.choice, Quot.sound]`), pure `Mathlib.Init`.
-/

namespace OMA.P_mo_395976

open OMA.S_mo_395976

/-! ## Section 1: Abelian Group & Constructive Permutation-Sum Helpers -/

private theorem ab_add_zero (A : AbGroupData) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_left_cancel (A : AbGroupData) (a b c : A.Carrier)
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem actPic_zero (D : GaloisIntersectionData) (σ : D.Γ.G) :
    D.actPic σ D.PicK.zero = D.PicK.zero := by
  have h : D.PicK.add (D.actPic σ D.PicK.zero) (D.actPic σ D.PicK.zero) =
           D.PicK.add (D.actPic σ D.PicK.zero) D.PicK.zero := by
    rw [← D.actPic_add, D.PicK.zero_add, ab_add_zero]
  exact ab_add_left_cancel D.PicK _ _ _ h

private theorem actPic_listSum (D : GaloisIntersectionData) (σ : D.Γ.G) :
    ∀ xs : List D.PicK.Carrier,
      D.actPic σ (listSum D.PicK xs) = listSum D.PicK (xs.map (D.actPic σ))
  | [] => actPic_zero D σ
  | x :: xs => by
    dsimp only [listSum, List.map]
    rw [D.actPic_add, actPic_listSum D σ xs]

private def eraseOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseOne x ys

private theorem mem_eraseOne_of_mem {α : Type} [DecidableEq α] (x z : α) :
    ∀ l : List α, z ∈ eraseOne x l → z ∈ l
  | [], h => nomatch h
  | y :: ys, h => by
    dsimp only [eraseOne] at h
    cases (inferInstance : Decidable (y = x)) with
    | isTrue hyx =>
      rw [if_pos hyx] at h
      exact List.mem_cons_of_mem y h
    | isFalse hyx =>
      rw [if_neg hyx] at h
      cases List.mem_cons.mp h with
      | inl hzy => rw [hzy]; exact List.mem_cons_self
      | inr hys => exact List.mem_cons_of_mem y (mem_eraseOne_of_mem x z ys hys)

private theorem mem_eraseOne_iff {α : Type} [DecidableEq α] (x z : α) :
    ∀ l : List α, l.Nodup → (z ∈ eraseOne x l ↔ z ∈ l ∧ z ≠ x)
  | [], _ => by
    constructor
    · intro h; nomatch h
    · rintro ⟨h, _⟩; nomatch h
  | y :: ys, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hynot, hysnd⟩
    dsimp only [eraseOne]
    cases (inferInstance : Decidable (y = x)) with
    | isTrue hyx =>
      rw [if_pos hyx]
      constructor
      · intro h
        refine ⟨List.mem_cons_of_mem y h, ?_⟩
        intro hzx
        rw [hzx, ← hyx] at h
        exact hynot h
      · rintro ⟨h, hne⟩
        cases List.mem_cons.mp h with
        | inl hzy => exact False.elim (hne (hzy.trans hyx))
        | inr hys => exact hys
    | isFalse hyx =>
      rw [if_neg hyx]
      constructor
      · intro h
        cases List.mem_cons.mp h with
        | inl hzy => exact ⟨hzy ▸ List.mem_cons_self, hzy ▸ hyx⟩
        | inr hys =>
          have ⟨hm, hne⟩ := (mem_eraseOne_iff x z ys hysnd).mp hys
          exact ⟨List.mem_cons_of_mem y hm, hne⟩
      · rintro ⟨h, hne⟩
        cases List.mem_cons.mp h with
        | inl hzy => rw [hzy]; exact List.mem_cons_self
        | inr hys =>
          exact List.mem_cons_of_mem y ((mem_eraseOne_iff x z ys hysnd).mpr ⟨hys, hne⟩)

private theorem nodup_eraseOne {α : Type} [DecidableEq α] (x : α) :
    ∀ l : List α, l.Nodup → (eraseOne x l).Nodup
  | [], _ => List.nodup_nil
  | y :: ys, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hynot, hysnd⟩
    dsimp only [eraseOne]
    cases (inferInstance : Decidable (y = x)) with
    | isTrue hyx =>
      rw [if_pos hyx]; exact hysnd
    | isFalse hyx =>
      rw [if_neg hyx]
      exact List.nodup_cons.mpr
        ⟨fun hy => hynot (mem_eraseOne_of_mem x y ys hy), nodup_eraseOne x ys hysnd⟩

private theorem listSum_map_eraseOne {α : Type} [DecidableEq α] (A : AbGroupData)
    (f : α → A.Carrier) (x : α) :
    ∀ l : List α, x ∈ l →
      listSum A (l.map f) = A.add (f x) (listSum A ((eraseOne x l).map f))
  | [], hx => nomatch hx
  | y :: ys, hx => by
    dsimp only [eraseOne]
    cases (inferInstance : Decidable (y = x)) with
    | isTrue hyx =>
      rw [if_pos hyx, hyx]; rfl
    | isFalse hyx =>
      rw [if_neg hyx]
      have hxys : x ∈ ys := by
        cases List.mem_cons.mp hx with
        | inl hxy => exact False.elim (hyx hxy.symm)
        | inr h => exact h
      dsimp only [List.map, listSum]
      rw [listSum_map_eraseOne A f x ys hxys]
      rw [← A.add_assoc, A.add_comm (f y) (f x), A.add_assoc]

private theorem listSum_map_perm {α : Type} [DecidableEq α] (A : AbGroupData) (f : α → A.Carrier) :
    ∀ (l₁ l₂ : List α), l₁.Nodup → l₂.Nodup → (∀ z, z ∈ l₁ ↔ z ∈ l₂) →
      listSum A (l₁.map f) = listSum A (l₂.map f)
  | [], l₂, _, _, hiff => by
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have hy : y ∈ ([] : List α) := (hiff y).mpr List.mem_cons_self
      nomatch hy
  | x :: xs, l₂, hnd1, hnd2, hiff => by
    rcases List.nodup_cons.mp hnd1 with ⟨hxnot, hxsnd⟩
    have hxl2 : x ∈ l₂ := (hiff x).mp List.mem_cons_self
    have hnd2' : (eraseOne x l₂).Nodup := nodup_eraseOne x l₂ hnd2
    have hiff' : ∀ z, z ∈ xs ↔ z ∈ eraseOne x l₂ := by
      intro z
      rw [mem_eraseOne_iff x z l₂ hnd2, ← hiff z]
      constructor
      · intro hz
        refine ⟨List.mem_cons_of_mem x hz, ?_⟩
        intro hzx; rw [hzx] at hz; exact hxnot hz
      · rintro ⟨hz, hne⟩
        cases List.mem_cons.mp hz with
        | inl hzx => exact False.elim (hne hzx)
        | inr h => exact h
    rw [listSum_map_eraseOne A f x l₂ hxl2]
    dsimp only [List.map, listSum]
    rw [listSum_map_perm A f xs (eraseOne x l₂) hxsnd hnd2' hiff']

private theorem finGroup_mul_left_inj (Γ : FinGroup) (σ a b : Γ.G)
    (h : Γ.mul σ a = Γ.mul σ b) : a = b := by
  have h1 := congrArg (Γ.mul (Γ.inv σ)) h
  rw [← Γ.mul_assoc, ← Γ.mul_assoc, Γ.mul_left_inv, Γ.one_mul, Γ.one_mul] at h1
  exact h1

private theorem nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hxnot, hxsnd⟩
    refine List.nodup_cons.mpr ⟨?_, nodup_map_inj f hinj xs hxsnd⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hys, hyx⟩
    have : y = x := hinj y x hyx
    rw [this] at hys
    exact hxnot hys

/-! ## Section 2: Part 1a — Galois Action on Numerical Classes & Galois Norm Descent -/

private theorem numZero_galois (D : GaloisIntersectionData) (σ : D.Γ.G) (L : D.PicK.Carrier)
    (hL : NumZero D L) : NumZero D (D.actPic σ L) := by
  intro C
  have hC : D.actCurve σ (D.actCurve (D.Γ.inv σ) C) = C := by
    rw [← D.actCurve_mul, D.Γ.mul_right_inv, D.actCurve_one]
  rw [← hC, D.pair_galois]
  exact hL (D.actCurve (D.Γ.inv σ) C)

private theorem numEq_galois (D : GaloisIntersectionData) (σ : D.Γ.G) (L₁ L₂ : D.PicK.Carrier)
    (h : NumEq D L₁ L₂) : NumEq D (D.actPic σ L₁) (D.actPic σ L₂) := by
  unfold NumEq
  rw [← D.actPic_neg, ← D.actPic_add]
  exact numZero_galois D σ _ h

private theorem galoisNorm_inv (D : GaloisIntersectionData) (L : D.PicK.Carrier) (σ : D.Γ.G) :
    D.actPic σ (galoisNorm D L) = galoisNorm D L := by
  let _ : DecidableEq D.Γ.G := D.Γ.decEq
  unfold galoisNorm
  rw [actPic_listSum]
  have hmap : (D.Γ.elems.map (fun τ => D.actPic τ L)).map (D.actPic σ) =
              (D.Γ.elems.map (D.Γ.mul σ)).map (fun τ => D.actPic τ L) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro τ _
    exact (D.actPic_mul σ τ L).symm
  rw [hmap]
  have hnd1 : (D.Γ.elems.map (D.Γ.mul σ)).Nodup :=
    nodup_map_inj (D.Γ.mul σ) (finGroup_mul_left_inj D.Γ σ) D.Γ.elems D.Γ.elems_nodup
  have hiff : ∀ τ : D.Γ.G, τ ∈ D.Γ.elems.map (D.Γ.mul σ) ↔ τ ∈ D.Γ.elems := by
    intro τ
    constructor
    · intro _; exact D.Γ.elems_complete τ
    · intro _
      refine List.mem_map.mpr ⟨D.Γ.mul (D.Γ.inv σ) τ, D.Γ.elems_complete _, ?_⟩
      rw [← D.Γ.mul_assoc, D.Γ.mul_right_inv, D.Γ.one_mul]
  exact listSum_map_perm D.PicK (fun τ => D.actPic τ L) _ D.Γ.elems hnd1 D.Γ.elems_nodup hiff

private theorem pair_nsmul (D : GaloisIntersectionData) (L : D.PicK.Carrier) (C : D.CurveK) :
    ∀ n : Nat, D.pair (nsmul D.PicK n L) C = (n : Int) * D.pair L C
  | 0 => by
    dsimp only [nsmul]
    rw [D.pair_zero_left]
    omega
  | n + 1 => by
    dsimp only [nsmul]
    rw [D.pair_add_left, pair_nsmul D L C n]
    have hnat : ((n + 1 : Nat) : Int) = (n : Int) + 1 := rfl
    rw [hnat, Int.add_mul, Int.one_mul]

private theorem pair_listSum_eq (D : GaloisIntersectionData) (L : D.PicK.Carrier)
    (hinv : ∀ σ, NumEq D (D.actPic σ L) L) (C : D.CurveK) :
    ∀ xs : List D.Γ.G,
      D.pair (listSum D.PicK (xs.map (fun σ => D.actPic σ L))) C = (xs.length : Int) * D.pair L C
  | [] => by
    dsimp only [List.map, listSum, List.length]
    rw [D.pair_zero_left]
    omega
  | σ :: xs => by
    dsimp only [List.map, listSum, List.length]
    rw [D.pair_add_left, pair_listSum_eq D L hinv C xs]
    have hσ : D.pair (D.actPic σ L) C = D.pair L C := by
      have hz := hinv σ C
      rw [D.pair_add_left, D.pair_neg_left] at hz
      omega
    rw [hσ]
    have hnat : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := rfl
    rw [hnat, Int.add_mul, Int.one_mul]
    omega

private theorem galoisNorm_numEq (D : GaloisIntersectionData) (L : D.PicK.Carrier)
    (hinv : ∀ σ, NumEq D (D.actPic σ L) L) :
    NumEq D (galoisNorm D L) (nsmul D.PicK D.Γ.elems.length L) := by
  intro C
  rw [D.pair_add_left, D.pair_neg_left]
  unfold galoisNorm
  rw [pair_listSum_eq D L hinv C D.Γ.elems, pair_nsmul D L C D.Γ.elems.length]
  omega

private theorem galois_descent_all (D : GaloisIntersectionData) :
    (∀ σ L, NumZero D L → NumZero D (D.actPic σ L)) ∧
    (∀ σ L₁ L₂, NumEq D L₁ L₂ → NumEq D (D.actPic σ L₁) (D.actPic σ L₂)) ∧
    (∀ L σ, D.actPic σ (galoisNorm D L) = galoisNorm D L) ∧
    (∀ L, (∀ σ, NumEq D (D.actPic σ L) L) →
      NumEq D (galoisNorm D L) (nsmul D.PicK D.Γ.elems.length L)) ∧
    (∀ (PicX : Type) (CurveX : Type)
       (pullback : PicX → D.PicK.Carrier)
       (curvePB : CurveX → D.CurveK)
       (pairX : PicX → CurveX → Int),
       (∀ M C, pairX M C = D.pair (pullback M) (curvePB C)) →
       (∀ L, (∀ σ, D.actPic σ L = L) → ∃ M, pullback M = L) →
       (∀ M, NumZero D (pullback M) → ∀ C, pairX M C = 0) ∧
       (∀ L, (∀ σ, NumEq D (D.actPic σ L) L) →
         ∃ M, NumEq D (pullback M) (nsmul D.PicK D.Γ.elems.length L))) := by
  refine ⟨numZero_galois D, numEq_galois D, galoisNorm_inv D, galoisNorm_numEq D, ?_⟩
  intro PicX CurveX pullback curvePB pairX hcompat hsurj
  refine ⟨?_, ?_⟩
  · intro M hzero C
    rw [hcompat M C]
    exact hzero (curvePB C)
  · intro L hinv
    rcases hsurj (galoisNorm D L) (galoisNorm_inv D L) with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rw [hM]
    exact galoisNorm_numEq D L hinv

/-! ## Section 3: Part 1b — Concrete Integral Failure Counterexample -/

private theorem integral_counterexample_proof :
    (∀ σ, NumEq integralCounterexample (integralCounterexample.actPic σ ((1 : Int), (0 : Int))) ((1 : Int), (0 : Int))) ∧
    (¬ ∃ M, (∀ σ, integralCounterexample.actPic σ M = M) ∧
            NumEq integralCounterexample M ((1 : Int), (0 : Int))) := by
  refine ⟨?_, ?_⟩
  · intro σ (c : Int)
    cases σ
    · show ((1 : Int) + -(1 : Int)) * c = 0
      omega
    · show ((1 : Int) + -(1 : Int)) * c = 0
      omega
  · rintro ⟨⟨a, b⟩, hinv, hnum⟩
    have htrue := hinv true
    have h2 : a - b = b := congrArg Prod.snd htrue
    have hc1 := hnum (1 : Int)
    change (a + -(1 : Int)) * 1 = 0 at hc1
    omega

/-! ## Section 4: Part 2a — Positive Cone Conjecture Descent under `Γ`-Invariant Interior -/

private theorem cone_mul_right_inv (A : ConeActionData) (g : A.G) :
    A.gMul g (A.gInv g) = A.gOne := by
  let e : A.G := A.gMul g (A.gInv g)
  have hidem : A.gMul e e = e := by
    dsimp only [e]
    rw [A.gMul_assoc, ← A.gMul_assoc (A.gInv g) g (A.gInv g), A.gMul_left_inv, A.gOne_mul]
  calc e = A.gMul A.gOne e := (A.gOne_mul e).symm
       _ = A.gMul (A.gMul (A.gInv e) e) e := by rw [A.gMul_left_inv]
       _ = A.gMul (A.gInv e) (A.gMul e e) := A.gMul_assoc _ _ _
       _ = A.gMul (A.gInv e) e := by rw [hidem]
       _ = A.gOne := A.gMul_left_inv e

private theorem cone_mul_one (A : ConeActionData) (g : A.G) :
    A.gMul g A.gOne = g := by
  calc A.gMul g A.gOne = A.gMul g (A.gMul (A.gInv g) g) := by rw [A.gMul_left_inv]
       _ = A.gMul (A.gMul g (A.gInv g)) g := (A.gMul_assoc _ _ _).symm
       _ = A.gMul A.gOne g := by rw [cone_mul_right_inv]
       _ = g := A.gOne_mul g

private theorem positive_cone_descent (A : ConeActionData) (Pi IntPi : A.Cone → Prop)
    (hFD : IsFundamentalDomain A Pi IntPi)
    (hGammaInt : ∀ σ x, IntPi x → IntPi (A.actGammaCone σ x)) :
    (∀ z, (∀ σ, A.actGammaCone σ z = z) →
      (∃ g w, IntPi w ∧ A.actGCone g w = z) →
      ∃ g w, (∀ σ, A.actGammaG σ g = g) ∧ IntPi w ∧
             (∀ σ, A.actGammaCone σ w = w) ∧ A.actGCone g w = z) ∧
    (∀ g x, IntPi x → (∀ σ, A.actGammaCone σ x = x) →
      IntPi (A.actGCone g x) → g = A.gOne) := by
  rcases hFD with ⟨_, _, hdisj⟩
  refine ⟨?_, ?_⟩
  · intro z hz ⟨g, w, hwInt, hgw⟩
    have hgInv : ∀ σ, A.actGammaG σ g = g := by
      intro σ
      have h1 : A.actGCone (A.actGammaG σ g) (A.actGammaCone σ w) = A.actGCone g w := by
        rw [← A.compat, hgw, hz σ]
      have h2 : A.actGCone (A.gMul (A.gInv g) (A.actGammaG σ g)) (A.actGammaCone σ w) = w := by
        rw [A.actGCone_mul, h1, ← A.actGCone_mul, A.gMul_left_inv, A.actGCone_one]
      have hsw : IntPi (A.actGammaCone σ w) := hGammaInt σ w hwInt
      have htriv : A.gMul (A.gInv g) (A.actGammaG σ g) = A.gOne :=
        hdisj _ (A.actGammaCone σ w) hsw (h2.symm ▸ hwInt)
      have hmul := congrArg (A.gMul g) htriv
      rw [← A.gMul_assoc, cone_mul_right_inv, A.gOne_mul, cone_mul_one] at hmul
      exact hmul
    have hwInv : ∀ σ, A.actGammaCone σ w = w := by
      intro σ
      have h1 : A.actGCone g (A.actGammaCone σ w) = A.actGCone g w := by
        calc A.actGCone g (A.actGammaCone σ w)
            = A.actGCone (A.actGammaG σ g) (A.actGammaCone σ w) := by rw [hgInv σ]
          _ = A.actGammaCone σ (A.actGCone g w) := (A.compat σ g w).symm
          _ = A.actGammaCone σ z := by rw [hgw]
          _ = z := hz σ
          _ = A.actGCone g w := hgw.symm
      have h2 := congrArg (A.actGCone (A.gInv g)) h1
      rw [← A.actGCone_mul, ← A.actGCone_mul, A.gMul_left_inv, A.actGCone_one, A.actGCone_one] at h2
      exact h2
    exact ⟨g, w, hgInv, hwInt, hwInv, hgw⟩
  · intro g x hx _ hgx
    exact hdisj g x hx hgx

/-! ## Section 5: Part 2b — Obstruction 1 (Non-`Γ`-Invariant Fundamental Domain) -/

private theorem nonInv_obstruction :
    IsFundamentalDomain nonInvCone nonInvPi nonInvPi ∧
    (∃ z, ∀ σ, nonInvCone.actGammaCone σ z = z) ∧
    (∀ g, (∀ σ, nonInvCone.actGammaG σ g = g) → g = nonInvCone.gOne) ∧
    (¬ ∃ w, nonInvPi w ∧ ∀ σ, nonInvCone.actGammaCone σ w = w) := by
  refine ⟨⟨fun _ h => h, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨u, v⟩
    let k : Int := u - v - 1
    let n : Int := k / 4
    refine ⟨n, (u - 2 * n, v + 2 * n), ?_, ?_⟩
    · unfold nonInvPi
      dsimp only
      have hdiv : 4 * (k / 4) + k % 4 = k := Int.mul_ediv_add_emod k 4
      have hmod0 : 0 ≤ k % 4 := Int.emod_nonneg k (by omega)
      have hmod4 : k % 4 < 4 := Int.emod_lt_of_pos k (by omega)
      omega
    · apply Prod.ext <;> dsimp only [nonInvCone] <;> omega
  · intro (g : Int) x hx hgx
    rcases x with ⟨u, v⟩
    unfold nonInvPi at hx hgx
    dsimp only [nonInvCone] at hgx
    change g = 0
    omega
  · refine ⟨((0 : Int), (0 : Int)), fun σ => ?_⟩
    cases σ <;> rfl
  · intro (g : Int) hg
    have ht := hg true
    change -g = g at ht
    change g = 0
    omega
  · rintro ⟨⟨u, v⟩, hpi, hinv⟩
    have ht := hinv true
    have huv : v = u := congrArg Prod.fst ht
    unfold nonInvPi at hpi
    dsimp only at hpi
    omega

/-! ## Section 6: Part 2c — Obstruction 2 (`H¹(Γ, ker)` Index-2 Obstruction & Finite-Index Recovery) -/

private theorem int_mod2_add_bool (a b : Int) :
    ((a + b) % 2 != 0) = xor (a % 2 != 0) (b % 2 != 0) := by
  have ha0 : 0 ≤ a % 2 := Int.emod_nonneg a (by omega)
  have ha2 : a % 2 < 2 := Int.emod_lt_of_pos a (by omega)
  have hb0 : 0 ≤ b % 2 := Int.emod_nonneg b (by omega)
  have hb2 : b % 2 < 2 := Int.emod_lt_of_pos b (by omega)
  have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
  rw [hab]
  have ha_cases : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb_cases : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha_cases with ha | ha <;> rcases hb_cases with hb | hb <;>
    rw [ha, hb] <;> decide

private theorem h1_ker_obstruction :
    (∀ p, tildeAct true (tildeAct true p) = p) ∧
    (∀ p q, tildeAct true (tildeMul p q) = tildeMul (tildeAct true p) (tildeAct true q)) ∧
    (∀ σ p, (tildeAct σ p).1 = p.1) ∧
    (¬ ∃ b : Bool, tildeAct true (1, b) = (1, b)) ∧
    (∀ n : Int, ∃ m : Int, ∃ b : Bool,
      tildeAct true (m, b) = (m, b) ∧ (n = m ∨ n = m + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨n, b⟩
    simp only [tildeAct, ↓reduceIte]
    exact Prod.ext rfl (by cases b <;> cases (n % 2 != 0) <;> rfl)
  · rintro ⟨a, ba⟩ ⟨c, bc⟩
    simp only [tildeAct, tildeMul, ↓reduceIte]
    refine Prod.ext rfl ?_
    rw [int_mod2_add_bool]
    cases ba <;> cases bc <;> cases (a % 2 != 0) <;> cases (c % 2 != 0) <;> rfl
  · intro σ p
    cases σ <;> rfl
  · rintro ⟨b, hb⟩
    have h2 := congrArg Prod.snd hb
    simp only [tildeAct, ↓reduceIte] at h2
    cases b <;> cases h2
  · intro n
    have h0 : 0 ≤ n % 2 := Int.emod_nonneg n (by omega)
    have h2 : n % 2 < 2 := Int.emod_lt_of_pos n (by omega)
    have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hcases with hev | hodd
    · refine ⟨n, false, ?_, Or.inl rfl⟩
      simp only [tildeAct, ↓reduceIte]
      exact Prod.ext rfl (by rw [hev]; rfl)
    · refine ⟨n - 1, false, ?_, Or.inr (by omega)⟩
      simp only [tildeAct, ↓reduceIte]
      have hsub : (n - 1) % 2 = 0 := by omega
      exact Prod.ext rfl (by rw [hsub]; rfl)

end OMA.P_mo_395976

theorem OMA.solution : type_of% @OMA.S_mo_395976.main :=
  ⟨OMA.P_mo_395976.galois_descent_all,
   OMA.P_mo_395976.integral_counterexample_proof,
   OMA.P_mo_395976.positive_cone_descent,
   OMA.P_mo_395976.nonInv_obstruction,
   OMA.P_mo_395976.h1_ker_obstruction⟩
