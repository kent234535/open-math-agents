import OMAStatements.S_mo_393354

/-!
# Proof of MathOverflow 393354: Persistent Homotopy Groups

Constructive, first-principles proof of `OMA.S_mo_393354.main`:
1. Gabriel / Crawley-Boevey barcode decomposition over any `SimpleField K` for all finite lengths
   `m`, via inductive elder-rule lower-triangular row + arbitrary column Gaussian elimination.
2. Barcode uniqueness via constructive Steinitz exchange (`linMap_injective_le`) and inclusion-
   exclusion on rank counts `c(b, d)`.
3. Indecomposability and non-interval obstruction for `ℤ --(×p)--> ℤ` (`p ≥ 2`) and the finite
   abelian persistence module `ℤ/2ℤ --(×2)--> ℤ/4ℤ`.
4. Rationalization recovery `ℚ --(×p)--> ℚ ≃ I_{[0, 1]}(ℚ)` for `p ≥ 2`.
5. Non-abelian indecomposability and non-interval obstruction for `C_2 ↪ S_3`.
-/

namespace OMA.P_mo_393354

open OMA.S_mo_393354

/-! ### Section 1: Basic `SimpleField` and Coordinate Linear Algebra -/

private lemma sf_add_zero {K : Type} (F : SimpleField K) (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private lemma sf_add_neg_cancel {K : Type} (F : SimpleField K) (a : K) :
    F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.neg_add_cancel]

private lemma sf_mul_one {K : Type} (F : SimpleField K) (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private lemma sf_add_mul {K : Type} (F : SimpleField K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

private lemma sf_mul_zero {K : Type} (F : SimpleField K) (a : K) : F.mul a F.zero = F.zero := by
  have h1 : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.mul_add, F.zero_add]
  have h2 := congrArg (F.add (F.neg (F.mul a F.zero))) h1
  rw [← F.add_assoc, F.neg_add_cancel, F.zero_add] at h2
  exact h2

private lemma sf_zero_mul {K : Type} (F : SimpleField K) (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, sf_mul_zero]

private lemma sf_add_left_cancel {K : Type} (F : SimpleField K) {a b c : K}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

private lemma sf_mul_neg {K : Type} (F : SimpleField K) (a b : K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply sf_add_left_cancel F (a := F.mul a b)
  rw [← F.mul_add, sf_add_neg_cancel, sf_mul_zero, sf_add_neg_cancel]

private lemma sf_neg_mul {K : Type} (F : SimpleField K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, sf_mul_neg, F.mul_comm]

private lemma sf_mul_inv_cancel {K : Type} (F : SimpleField K) {a : K} (ha : a ≠ F.zero) :
    F.mul a (F.inv a) = F.one := by
  rw [F.mul_comm, F.inv_mul_cancel a ha]

private lemma sf_inv_ne_zero {K : Type} (F : SimpleField K) {a : K} (ha : a ≠ F.zero) :
    F.inv a ≠ F.zero := by
  intro h
  have h1 := F.inv_mul_cancel a ha
  rw [h, sf_zero_mul] at h1
  exact F.zero_ne_one h1

private def vzero {K : Type} (F : SimpleField K) (d : Nat) : Fin d → K :=
  fun _ => F.zero

private def vbasis {K : Type} (F : SimpleField K) {d : Nat} (i : Fin d) : Fin d → K :=
  fun j => if j = i then F.one else F.zero

private def linMap_id {K : Type} (F : SimpleField K) (d : Nat) : LinMap F d d where
  toFun := fun u => u
  map_add := fun _ _ _ => rfl
  map_smul := fun _ _ _ => rfl

private def linMap_comp {K : Type} {F : SimpleField K} {d₁ d₂ d₃ : Nat}
    (g : LinMap F d₂ d₃) (f : LinMap F d₁ d₂) : LinMap F d₁ d₃ where
  toFun := fun u => g.toFun (f.toFun u)
  map_add := fun u v j => by
    have h1 : f.toFun (fun i => F.add (u i) (v i)) =
        fun k => F.add (f.toFun u k) (f.toFun v k) := funext (f.map_add u v)
    rw [h1, g.map_add]
  map_smul := fun c u j => by
    have h1 : f.toFun (fun i => F.mul c (u i)) =
        fun k => F.mul c (f.toFun u k) := funext (f.map_smul c u)
    rw [h1, g.map_smul]

private lemma linMap_map_zero {K : Type} {F : SimpleField K} {d₁ d₂ : Nat}
    (f : LinMap F d₁ d₂) (j : Fin d₂) : f.toFun (vzero F d₁) j = F.zero := by
  have h : (fun i : Fin d₁ => F.mul F.zero (vzero F d₁ i)) = vzero F d₁ := funext (fun _ => sf_mul_zero F F.zero)
  have h1 := f.map_smul F.zero (vzero F d₁) j
  rw [h] at h1
  rw [h1, sf_zero_mul]

private lemma linMap_map_neg {K : Type} {F : SimpleField K} {d₁ d₂ : Nat}
    (f : LinMap F d₁ d₂) (u : Fin d₁ → K) (j : Fin d₂) :
    f.toFun (fun i => F.neg (u i)) j = F.neg (f.toFun u j) := by
  apply sf_add_left_cancel F (a := f.toFun u j)
  rw [← f.map_add, sf_add_neg_cancel]
  have h : (fun i => F.add (u i) (F.neg (u i))) = vzero F d₁ :=
    funext (fun i => sf_add_neg_cancel F (u i))
  rw [h, linMap_map_zero]

private lemma linMap_eq_of_basis {K : Type} {F : SimpleField K} {d₁ d₂ : Nat}
    (f g : LinMap F d₁ d₂)
    (h : ∀ i : Fin d₁, f.toFun (vbasis F i) = g.toFun (vbasis F i)) :
    ∀ u : Fin d₁ → K, f.toFun u = g.toFun u := by
  intro u
  have hdecomp : ∀ (l : List (Fin d₁)) (w : Fin d₁ → K),
      (∀ i : Fin d₁, i ∉ l → w i = F.zero) →
      f.toFun w = g.toFun w := by
    intro l
    induction l with
    | nil =>
      intro w hw
      have hw0 : w = vzero F d₁ := funext (fun i => hw i (by simp))
      rw [hw0]
      exact funext (fun j => by rw [linMap_map_zero, linMap_map_zero])
    | cons a as ih =>
      intro w hw
      let w' : Fin d₁ → K := fun i => if i = a then F.zero else w i
      have hw_eq : w = fun i => F.add (F.mul (w a) (vbasis F a i)) (w' i) := by
        funext i
        dsimp only [vbasis, w']
        by_cases hia : i = a
        · subst hia; simp [sf_mul_one, sf_add_zero]
        · simp [hia, sf_mul_zero, F.zero_add]
      have hw'_zero : ∀ i : Fin d₁, i ∉ as → w' i = F.zero := by
        intro i hi
        dsimp only [w']
        by_cases hia : i = a
        · simp [hia]
        · simp [hia]; exact hw i (fun hm => by rcases List.mem_cons.mp hm with rfl | h2; exact hia rfl; exact hi h2)
      rw [hw_eq]
      funext j
      rw [f.map_add, g.map_add, f.map_smul, g.map_smul, h a, ih w' hw'_zero]
  exact hdecomp (List.finRange d₁) u (fun i hi => absurd (List.mem_finRange i) hi)

private def linIso_refl {K : Type} (F : SimpleField K) (d : Nat) : LinIso F d d where
  toMap := linMap_id F d
  invMap := linMap_id F d
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def linIso_symm {K : Type} {F : SimpleField K} {d₁ d₂ : Nat}
    (e : LinIso F d₁ d₂) : LinIso F d₂ d₁ where
  toMap := e.invMap
  invMap := e.toMap
  left_inv := e.right_inv
  right_inv := e.left_inv

private def linIso_trans {K : Type} {F : SimpleField K} {d₁ d₂ d₃ : Nat}
    (e₁ : LinIso F d₁ d₂) (e₂ : LinIso F d₂ d₃) : LinIso F d₁ d₃ where
  toMap := linMap_comp e₂.toMap e₁.toMap
  invMap := linMap_comp e₁.invMap e₂.invMap
  left_inv := fun u => by show e₁.invMap.toFun (e₂.invMap.toFun (e₂.toMap.toFun (e₁.toMap.toFun u))) = u; rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun v => by show e₂.toMap.toFun (e₁.toMap.toFun (e₁.invMap.toFun (e₂.invMap.toFun v))) = v; rw [e₁.right_inv, e₂.right_inv]

/-- Scale coordinate `i` by nonzero `c`. -/
private def scaleIso {K : Type} (F : SimpleField K) {d : Nat} (i : Fin d)
    (c : K) (hc : c ≠ F.zero) : LinIso F d d where
  toMap :=
    { toFun := fun u k => if k = i then F.mul c (u k) else u k
      map_add := fun u v k => by dsimp only; split; exact F.mul_add c _ _; rfl
      map_smul := fun s u k => by
        dsimp only; split
        · rw [← F.mul_assoc, F.mul_comm c s, F.mul_assoc]
        · rfl }
  invMap :=
    { toFun := fun u k => if k = i then F.mul (F.inv c) (u k) else u k
      map_add := fun u v k => by dsimp only; split; exact F.mul_add (F.inv c) _ _; rfl
      map_smul := fun s u k => by
        dsimp only; split
        · rw [← F.mul_assoc, F.mul_comm (F.inv c) s, F.mul_assoc]
        · rfl }
  left_inv := fun u => funext fun k => by
    dsimp only; split
    · rw [← F.mul_assoc, F.inv_mul_cancel c hc, F.one_mul]
    · rfl
  right_inv := fun u => funext fun k => by
    dsimp only; split
    · rw [← F.mul_assoc, sf_mul_inv_cancel F hc, F.one_mul]
    · rfl

/-- Add `c` times coordinate `j` to coordinate `i` (`i ≠ j`). -/
private def addCoordIso {K : Type} (F : SimpleField K) {d : Nat} (i j : Fin d)
    (hij : i ≠ j) (c : K) : LinIso F d d where
  toMap :=
    { toFun := fun u k => if k = i then F.add (u i) (F.mul c (u j)) else u k
      map_add := fun u v k => by
        dsimp only; split
        · rw [F.mul_add, F.add_assoc, F.add_assoc, ← F.add_assoc (v i),
            F.add_comm (v i) (F.mul c (u j)), F.add_assoc (F.mul c (u j))]
        · rfl
      map_smul := fun s u k => by
        dsimp only; split
        · rw [F.mul_add, ← F.mul_assoc, F.mul_comm c s, F.mul_assoc]
        · rfl }
  invMap :=
    { toFun := fun u k => if k = i then F.add (u i) (F.mul (F.neg c) (u j)) else u k
      map_add := fun u v k => by
        dsimp only; split
        · rw [F.mul_add, F.add_assoc, F.add_assoc, ← F.add_assoc (v i),
            F.add_comm (v i) (F.mul (F.neg c) (u j)), F.add_assoc (F.mul (F.neg c) (u j))]
        · rfl
      map_smul := fun s u k => by
        dsimp only; split
        · rw [F.mul_add, ← F.mul_assoc, F.mul_comm (F.neg c) s, F.mul_assoc]
        · rfl }
  left_inv := fun u => funext fun k => by
    dsimp only
    by_cases hki : k = i
    · subst hki
      have hji : j ≠ k := fun h => hij h.symm
      simp only [ite_true, hji, ite_false]
      rw [F.add_assoc, sf_neg_mul, sf_add_neg_cancel, sf_add_zero]
    · simp only [hki, ite_false]
  right_inv := fun u => funext fun k => by
    dsimp only
    by_cases hki : k = i
    · subst hki
      have hji : j ≠ k := fun h => hij h.symm
      simp only [ite_true, hji, ite_false]
      rw [F.add_assoc, sf_neg_mul, F.neg_add_cancel, sf_add_zero]
    · simp only [hki, ite_false]

/-- Swap coordinates `i` and `j`. -/
private def swapIso {K : Type} (F : SimpleField K) {d : Nat} (i j : Fin d) : LinIso F d d where
  toMap :=
    { toFun := fun u k => if k = i then u j else if k = j then u i else u k
      map_add := fun u v k => by dsimp only; split; rfl; split <;> rfl
      map_smul := fun c u k => by dsimp only; split; rfl; split <;> rfl }
  invMap :=
    { toFun := fun u k => if k = i then u j else if k = j then u i else u k
      map_add := fun u v k => by dsimp only; split; rfl; split <;> rfl
      map_smul := fun c u k => by dsimp only; split; rfl; split <;> rfl }
  left_inv := fun u => funext fun k => by
    dsimp only
    by_cases hki : k = i
    · subst hki
      by_cases hij : k = j
      · subst hij; simp
      · have hji : j ≠ k := fun h => hij h.symm
        simp [hji]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  right_inv := fun u => funext fun k => by
    dsimp only
    by_cases hki : k = i
    · subst hki
      by_cases hij : k = j
      · subst hij; simp
      · have hji : j ≠ k := fun h => hij h.symm
        simp [hji]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]

/-- Linear isomorphism induced by a bijection `Fin d₁ ≃ Fin d₂`. -/
private def reindexIso {K : Type} (F : SimpleField K) {d₁ d₂ : Nat}
    (toF : Fin d₁ → Fin d₂) (invF : Fin d₂ → Fin d₁)
    (hli : ∀ i, invF (toF i) = i) (hri : ∀ j, toF (invF j) = j) : LinIso F d₁ d₂ where
  toMap :=
    { toFun := fun u j => u (invF j)
      map_add := fun _ _ _ => rfl
      map_smul := fun _ _ _ => rfl }
  invMap :=
    { toFun := fun v i => v (toF i)
      map_add := fun _ _ _ => rfl
      map_smul := fun _ _ _ => rfl }
  left_inv := fun u => funext fun i => congrArg u (hli i)
  right_inv := fun v => funext fun j => congrArg v (hri j)

/-- Constructive search for a nonzero coordinate of a vector `v : Fin d → K`. -/
private def findNonzeroCoord {K : Type} (F : SimpleField K) {d : Nat} (v : Fin d → K) :
    Option (Fin d) :=
  letI := F.decEq
  (List.finRange d).find? (fun j => decide (v j ≠ F.zero))

private lemma findNonzeroCoord_some {K : Type} (F : SimpleField K) {d : Nat} (v : Fin d → K)
    {j : Fin d} (hj : findNonzeroCoord F v = some j) : v j ≠ F.zero := by
  let _ := F.decEq
  unfold findNonzeroCoord at hj
  have hmem := List.find?_some hj
  exact of_decide_eq_true hmem

private lemma findNonzeroCoord_none {K : Type} (F : SimpleField K) {d : Nat} (v : Fin d → K)
    (hnone : findNonzeroCoord F v = none) : v = vzero F d := by
  let _ := F.decEq
  unfold findNonzeroCoord at hnone
  funext j
  have h1 := List.find?_eq_none.mp hnone j (List.mem_finRange j)
  by_cases hne : v j = F.zero
  · exact hne
  · exact absurd (decide_eq_true hne) h1

/-- Constructive Steinitz exchange: an injective linear map `K^{d₁} → K^{d₂}` forces `d₁ ≤ d₂`. -/
private theorem linMap_injective_le {K : Type} (F : SimpleField K) :
    ∀ (d₁ d₂ : Nat) (f : LinMap F d₁ d₂),
      (∀ u v : Fin d₁ → K, f.toFun u = f.toFun v → u = v) → d₁ ≤ d₂ := by
  intro d₁
  induction d₁ with
  | zero => intro d₂ _ _; exact Nat.zero_le d₂
  | succ n ih =>
    intro d₂ f hinj
    let e0 : Fin (n + 1) → K := vbasis F ⟨0, Nat.zero_lt_succ n⟩
    have he0_ne : f.toFun e0 ≠ vzero F d₂ := by
      intro h0
      have h0' : f.toFun e0 = f.toFun (vzero F (n + 1)) :=
        h0.trans (funext fun j => (linMap_map_zero f j).symm)
      have heq := hinj e0 (vzero F (n + 1)) h0'
      have h1 : e0 ⟨0, Nat.zero_lt_succ n⟩ = vzero F (n + 1) ⟨0, Nat.zero_lt_succ n⟩ :=
        congrFun heq ⟨0, Nat.zero_lt_succ n⟩
      exact F.zero_ne_one h1.symm
    cases hfind : findNonzeroCoord F (f.toFun e0) with
    | none => exact absurd (findNonzeroCoord_none F (f.toFun e0) hfind) he0_ne
    | some j0 =>
      have hj0 : f.toFun e0 j0 ≠ F.zero := findNonzeroCoord_some F (f.toFun e0) hfind
      cases d₂ with
      | zero => exact Fin.elim0 j0
      | succ m =>
        let sw := swapIso F ⟨0, Nat.zero_lt_succ m⟩ j0
        let f' : LinMap F (n + 1) (m + 1) := linMap_comp sw.toMap f
        let c : K := f'.toFun e0 ⟨0, Nat.zero_lt_succ m⟩
        have hc : c ≠ F.zero := by
          dsimp only [c, f', sw, linMap_comp, swapIso]
          simp [hj0]
        let liftTail : (Fin n → K) → (Fin (n + 1) → K) := fun u i =>
          match i with
          | ⟨0, _⟩ => F.zero
          | ⟨k + 1, hk⟩ => u ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        let g : LinMap F n m :=
          { toFun := fun u k =>
              let w := f'.toFun (liftTail u)
              let α := F.mul (F.neg (F.inv c)) (w ⟨0, Nat.zero_lt_succ m⟩)
              F.add (w ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
                (F.mul α (f'.toFun e0 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))
            map_add := fun u v k => by
              have hl : liftTail (fun i => F.add (u i) (v i)) =
                  fun i => F.add (liftTail u i) (liftTail v i) := by
                funext i; rcases i with ⟨_ | r, hr⟩
                · exact (F.zero_add F.zero).symm
                · rfl
              dsimp only
              rw [hl]
              have h0 := f'.map_add (liftTail u) (liftTail v) ⟨0, Nat.zero_lt_succ m⟩
              have hk := f'.map_add (liftTail u) (liftTail v) ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
              rw [h0, hk, F.mul_add, sf_add_mul]
              rw [F.add_assoc, F.add_assoc, ← F.add_assoc (f'.toFun (liftTail v) _),
                F.add_comm (f'.toFun (liftTail v) _), F.add_assoc]
            map_smul := fun s u k => by
              have hl : liftTail (fun i => F.mul s (u i)) =
                  fun i => F.mul s (liftTail u i) := by
                funext i; rcases i with ⟨_ | r, hr⟩
                · exact (sf_mul_zero F s).symm
                · rfl
              dsimp only
              rw [hl]
              have h0 := f'.map_smul s (liftTail u) ⟨0, Nat.zero_lt_succ m⟩
              have hk := f'.map_smul s (liftTail u) ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
              rw [h0, hk, F.mul_add]
              congr 1
              rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.neg (F.inv c)) s, F.mul_assoc,
                F.mul_assoc, ← F.mul_assoc (F.neg (F.inv c)), ← F.mul_assoc s] }
        have hginj : ∀ u v : Fin n → K, g.toFun u = g.toFun v → u = v := by
          intro u v huv
          let d_vec : Fin n → K := fun i => F.add (u i) (F.neg (v i))
          have hgd : g.toFun d_vec = vzero F m := by
            funext k
            have h1 := g.map_add u (fun i => F.neg (v i)) k
            have h2 := linMap_map_neg g v k
            show g.toFun (fun i => F.add (u i) (F.neg (v i))) k = F.zero
            rw [h1, h2, huv, sf_add_neg_cancel]
          let w := f'.toFun (liftTail d_vec)
          let α := F.mul (F.neg (F.inv c)) (w ⟨0, Nat.zero_lt_succ m⟩)
          let z : Fin (n + 1) → K := fun i => F.add (liftTail d_vec i) (F.mul α (e0 i))
          have hf'z : f'.toFun z = vzero F (m + 1) := by
            funext k
            rw [f'.map_add, f'.map_smul]
            rcases k with ⟨_ | r, hr⟩
            · show F.add (w ⟨0, Nat.zero_lt_succ m⟩) (F.mul α c) = F.zero
              dsimp only [α]
              rw [F.mul_assoc, F.mul_comm (w ⟨0, Nat.zero_lt_succ m⟩) c, ← F.mul_assoc,
                sf_neg_mul, F.inv_mul_cancel c hc, sf_neg_mul, F.one_mul, sf_add_neg_cancel]
            · exact congrFun hgd ⟨r, Nat.lt_of_succ_lt_succ hr⟩
          have hfz : f.toFun z = vzero F (m + 1) := by
            have h1 := congrArg sw.invMap.toFun hf'z
            have h2 : sw.invMap.toFun (f'.toFun z) = f.toFun z := sw.left_inv (f.toFun z)
            rw [h2] at h1
            rw [h1]
            exact funext fun k => linMap_map_zero sw.invMap k
          have hz0 : z = vzero F (n + 1) :=
            hinj z (vzero F (n + 1)) (hfz.trans (funext fun k => (linMap_map_zero f k).symm))
          funext i
          have hi := congrFun hz0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          have he0i : e0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = F.zero := by
            show (if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩
              then F.one else F.zero) = F.zero
            simp
          change F.add (d_vec i) (F.mul α (e0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) = F.zero at hi
          rw [he0i, sf_mul_zero, sf_add_zero] at hi
          have h3 := congrArg (F.add (v i)) hi
          rw [F.add_comm (v i), F.add_assoc, F.neg_add_cancel, sf_add_zero, sf_add_zero] at h3
          exact h3
        exact Nat.succ_le_succ (ih m g hginj)

/-! ### Section 2: Persistence Module Isomorphisms & Barcode Helpers -/

private def vecPersIso_refl {K : Type} {F : SimpleField K} {m : Nat} (M : VecPers F m) :
    VecPersIso M M where
  iso := fun i => linIso_refl F (M.dim i)
  comm := fun _ _ _ => rfl

private def vecPersIso_symm {K : Type} {F : SimpleField K} {m : Nat} {M N : VecPers F m}
    (Φ : VecPersIso M N) : VecPersIso N M where
  iso := fun i => linIso_symm (Φ.iso i)
  comm := fun i hi v => by
    have h := Φ.comm i hi ((Φ.iso ⟨i, Nat.lt_of_succ_lt hi⟩).invMap.toFun v)
    rw [(Φ.iso ⟨i, Nat.lt_of_succ_lt hi⟩).right_inv] at h
    have h2 := congrArg (Φ.iso ⟨i + 1, hi⟩).invMap.toFun h
    rw [(Φ.iso ⟨i + 1, hi⟩).left_inv] at h2
    exact h2.symm

private def vecPersIso_trans {K : Type} {F : SimpleField K} {m : Nat} {M N P : VecPers F m}
    (Φ : VecPersIso M N) (Ψ : VecPersIso N P) : VecPersIso M P where
  iso := fun i => linIso_trans (Φ.iso i) (Ψ.iso i)
  comm := fun i hi u => by
    show (Ψ.iso ⟨i + 1, hi⟩).toMap.toFun ((Φ.iso ⟨i + 1, hi⟩).toMap.toFun ((M.trans i hi).toFun u)) =
      (P.trans i hi).toFun ((Ψ.iso ⟨i, Nat.lt_of_succ_lt hi⟩).toMap.toFun
        ((Φ.iso ⟨i, Nat.lt_of_succ_lt hi⟩).toMap.toFun u))
    rw [Φ.comm i hi u, Ψ.comm i hi]

private lemma findPosFin_get {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (p : Fin l.length),
      findPosFin l (l.get p) = some p
  | [], _, p => Fin.elim0 p
  | a :: as, _, ⟨0, _⟩ => by
    simp [findPosFin]
  | a :: as, hnd, ⟨k + 1, hk⟩ => by
    rw [List.nodup_cons] at hnd
    have hne : a ≠ as.get ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := fun heq =>
      hnd.1 (heq ▸ List.get_mem as ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
    unfold findPosFin
    dsimp only [List.get]
    simp only [hne, ite_false]
    rw [findPosFin_get as hnd.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩]
    rfl

private lemma findPosFin_some_eq {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α) (p : Fin l.length),
      findPosFin l x = some p → l.get p = x
  | [], _, _, h => by cases h
  | a :: as, x, p, h => by
    dsimp only [findPosFin] at h
    by_cases hax : a = x
    · simp only [hax, ite_true, Option.some.injEq] at h
      subst h; exact hax
    · simp only [hax, ite_false] at h
      cases h2 : findPosFin as x with
      | none => rw [h2] at h; cases h
      | some q =>
        rw [h2] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact findPosFin_some_eq as x q h2

private lemma findPosFin_none_iff {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α), findPosFin l x = none ↔ x ∉ l
  | [], x => by simp [findPosFin]
  | a :: as, x => by
    dsimp only [findPosFin]
    by_cases hax : a = x
    · subst hax; simp
    · simp only [hax, ite_false, Option.map_eq_none_iff, List.mem_cons]
      rw [findPosFin_none_iff as x]
      exact ⟨fun h hm => by rcases hm with rfl | h2; exact hax rfl; exact h h2,
        fun h hm => h (Or.inr hm)⟩

private lemma nodup_filter {α : Type} (P : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter P).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    cases P a
    · exact nodup_filter P as hnd.2
    · simp only [ite_true]
      rw [List.nodup_cons]
      exact ⟨fun h => hnd.1 (List.mem_filter.mp h).1, nodup_filter P as hnd.2⟩

private lemma activeBarIndices_nodup {m : Nat} (B : List (Interval m)) (i : Fin m) :
    (activeBarIndices B i).Nodup :=
  nodup_filter _ _ (List.nodup_finRange B.length)

private lemma mem_activeBarIndices {m : Nat} (B : List (Interval m)) (i : Fin m)
    (idx : Fin B.length) :
    idx ∈ activeBarIndices B i ↔ (B.get idx).contains i = true := by
  unfold activeBarIndices
  simp [List.mem_filter, List.mem_finRange]

/-- Permuting a barcode (via a bijection on `Fin B.length` preserving intervals) gives an
isomorphism of `barcodePers`. -/
private def barcodePers_permIso {K : Type} (F : SimpleField K) {m : Nat}
    (B₁ B₂ : List (Interval m))
    (toF : Fin B₁.length → Fin B₂.length) (invF : Fin B₂.length → Fin B₁.length)
    (hli : ∀ idx, invF (toF idx) = idx) (hri : ∀ idx, toF (invF idx) = idx)
    (heq : ∀ idx, B₂.get (toF idx) = B₁.get idx) :
    VecPersIso (barcodePers F m B₁) (barcodePers F m B₂) := by
  have heq_inv : ∀ idx, B₁.get (invF idx) = B₂.get idx := fun idx => by
    have h := heq (invF idx); rw [hri] at h; exact h.symm
  have hmap_pos : ∀ (i : Fin m) (p : Fin (activeBarIndices B₁ i).length),
      ∃ q : Fin (activeBarIndices B₂ i).length,
        findPosFin (activeBarIndices B₂ i) (toF ((activeBarIndices B₁ i).get p)) = some q := by
    intro i p
    have hmem1 : (activeBarIndices B₁ i).get p ∈ activeBarIndices B₁ i := List.get_mem _ _
    have hmem2 : toF ((activeBarIndices B₁ i).get p) ∈ activeBarIndices B₂ i := by
      rw [mem_activeBarIndices, heq]; exact (mem_activeBarIndices B₁ i _).mp hmem1
    cases h : findPosFin (activeBarIndices B₂ i) (toF ((activeBarIndices B₁ i).get p)) with
    | none => exact absurd hmem2 ((findPosFin_none_iff _ _).mp h)
    | some q => exact ⟨q, rfl⟩
  let mapIdx : ∀ (i : Fin m), Fin (activeBarIndices B₁ i).length →
      Fin (activeBarIndices B₂ i).length := fun i p =>
    match h : findPosFin (activeBarIndices B₂ i) (toF ((activeBarIndices B₁ i).get p)) with
    | some q => q
    | none =>
      absurd (by
        have hmem1 := List.get_mem (activeBarIndices B₁ i) p
        rw [mem_activeBarIndices, heq]
        exact (mem_activeBarIndices B₁ i _).mp hmem1) ((findPosFin_none_iff _ _).mp h)
  let invIdx : ∀ (i : Fin m), Fin (activeBarIndices B₂ i).length →
      Fin (activeBarIndices B₁ i).length := fun i q =>
    match h : findPosFin (activeBarIndices B₁ i) (invF ((activeBarIndices B₂ i).get q)) with
    | some p => p
    | none =>
      absurd (by
        have hmem2 := List.get_mem (activeBarIndices B₂ i) q
        rw [mem_activeBarIndices, heq_inv]
        exact (mem_activeBarIndices B₂ i _).mp hmem2) ((findPosFin_none_iff _ _).mp h)
  have hmap_get : ∀ i p,
      (activeBarIndices B₂ i).get (mapIdx i p) = toF ((activeBarIndices B₁ i).get p) := by
    intro i p
    dsimp only [mapIdx]
    split
    · rename_i q hq; exact findPosFin_some_eq _ _ q hq
    · rename_i hnone
      exact absurd (by
        have hmem1 := List.get_mem (activeBarIndices B₁ i) p
        rw [mem_activeBarIndices, heq]
        exact (mem_activeBarIndices B₁ i _).mp hmem1) ((findPosFin_none_iff _ _).mp hnone)
  have hinv_get : ∀ i q,
      (activeBarIndices B₁ i).get (invIdx i q) = invF ((activeBarIndices B₂ i).get q) := by
    intro i q
    dsimp only [invIdx]
    split
    · rename_i p hp; exact findPosFin_some_eq _ _ p hp
    · rename_i hnone
      exact absurd (by
        have hmem2 := List.get_mem (activeBarIndices B₂ i) q
        rw [mem_activeBarIndices, heq_inv]
        exact (mem_activeBarIndices B₂ i _).mp hmem2) ((findPosFin_none_iff _ _).mp hnone)
  have hli_idx : ∀ i p, invIdx i (mapIdx i p) = p := by
    intro i p
    have hget : (activeBarIndices B₁ i).get (invIdx i (mapIdx i p)) =
        (activeBarIndices B₁ i).get p := by
      rw [hinv_get, hmap_get, hli]
    have h1 := findPosFin_get (activeBarIndices B₁ i) (activeBarIndices_nodup B₁ i) (invIdx i (mapIdx i p))
    have h2 := findPosFin_get (activeBarIndices B₁ i) (activeBarIndices_nodup B₁ i) p
    rw [hget] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hri_idx : ∀ i q, mapIdx i (invIdx i q) = q := by
    intro i q
    have hget : (activeBarIndices B₂ i).get (mapIdx i (invIdx i q)) =
        (activeBarIndices B₂ i).get q := by
      rw [hmap_get, hinv_get, hri]
    have h1 := findPosFin_get (activeBarIndices B₂ i) (activeBarIndices_nodup B₂ i) (mapIdx i (invIdx i q))
    have h2 := findPosFin_get (activeBarIndices B₂ i) (activeBarIndices_nodup B₂ i) q
    rw [hget] at h1
    exact Option.some.inj (h1.symm.trans h2)
  exact
    { iso := fun i => reindexIso F (mapIdx i) (invIdx i) (hli_idx i) (hri_idx i)
      comm := fun i hi u => funext fun q => by
        dsimp only [reindexIso, barcodePers] at u q ⊢
        rw [hinv_get]
        cases h1 : findPosFin (activeBarIndices B₁ ⟨i, Nat.lt_of_succ_lt hi⟩)
            (invF ((activeBarIndices B₂ ⟨i + 1, hi⟩).get q)) with
        | some p₁ =>
          have hget1 := findPosFin_some_eq _ _ p₁ h1
          have h2 : findPosFin (activeBarIndices B₂ ⟨i, Nat.lt_of_succ_lt hi⟩)
              ((activeBarIndices B₂ ⟨i + 1, hi⟩).get q) = some (mapIdx ⟨i, Nat.lt_of_succ_lt hi⟩ p₁) := by
            have h3 := findPosFin_get (activeBarIndices B₂ ⟨i, Nat.lt_of_succ_lt hi⟩)
              (activeBarIndices_nodup B₂ _) (mapIdx ⟨i, Nat.lt_of_succ_lt hi⟩ p₁)
            rw [hmap_get, hget1, hri] at h3
            exact h3
          rw [h2]; dsimp only; rw [hli_idx]
        | none =>
          have hnot1 := (findPosFin_none_iff _ _).mp h1
          have hnot2 : (activeBarIndices B₂ ⟨i + 1, hi⟩).get q ∉
              activeBarIndices B₂ ⟨i, Nat.lt_of_succ_lt hi⟩ := by
            intro hmem2
            apply hnot1
            rw [mem_activeBarIndices, heq_inv]
            exact (mem_activeBarIndices B₂ _ _).mp hmem2
          rw [(findPosFin_none_iff _ _).mpr hnot2] }

/-! ### Section 3: Elder-Rule Matrix Reduction & Gabriel's Barcode Decomposition Theorem -/

private inductive ElderRowOp {K : Type} (F : SimpleField K) (r : Nat) : Type where
  | scale (i : Fin r) (c : K) (hc : c ≠ F.zero)
  | addBelow (i j : Fin r) (hji : j.val < i.val) (c : K)

private def elderRowOpIso {K : Type} (F : SimpleField K) {r : Nat} :
    ElderRowOp F r → LinIso F r r
  | .scale i c hc => scaleIso F i c hc
  | .addBelow i j hji c => addCoordIso F i j (fun h => Nat.ne_of_gt hji (congrArg Fin.val h)) c

private def elderRowOpsIso {K : Type} (F : SimpleField K) {r : Nat} :
    List (ElderRowOp F r) → LinIso F r r
  | [] => linIso_refl F r
  | op :: ops => linIso_trans (elderRowOpIso F op) (elderRowOpsIso F ops)

/-- Apply a list of `ElderRowOp`s to the first `r` bars (those starting at `0` with non-increasing
death times `d_0 ≥ d_1 ≥ ... ≥ d_{r-1}`) of `barcodePers F m B`, extending to an automorphism of
the entire persistence module `barcodePers F m B`. -/
private def addBelowAt {K : Type} (F : SimpleField K) {m : Nat} (B : List (Interval m))
    (idxI idxJ : Fin B.length) (hne : idxI ≠ idxJ) (c : K) (t : Fin m) :
    LinIso F (activeBarIndices B t).length (activeBarIndices B t).length :=
  match hI : findPosFin (activeBarIndices B t) idxI,
        hJ : findPosFin (activeBarIndices B t) idxJ with
  | some pI, some pJ =>
    addCoordIso F pI pJ (fun heq => by
      subst heq
      exact hne ((findPosFin_some_eq _ _ pI hI).symm.trans (findPosFin_some_eq _ _ pI hJ))) c
  | _, _ => linIso_refl F _

private lemma addBelowAt_some {K : Type} (F : SimpleField K) {m : Nat} (B : List (Interval m))
    (idxI idxJ : Fin B.length) (hne : idxI ≠ idxJ) (c : K) (t : Fin m)
    {pI pJ : Fin (activeBarIndices B t).length}
    (hI : findPosFin (activeBarIndices B t) idxI = some pI)
    (hJ : findPosFin (activeBarIndices B t) idxJ = some pJ)
    (u : Fin (activeBarIndices B t).length → K) (q : Fin (activeBarIndices B t).length) :
    (addBelowAt F B idxI idxJ hne c t).toMap.toFun u q =
      if q = pI then F.add (u pI) (F.mul c (u pJ)) else u q := by
  unfold addBelowAt
  split
  · rename_i pI' pJ' hI' hJ'
    have h1 : pI' = pI := Option.some.inj (hI'.symm.trans hI)
    have h2 : pJ' = pJ := Option.some.inj (hJ'.symm.trans hJ)
    subst h1; subst h2; rfl
  · rename_i hfail
    exact absurd hJ (hfail pI pJ hI)

private lemma addBelowAt_none {K : Type} (F : SimpleField K) {m : Nat} (B : List (Interval m))
    (idxI idxJ : Fin B.length) (hne : idxI ≠ idxJ) (c : K) (t : Fin m)
    (hI : findPosFin (activeBarIndices B t) idxI = none)
    (u : Fin (activeBarIndices B t).length → K) (q : Fin (activeBarIndices B t).length) :
    (addBelowAt F B idxI idxJ hne c t).toMap.toFun u q = u q := by
  unfold addBelowAt
  split
  · rename_i pI' _ hI' _
    rw [hI] at hI'; cases hI'
  · rfl

private def elderRowOp_barcodeAuto {K : Type} (F : SimpleField K) {m : Nat}
    (B : List (Interval m)) (hm : 0 < m)
    (hsorted : ∀ (p q : Fin (activeBarIndices B ⟨0, hm⟩).length),
      p.val < q.val →
      (B.get ((activeBarIndices B ⟨0, hm⟩).get q)).death ≤
        (B.get ((activeBarIndices B ⟨0, hm⟩).get p)).death)
    (op : ElderRowOp F (activeBarIndices B ⟨0, hm⟩).length) :
    VecPersIso (barcodePers F m B) (barcodePers F m B) := by
  let l0 := activeBarIndices B ⟨0, hm⟩
  cases op with
  | scale i c hc =>
    let idxI := l0.get i
    exact
      { iso := fun t =>
          match findPosFin (activeBarIndices B t) idxI with
          | some p => scaleIso F p c hc
          | none => linIso_refl F _
        comm := fun t ht u => funext fun q => by
          dsimp only [barcodePers] at u q ⊢
          cases h1 : findPosFin (activeBarIndices B ⟨t, Nat.lt_of_succ_lt ht⟩) idxI with
          | some p1 =>
            cases h2 : findPosFin (activeBarIndices B ⟨t + 1, ht⟩) idxI with
            | some p2 =>
              have hget1 := findPosFin_some_eq _ _ p1 h1
              have hget2 := findPosFin_some_eq _ _ p2 h2
              dsimp only [scaleIso]
              by_cases hqp : q = p2
              · subst hqp
                have hfind : findPosFin (activeBarIndices B ⟨t, Nat.lt_of_succ_lt ht⟩)
                    ((activeBarIndices B ⟨t + 1, ht⟩).get q) = some p1 := by
                  rw [hget2]; exact h1
                rw [hfind]
                dsimp only
                simp only [ite_true]
              · simp only [hqp, ite_false]
                cases hf : findPosFin (activeBarIndices B ⟨t, Nat.lt_of_succ_lt ht⟩)
                    ((activeBarIndices B ⟨t + 1, ht⟩).get q) with
                | none => rfl
                | some p =>
                  have hne : p ≠ p1 := by
                    intro heq; subst heq
                    have hg := findPosFin_some_eq _ _ p hf
                    rw [hget1] at hg
                    have h3 := findPosFin_get (activeBarIndices B ⟨t + 1, ht⟩)
                      (activeBarIndices_nodup B _) q
                    rw [← hg] at h3
                    exact hqp (Option.some.inj (h3.symm.trans h2))
                  simp only [hne, ite_false]
            | none =>
              have hnot2 := (findPosFin_none_iff _ _).mp h2
              dsimp only [linIso_refl, linMap_id, scaleIso]
              cases hf : findPosFin (activeBarIndices B ⟨t, Nat.lt_of_succ_lt ht⟩)
                  ((activeBarIndices B ⟨t + 1, ht⟩).get q) with
              | none => rfl
              | some p =>
                have hne : p ≠ p1 := by
                  intro heq; subst heq
                  have hg := findPosFin_some_eq _ _ p hf
                  rw [findPosFin_some_eq _ _ p h1] at hg
                  exact hnot2 (hg ▸ List.get_mem _ q)
                simp only [hne, ite_false]
          | none =>
            have hnot1 := (findPosFin_none_iff _ _).mp h1
            have hnot2 : idxI ∉ activeBarIndices B ⟨t + 1, ht⟩ := by
              intro hmem2
              apply hnot1
              have hcon2 := (mem_activeBarIndices B ⟨t + 1, ht⟩ idxI).mp hmem2
              have hcon0 := (mem_activeBarIndices B ⟨0, hm⟩ idxI).mp (List.get_mem l0 i)
              rw [mem_activeBarIndices]
              unfold Interval.contains at hcon2 hcon0 ⊢
              simp only [decide_eq_true_eq] at hcon2 hcon0 ⊢
              exact ⟨Nat.le_trans hcon0.1 (Nat.zero_le t), Nat.le_trans (Nat.le_succ t) hcon2.2⟩
            rw [(findPosFin_none_iff _ _).mpr hnot2]; rfl }
  | addBelow i j hji c =>
    let idxI := l0.get i
    let idxJ := l0.get j
    have hdeath : (B.get idxI).death ≤ (B.get idxJ).death := hsorted j i hji
    have hne_idx : idxI ≠ idxJ := by
      intro heq
      have h1 := findPosFin_get l0 (activeBarIndices_nodup B ⟨0, hm⟩) i
      have h2 := findPosFin_get l0 (activeBarIndices_nodup B ⟨0, hm⟩) j
      have heq' : l0.get i = l0.get j := heq
      rw [heq'] at h1
      exact Nat.ne_of_gt hji (congrArg Fin.val (Option.some.inj (h1.symm.trans h2)))
    have hmemJ_of_I : ∀ t : Fin m, idxI ∈ activeBarIndices B t → idxJ ∈ activeBarIndices B t := by
      intro t hI
      have hconI := (mem_activeBarIndices B t idxI).mp hI
      have hconJ0 := (mem_activeBarIndices B ⟨0, hm⟩ idxJ).mp (List.get_mem l0 j)
      rw [mem_activeBarIndices]
      unfold Interval.contains at hconI hconJ0 ⊢
      simp only [decide_eq_true_eq] at hconI hconJ0 ⊢
      exact ⟨Nat.le_trans hconJ0.1 (Nat.zero_le t.val), Nat.le_trans hconI.2 hdeath⟩
    exact
      { iso := fun t => addBelowAt F B idxI idxJ hne_idx c t
        comm := fun t ht u => funext fun q => by
          dsimp only [barcodePers] at u q ⊢
          cases hI1 : findPosFin (activeBarIndices B ⟨t, Nat.lt_of_succ_lt ht⟩) idxI with
          | none =>
            have hnotI1 := (findPosFin_none_iff _ _).mp hI1
            have hnotI2 : idxI ∉ activeBarIndices B ⟨t + 1, ht⟩ := by
              intro hmem2
              apply hnotI1
              have hcon2 := (mem_activeBarIndices B ⟨t + 1, ht⟩ idxI).mp hmem2
              have hcon0 := (mem_activeBarIndices B ⟨0, hm⟩ idxI).mp (List.get_mem l0 i)
              rw [mem_activeBarIndices]
              unfold Interval.contains at hcon2 hcon0 ⊢
              simp only [decide_eq_true_eq] at hcon2 hcon0 ⊢
              exact ⟨Nat.le_trans hcon0.1 (Nat.zero_le t), Nat.le_trans (Nat.le_succ t) hcon2.2⟩
            have hI2 := (findPosFin_none_iff _ _).mpr hnotI2
            rw [addBelowAt_none F B idxI idxJ hne_idx c ⟨t + 1, ht⟩ hI2]
            cases findPosFin (activeBarIndices B ⟨t, Nat.lt_of_succ_lt ht⟩)
                ((activeBarIndices B ⟨t + 1, ht⟩).get q) with
            | none => rfl
            | some p => dsimp only; rw [addBelowAt_none F B idxI idxJ hne_idx c ⟨t, Nat.lt_of_succ_lt ht⟩ hI1]
          | some pI1 =>
            have hmemJ1 : idxJ ∈ activeBarIndices B ⟨t, Nat.lt_of_succ_lt ht⟩ :=
              hmemJ_of_I _ ((findPosFin_some_eq _ _ pI1 hI1) ▸ List.get_mem _ pI1)
            cases hJ1 : findPosFin (activeBarIndices B ⟨t, Nat.lt_of_succ_lt ht⟩) idxJ with
            | none => exact absurd hmemJ1 ((findPosFin_none_iff _ _).mp hJ1)
            | some pJ1 =>
              cases hI2 : findPosFin (activeBarIndices B ⟨t + 1, ht⟩) idxI with
              | none =>
                have hnotI2 := (findPosFin_none_iff _ _).mp hI2
                rw [addBelowAt_none F B idxI idxJ hne_idx c ⟨t + 1, ht⟩ hI2]
                cases hf : findPosFin (activeBarIndices B ⟨t, Nat.lt_of_succ_lt ht⟩)
                    ((activeBarIndices B ⟨t + 1, ht⟩).get q) with
                | none => rfl
                | some p =>
                  dsimp only
                  rw [addBelowAt_some F B idxI idxJ hne_idx c ⟨t, Nat.lt_of_succ_lt ht⟩ hI1 hJ1]
                  have hne : p ≠ pI1 := by
                    intro heq; subst heq
                    have hg := findPosFin_some_eq _ _ p hf
                    rw [findPosFin_some_eq _ _ p hI1] at hg
                    exact hnotI2 (hg ▸ List.get_mem _ q)
                  simp only [hne, ite_false]
              | some pI2 =>
                have hmemJ2 : idxJ ∈ activeBarIndices B ⟨t + 1, ht⟩ :=
                  hmemJ_of_I _ ((findPosFin_some_eq _ _ pI2 hI2) ▸ List.get_mem _ pI2)
                cases hJ2 : findPosFin (activeBarIndices B ⟨t + 1, ht⟩) idxJ with
                | none => exact absurd hmemJ2 ((findPosFin_none_iff _ _).mp hJ2)
                | some pJ2 =>
                  have hgetI1 := findPosFin_some_eq _ _ pI1 hI1
                  have hgetJ1 := findPosFin_some_eq _ _ pJ1 hJ1
                  have hgetI2 := findPosFin_some_eq _ _ pI2 hI2
                  have hgetJ2 := findPosFin_some_eq _ _ pJ2 hJ2
                  rw [addBelowAt_some F B idxI idxJ hne_idx c ⟨t + 1, ht⟩ hI2 hJ2]
                  by_cases hqp : q = pI2
                  · subst hqp
                    have hfI : findPosFin (activeBarIndices B ⟨t, Nat.lt_of_succ_lt ht⟩)
                        ((activeBarIndices B ⟨t + 1, ht⟩).get q) = some pI1 := by
                      rw [hgetI2]; exact hI1
                    have hfJ : findPosFin (activeBarIndices B ⟨t, Nat.lt_of_succ_lt ht⟩)
                        ((activeBarIndices B ⟨t + 1, ht⟩).get pJ2) = some pJ1 := by
                      rw [hgetJ2]; exact hJ1
                    rw [hfI, hfJ]
                    simp only [ite_true]
                    rw [addBelowAt_some F B idxI idxJ hne_idx c ⟨t, Nat.lt_of_succ_lt ht⟩ hI1 hJ1]
                    simp only [ite_true]
                  · simp only [hqp, ite_false]
                    cases hf : findPosFin (activeBarIndices B ⟨t, Nat.lt_of_succ_lt ht⟩)
                        ((activeBarIndices B ⟨t + 1, ht⟩).get q) with
                    | none => rfl
                    | some p =>
                      dsimp only
                      rw [addBelowAt_some F B idxI idxJ hne_idx c ⟨t, Nat.lt_of_succ_lt ht⟩ hI1 hJ1]
                      have hne : p ≠ pI1 := by
                        intro heq; subst heq
                        have hg := findPosFin_some_eq _ _ p hf
                        rw [hgetI1] at hg
                        have h3 := findPosFin_get (activeBarIndices B ⟨t + 1, ht⟩)
                          (activeBarIndices_nodup B _) q
                        rw [← hg] at h3
                        exact hqp (Option.some.inj (h3.symm.trans hI2))
                      simp only [hne, ite_false] }

private lemma elderRowOp_barcodeAuto_zero {K : Type} (F : SimpleField K) {m : Nat}
    (B : List (Interval m)) (hm : 0 < m)
    (hsorted : ∀ (p q : Fin (activeBarIndices B ⟨0, hm⟩).length),
      p.val < q.val →
      (B.get ((activeBarIndices B ⟨0, hm⟩).get q)).death ≤
        (B.get ((activeBarIndices B ⟨0, hm⟩).get p)).death)
    (op : ElderRowOp F (activeBarIndices B ⟨0, hm⟩).length) :
    (elderRowOp_barcodeAuto F B hm hsorted op).iso ⟨0, hm⟩ = elderRowOpIso F op := by
  cases op with
  | scale i c hc =>
    dsimp only [elderRowOp_barcodeAuto, elderRowOpIso]
    rw [findPosFin_get (activeBarIndices B ⟨0, hm⟩) (activeBarIndices_nodup B _) i]; rfl
  | addBelow i j hji c =>
    dsimp only [elderRowOp_barcodeAuto, elderRowOpIso, addBelowAt]
    split
    · rename_i pI pJ hI hJ
      have hi := findPosFin_get (activeBarIndices B ⟨0, hm⟩) (activeBarIndices_nodup B _) i
      have hj := findPosFin_get (activeBarIndices B ⟨0, hm⟩) (activeBarIndices_nodup B _) j
      have h1 : pI = i := Option.some.inj (hI.symm.trans hi)
      have h2 : pJ = j := Option.some.inj (hJ.symm.trans hj)
      subst h1; subst h2; rfl
    · rename_i hfail
      exact absurd (findPosFin_get (activeBarIndices B ⟨0, hm⟩) (activeBarIndices_nodup B _) j)
        (hfail i j (findPosFin_get (activeBarIndices B ⟨0, hm⟩) (activeBarIndices_nodup B _) i))

private def elderRowOps_barcodeAuto {K : Type} (F : SimpleField K) {m : Nat}
    (B : List (Interval m)) (hm : 0 < m)
    (hsorted : ∀ (p q : Fin (activeBarIndices B ⟨0, hm⟩).length),
      p.val < q.val →
      (B.get ((activeBarIndices B ⟨0, hm⟩).get q)).death ≤
        (B.get ((activeBarIndices B ⟨0, hm⟩).get p)).death) :
    List (ElderRowOp F (activeBarIndices B ⟨0, hm⟩).length) →
      VecPersIso (barcodePers F m B) (barcodePers F m B)
  | [] => vecPersIso_refl _
  | op :: ops =>
    vecPersIso_trans (elderRowOp_barcodeAuto F B hm hsorted op)
      (elderRowOps_barcodeAuto F B hm hsorted ops)

private lemma elderRowOps_barcodeAuto_zero {K : Type} (F : SimpleField K) {m : Nat}
    (B : List (Interval m)) (hm : 0 < m)
    (hsorted : ∀ (p q : Fin (activeBarIndices B ⟨0, hm⟩).length),
      p.val < q.val →
      (B.get ((activeBarIndices B ⟨0, hm⟩).get q)).death ≤
        (B.get ((activeBarIndices B ⟨0, hm⟩).get p)).death)
    (ops : List (ElderRowOp F (activeBarIndices B ⟨0, hm⟩).length)) :
    (elderRowOps_barcodeAuto F B hm hsorted ops).iso ⟨0, hm⟩ = elderRowOpsIso F ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    show linIso_trans ((elderRowOp_barcodeAuto F B hm hsorted op).iso ⟨0, hm⟩)
        ((elderRowOps_barcodeAuto F B hm hsorted ops).iso ⟨0, hm⟩) =
      linIso_trans (elderRowOpIso F op) (elderRowOpsIso F ops)
    rw [elderRowOp_barcodeAuto_zero, ih]; rfl

/-- Column-right composition with `addCoordIso` adds `c` times column `i` to column `j`?
Wait: `(T ∘ addCoordIso i j c) (vbasis k)`:
- if `k = j`: `addCoordIso i j c (vbasis j) = vbasis j + c • vbasis i`, so column `j` gets `c * col i`!
- if `k ≠ j`: `addCoordIso i j c (vbasis k) = vbasis k`, unchanged! -/
private lemma addCoordIso_basis {K : Type} (F : SimpleField K) {d : Nat}
    (i j : Fin d) (hij : i ≠ j) (c : K) (k : Fin d) :
    (addCoordIso F i j hij c).toMap.toFun (vbasis F k) =
      if k = j then fun x => F.add (vbasis F j x) (F.mul c (vbasis F i x)) else vbasis F k := by
  funext x
  dsimp only [addCoordIso, vbasis]
  by_cases hkj : k = j
  · subst hkj
    simp only [ite_true]
    by_cases hxi : x = i
    · subst hxi; simp [hij, F.zero_add, sf_mul_one]
    · simp [hxi, sf_mul_zero, sf_add_zero]
  · simp only [hkj, ite_false]
    by_cases hxi : x = i
    · subst hxi
      have hjk : j ≠ k := fun h => hkj h.symm
      simp [vbasis, hjk, sf_mul_zero, sf_add_zero]
    · simp [vbasis, hxi]

private lemma scaleIso_basis {K : Type} (F : SimpleField K) {d : Nat}
    (i : Fin d) (c : K) (hc : c ≠ F.zero) (k : Fin d) :
    (scaleIso F i c hc).toMap.toFun (vbasis F k) =
      if k = i then fun x => F.mul c (vbasis F i x) else vbasis F k := by
  funext x
  dsimp only [scaleIso, vbasis]
  by_cases hki : k = i
  · subst hki; simp only [ite_true]
    by_cases hxk : x = k
    · subst hxk; simp
    · simp [hxk, sf_mul_zero]
  · simp only [hki, ite_false]
    by_cases hxi : x = i
    · subst hxi
      have hix : x ≠ k := fun h => hki h.symm
      simp [vbasis, hix, sf_mul_zero]
    · simp [vbasis, hxi]

/-- Zero out all entries in row `k` of `T` except column `piv` (assuming `T e_piv k = 1`),
preserving all rows `< k` that already have `0` in column `piv`. -/
private lemma zeroRowExcept {K : Type} (F : SimpleField K) {d r : Nat}
    (T : LinMap F d r) (k : Fin r) (piv : Fin d)
    (hpiv : T.toFun (vbasis F piv) k = F.one)
    (hprev : ∀ i : Fin r, i.val < k.val → T.toFun (vbasis F piv) i = F.zero) :
    ∀ cols : List (Fin d),
      ∃ C : LinIso F d d,
        let T' := linMap_comp T C.toMap
        T'.toFun (vbasis F piv) = T.toFun (vbasis F piv) ∧
        (∀ i : Fin r, i.val < k.val → ∀ c : Fin d, T'.toFun (vbasis F c) i = T.toFun (vbasis F c) i) ∧
        (∀ c : Fin d, T.toFun (vbasis F c) k = F.zero → T'.toFun (vbasis F c) = T.toFun (vbasis F c)) ∧
        (∀ c ∈ cols, c ≠ piv → T'.toFun (vbasis F c) k = F.zero) := by
  let _ := F.decEq
  intro cols
  induction cols with
  | nil =>
    exact ⟨linIso_refl F d, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ h => by cases h⟩
  | cons col rest ih =>
    rcases ih with ⟨C1, h1piv, h1prev, h1zero, h1in⟩
    let T1 := linMap_comp T C1.toMap
    by_cases hcp : col = piv
    · refine ⟨C1, h1piv, h1prev, h1zero, ?_⟩
      intro c hc hne
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact absurd hcp hne
      · exact h1in c hrest hne
    · by_cases hval0 : T1.toFun (vbasis F col) k = F.zero
      · refine ⟨C1, h1piv, h1prev, h1zero, ?_⟩
        intro c hc hne
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact hval0
        · exact h1in c hrest hne
      · let val := T1.toFun (vbasis F col) k
        have hne_pc : piv ≠ col := fun h => hcp h.symm
        let E := addCoordIso F piv col hne_pc (F.neg val)
        let C2 := linIso_trans E C1
        refine ⟨C2, ?_, ?_, ?_, ?_⟩
        · show T1.toFun (E.toMap.toFun (vbasis F piv)) = T.toFun (vbasis F piv)
          rw [addCoordIso_basis, if_neg hne_pc, h1piv]
        · intro i hi c
          show T1.toFun (E.toMap.toFun (vbasis F c)) i = T.toFun (vbasis F c) i
          rw [addCoordIso_basis]
          by_cases hcc : c = col
          · subst hcc
            rw [if_pos rfl, T1.map_add, T1.map_smul, h1piv, hprev i hi, sf_mul_zero, sf_add_zero]
            exact h1prev i hi c
          · rw [if_neg hcc]; exact h1prev i hi c
        · intro c hc0
          have hnc : c ≠ col := fun heq => by
            subst heq
            have h1 := h1zero c hc0
            exact hval0 (by rw [h1, hc0])
          show T1.toFun (E.toMap.toFun (vbasis F c)) = T.toFun (vbasis F c)
          rw [addCoordIso_basis, if_neg hnc]
          exact h1zero c hc0
        · intro c hc hne
          show T1.toFun (E.toMap.toFun (vbasis F c)) k = F.zero
          rw [addCoordIso_basis]
          by_cases hcc : c = col
          · subst hcc
            rw [if_pos rfl, T1.map_add, T1.map_smul, h1piv, hpiv, sf_mul_one, sf_add_neg_cancel]
          · rw [if_neg hcc]
            rcases List.mem_cons.mp hc with rfl | hrest
            · exact absurd rfl hcc
            · exact h1in c hrest hne

/-- Zero out all entries in column `piv` strictly BELOW row `k` using legal `ElderRowOp.addBelow`
operations (assuming `T e_piv k = 1` and `T e_c k = 0` for all `c ≠ piv`). -/
private lemma zeroColBelow {K : Type} (F : SimpleField K) {d r : Nat}
    (T : LinMap F d r) (k : Fin r) (piv : Fin d)
    (hpiv : T.toFun (vbasis F piv) k = F.one)
    (hrow : ∀ c : Fin d, c ≠ piv → T.toFun (vbasis F c) k = F.zero) :
    ∀ rows : List (Fin r),
      ∃ ops : List (ElderRowOp F r),
        let T' := linMap_comp (elderRowOpsIso F ops).toMap T
        (∀ i : Fin r, i.val ≤ k.val → ∀ c : Fin d, T'.toFun (vbasis F c) i = T.toFun (vbasis F c) i) ∧
        (∀ i : Fin r, ∀ c : Fin d, c ≠ piv → T'.toFun (vbasis F c) i = T.toFun (vbasis F c) i) ∧
        (∀ i ∈ rows, k.val < i.val → T'.toFun (vbasis F piv) i = F.zero) := by
  intro rows
  induction rows with
  | nil => exact ⟨[], fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ h => by cases h⟩
  | cons row rest ih =>
    rcases ih with ⟨ops1, h1le, h1other, h1in⟩
    let T1 := linMap_comp (elderRowOpsIso F ops1).toMap T
    by_cases hkr : k.val < row.val
    · let val := T1.toFun (vbasis F piv) row
      let op : ElderRowOp F r := ElderRowOp.addBelow row k hkr (F.neg val)
      refine ⟨ops1 ++ [op], ?_, ?_, ?_⟩
      · have hcomp : ∀ u i, (linMap_comp (elderRowOpsIso F (ops1 ++ [op])).toMap T).toFun u i =
            (elderRowOpIso F op).toMap.toFun (T1.toFun u) i := by
          intro u i
          have hcat : ∀ (l : List (ElderRowOp F r)) (w : Fin r → K),
              (elderRowOpsIso F (l ++ [op])).toMap.toFun w =
                (elderRowOpIso F op).toMap.toFun ((elderRowOpsIso F l).toMap.toFun w) := by
            intro l
            induction l with
            | nil => intro w; rfl
            | cons a as ihl => intro w; exact ihl ((elderRowOpIso F a).toMap.toFun w)
          exact congrFun (hcat ops1 (T.toFun u)) i
        intro i hi c
        rw [hcomp]
        dsimp only [op, elderRowOpIso, addCoordIso]
        have hne : i ≠ row := fun h => Nat.not_lt_of_ge hi (h ▸ hkr)
        simp only [hne, ite_false]
        exact h1le i hi c
      · have hcomp : ∀ u i, (linMap_comp (elderRowOpsIso F (ops1 ++ [op])).toMap T).toFun u i =
            (elderRowOpIso F op).toMap.toFun (T1.toFun u) i := by
          intro u i
          have hcat : ∀ (l : List (ElderRowOp F r)) (w : Fin r → K),
              (elderRowOpsIso F (l ++ [op])).toMap.toFun w =
                (elderRowOpIso F op).toMap.toFun ((elderRowOpsIso F l).toMap.toFun w) := by
            intro l
            induction l with
            | nil => intro w; rfl
            | cons a as ihl => intro w; exact ihl ((elderRowOpIso F a).toMap.toFun w)
          exact congrFun (hcat ops1 (T.toFun u)) i
        intro i c hnc
        rw [hcomp]
        dsimp only [op, elderRowOpIso, addCoordIso]
        by_cases hir : i = row
        · subst hir
          simp only [ite_true]
          rw [h1other k c hnc, hrow c hnc, sf_mul_zero, sf_add_zero]
          exact h1other i c hnc
        · simp only [hir, ite_false]; exact h1other i c hnc
      · have hcomp : ∀ u i, (linMap_comp (elderRowOpsIso F (ops1 ++ [op])).toMap T).toFun u i =
            (elderRowOpIso F op).toMap.toFun (T1.toFun u) i := by
          intro u i
          have hcat : ∀ (l : List (ElderRowOp F r)) (w : Fin r → K),
              (elderRowOpsIso F (l ++ [op])).toMap.toFun w =
                (elderRowOpIso F op).toMap.toFun ((elderRowOpsIso F l).toMap.toFun w) := by
            intro l
            induction l with
            | nil => intro w; rfl
            | cons a as ihl => intro w; exact ihl ((elderRowOpIso F a).toMap.toFun w)
          exact congrFun (hcat ops1 (T.toFun u)) i
        intro i hi hki
        rw [hcomp]
        dsimp only [op, elderRowOpIso, addCoordIso]
        by_cases hir : i = row
        · subst hir
          simp only [ite_true]
          rw [h1le k (Nat.le_refl _) piv, hpiv, sf_mul_one, sf_add_neg_cancel]
        · simp only [hir, ite_false]
          rcases List.mem_cons.mp hi with rfl | hrest
          · exact absurd rfl hir
          · exact h1in i hrest hki
    · refine ⟨ops1, h1le, h1other, ?_⟩
      intro i hi hki
      rcases List.mem_cons.mp hi with rfl | hrest
      · exact absurd hki hkr
      · exact h1in i hrest hki

/-- Full elder-rule reduction: for any linear map `T : K^d → K^r`, there exist an elder row
automorphism `ops` (using only `scale` and `addBelow`), a column isomorphism `C`, and a partial
matching `matchCol : Fin r → Option (Fin d)` (injective on `some`) such that the reduced map
sends `vbasis c` to `vbasis i` if `matchCol i = some c` and to `0` otherwise. -/
private theorem elder_matrix_reduction {K : Type} (F : SimpleField K) {d r : Nat}
    (T : LinMap F d r) :
    ∃ (ops : List (ElderRowOp F r)) (C : LinIso F d d) (matchCol : Fin r → Option (Fin d)),
      (∀ i₁ i₂ : Fin r, ∀ c : Fin d, matchCol i₁ = some c → matchCol i₂ = some c → i₁ = i₂) ∧
      ∀ (c : Fin d) (i : Fin r),
        (linMap_comp (elderRowOpsIso F ops).toMap (linMap_comp T C.toMap)).toFun (vbasis F c) i =
          if matchCol i = some c then F.one else F.zero := by
  -- Induction on prefix `k ≤ r` of rows already reduced
  suffices hstep : ∀ k : Nat, k ≤ r →
      ∃ (ops : List (ElderRowOp F r)) (C : LinIso F d d) (matchCol : Fin r → Option (Fin d)),
        (∀ i : Fin r, k ≤ i.val → matchCol i = none) ∧
        (∀ i₁ i₂ : Fin r, ∀ c : Fin d, matchCol i₁ = some c → matchCol i₂ = some c → i₁ = i₂) ∧
        (∀ i : Fin r, i.val < k → ∀ c : Fin d,
          (linMap_comp (elderRowOpsIso F ops).toMap (linMap_comp T C.toMap)).toFun (vbasis F c) i =
            if matchCol i = some c then F.one else F.zero) ∧
        (∀ i : Fin r, i.val < k → ∀ c : Fin d, matchCol i = some c →
          ∀ j : Fin r, j ≠ i →
            (linMap_comp (elderRowOpsIso F ops).toMap (linMap_comp T C.toMap)).toFun (vbasis F c) j = F.zero) by
    rcases hstep r (Nat.le_refl r) with ⟨ops, C, mCol, _, hinj, hrows, _⟩
    exact ⟨ops, C, mCol, hinj, fun c i => hrows i i.isLt c⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], linIso_refl F d, fun _ => none, fun _ _ => rfl,
      (fun _ _ _ h _ => by cases h), (fun _ h => absurd h (Nat.not_lt_zero _)),
      (fun _ h => absurd h (Nat.not_lt_zero _))⟩
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨ops0, C0, mCol0, hnone0, hinj0, hrows0, hcols0⟩
    let T0 := linMap_comp (elderRowOpsIso F ops0).toMap (linMap_comp T C0.toMap)
    let kFin : Fin r := ⟨k, hk⟩
    let rowVec : Fin d → K := fun c => T0.toFun (vbasis F c) kFin
    cases hfind : findNonzeroCoord F rowVec with
    | none =>
      have hrow0 : ∀ c : Fin d, T0.toFun (vbasis F c) kFin = F.zero :=
        fun c => congrFun (findNonzeroCoord_none F rowVec hfind) c
      refine ⟨ops0, C0, mCol0, fun i hi => hnone0 i (Nat.le_trans (Nat.le_succ k) hi), hinj0, ?_, ?_⟩
      · intro i hi c
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact hrows0 i hlt c
        · have hiFin : i = kFin := Fin.ext heq
          subst hiFin
          rw [hrow0 c, hnone0 kFin (Nat.le_refl k)]; rfl
      · intro i hi c hc j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact hcols0 i hlt c hc j hj
        · have hiFin : i = kFin := Fin.ext heq
          subst hiFin
          rw [hnone0 kFin (Nat.le_refl k)] at hc; cases hc
    | some piv =>
      have hpiv_ne : T0.toFun (vbasis F piv) kFin ≠ F.zero :=
        findNonzeroCoord_some F rowVec hfind
      -- piv cannot have been used in any earlier row i < k
      have hpiv_unused : ∀ i : Fin r, mCol0 i ≠ some piv := by
        intro i hi
        have hilt : i.val < k := by
          rcases Nat.lt_or_ge i.val k with hlt | hge
          · exact hlt
          · rw [hnone0 i hge] at hi; cases hi
        have hne : kFin ≠ i := fun h => Nat.ne_of_gt hilt (congrArg Fin.val h)
        exact hpiv_ne (hcols0 i hilt piv hi kFin hne)
      -- Step 1: scale column piv so (kFin, piv) = 1
      let S := scaleIso F piv (F.inv (T0.toFun (vbasis F piv) kFin)) (sf_inv_ne_zero F hpiv_ne)
      let T1 := linMap_comp T0 S.toMap
      have hT1_piv_k : T1.toFun (vbasis F piv) kFin = F.one := by
        show T0.toFun (S.toMap.toFun (vbasis F piv)) kFin = F.one
        rw [scaleIso_basis, if_pos rfl, T0.map_smul, F.inv_mul_cancel _ hpiv_ne]
      have hT1_prev : ∀ i : Fin r, i.val < k → ∀ c : Fin d,
          T1.toFun (vbasis F c) i = if mCol0 i = some c then F.one else F.zero := by
        intro i hi c
        show T0.toFun (S.toMap.toFun (vbasis F c)) i = _
        rw [scaleIso_basis]
        by_cases hcp : c = piv
        · subst hcp
          rw [if_pos rfl, T0.map_smul, hrows0 i hi c, if_neg (hpiv_unused i), sf_mul_zero]
        · rw [if_neg hcp]; exact hrows0 i hi c
      have hT1_piv_prev : ∀ i : Fin r, i.val < k → T1.toFun (vbasis F piv) i = F.zero := fun i hi => by
        rw [hT1_prev i hi piv, if_neg (hpiv_unused i)]
      -- Step 2: zero out all other entries in row kFin
      rcases zeroRowExcept F T1 kFin piv hT1_piv_k hT1_piv_prev (List.finRange d) with
        ⟨C2, hC2_piv, hC2_prev, hC2_zero, hC2_row⟩
      let T2 := linMap_comp T1 C2.toMap
      have hT2_piv_k : T2.toFun (vbasis F piv) kFin = F.one := by
        rw [hC2_piv]; exact hT1_piv_k
      have hT2_row : ∀ c : Fin d, c ≠ piv → T2.toFun (vbasis F c) kFin = F.zero :=
        fun c hne => hC2_row c (List.mem_finRange c) hne
      -- Step 3: zero out all entries strictly below kFin in column piv
      rcases zeroColBelow F T2 kFin piv hT2_piv_k hT2_row (List.finRange r) with
        ⟨ops2, hops2_le, hops2_other, hops2_below⟩
      -- Helper: ops0 ++ ops2 composes nicely
      have hcat_ops : ∀ (w : Fin r → K),
          (elderRowOpsIso F (ops0 ++ ops2)).toMap.toFun w =
            (elderRowOpsIso F ops2).toMap.toFun ((elderRowOpsIso F ops0).toMap.toFun w) := by
        have hcat_gen : ∀ (l : List (ElderRowOp F r)) (w : Fin r → K),
            (elderRowOpsIso F (l ++ ops2)).toMap.toFun w =
              (elderRowOpsIso F ops2).toMap.toFun ((elderRowOpsIso F l).toMap.toFun w) := by
          intro l
          induction l with
          | nil => intro w; rfl
          | cons a as iho => intro w; exact iho ((elderRowOpIso F a).toMap.toFun w)
        exact hcat_gen ops0
      let C_new := linIso_trans C2 (linIso_trans S C0)
      let mCol_new : Fin r → Option (Fin d) := fun i => if i = kFin then some piv else mCol0 i
      have hT_new_eq : ∀ u,
          (linMap_comp (elderRowOpsIso F (ops0 ++ ops2)).toMap (linMap_comp T C_new.toMap)).toFun u =
            (linMap_comp (elderRowOpsIso F ops2).toMap T2).toFun u := fun u =>
        hcat_ops (T.toFun (C_new.toMap.toFun u))
      refine ⟨ops0 ++ ops2, C_new, mCol_new, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hne : i ≠ kFin := fun h => Nat.not_lt_of_ge hi (h ▸ Nat.lt_succ_self k)
        dsimp only [mCol_new]; rw [if_neg hne]; exact hnone0 i (Nat.le_trans (Nat.le_succ k) hi)
      · intro i₁ i₂ c h1 h2
        dsimp only [mCol_new] at h1 h2
        by_cases hi1 : i₁ = kFin <;> by_cases hi2 : i₂ = kFin
        · exact hi1.trans hi2.symm
        · rw [if_pos hi1] at h1; rw [if_neg hi2] at h2
          cases h1; exact absurd h2 (hpiv_unused i₂)
        · rw [if_neg hi1] at h1; rw [if_pos hi2] at h2
          cases h2; exact absurd h1 (hpiv_unused i₁)
        · rw [if_neg hi1] at h1; rw [if_neg hi2] at h2
          exact hinj0 i₁ i₂ c h1 h2
      · intro i hi c
        rw [hT_new_eq]
        dsimp only [mCol_new]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hne : i ≠ kFin := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
          simp only [hne, ite_false]
          rw [hops2_le i (Nat.le_of_lt hlt) c, hC2_prev i hlt c, hT1_prev i hlt c]
        · have hiFin : i = kFin := Fin.ext heq
          subst hiFin
          simp only [ite_true]
          rw [hops2_le kFin (Nat.le_refl k) c]
          by_cases hcp : c = piv
          · subst hcp; simp [hT2_piv_k]
          · have hne_opt : (some piv : Option (Fin d)) ≠ some c := fun h => hcp (Option.some.inj h).symm
            rw [if_neg hne_opt, hT2_row c hcp]
      · intro i hi c hc j hj
        rw [hT_new_eq]
        dsimp only [mCol_new] at hc
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hne : i ≠ kFin := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
          rw [if_neg hne] at hc
          have hcp : c ≠ piv := fun h => hpiv_unused i (h ▸ hc)
          rw [hops2_other j c hcp]
          have hT1_c_eq : T1.toFun (vbasis F c) = T0.toFun (vbasis F c) := by
            show T0.toFun (S.toMap.toFun (vbasis F c)) = T0.toFun (vbasis F c)
            rw [scaleIso_basis, if_neg hcp]
          have hT1_ck : T1.toFun (vbasis F c) kFin = F.zero := by
            rw [hT1_c_eq]
            exact hcols0 i hlt c hc kFin (fun h => hne h.symm)
          have hT2_c_eq : T2.toFun (vbasis F c) = T1.toFun (vbasis F c) := hC2_zero c hT1_ck
          rw [hT2_c_eq, hT1_c_eq]
          exact hcols0 i hlt c hc j hj
        · have hiFin : i = kFin := Fin.ext heq
          subst hiFin
          rw [if_pos rfl] at hc
          cases hc
          by_cases hjk : j.val < k
          · rw [hops2_le j (Nat.le_of_lt hjk) piv, hC2_prev j hjk piv, hT1_piv_prev j hjk]
          · have hkj : k < j.val := by
              have hne : j.val ≠ k := fun h => hj (Fin.ext h)
              omega
            exact hops2_below j (List.mem_finRange j) hkj

/-- Insertion sort of a list of intervals by decreasing death time, returning a permutation witness
on `Fin` indices. -/
private def insertDesc {m : Nat} (I : Interval m) : List (Interval m) → List (Interval m)
  | [] => [I]
  | J :: Js => if J.death ≤ I.death then I :: J :: Js else J :: insertDesc I Js

private lemma list_get_eq_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (i : Fin l₁.length) :
    l₁.get i = l₂.get ⟨i.val, by rw [← h]; exact i.isLt⟩ := by
  subst h; rfl

private def insertDesc_perm {m : Nat} (I : Interval m) :
    ∀ (L : List (Interval m)),
      { p : (Fin (L.length + 1) → Fin (insertDesc I L).length) ×
            (Fin (insertDesc I L).length → Fin (L.length + 1)) //
        (∀ x, p.2 (p.1 x) = x) ∧ (∀ y, p.1 (p.2 y) = y) ∧
        (∀ x, (insertDesc I L).get (p.1 x) = (I :: L).get x) }
  | [] => ⟨(fun x => x, fun y => y), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | J :: Js =>
    if hJI : J.death ≤ I.death then
      let hdef : insertDesc I (J :: Js) = I :: J :: Js := by dsimp only [insertDesc]; rw [if_pos hJI]
      ⟨(fun x => ⟨x.val, by rw [hdef]; exact x.isLt⟩,
        fun y => ⟨y.val, Nat.lt_of_lt_of_eq y.isLt (congrArg List.length hdef)⟩),
       fun _ => rfl, fun _ => rfl,
       fun x => by
         rw [list_get_eq_of_eq hdef]
         rfl⟩
    else
      let ih := insertDesc_perm I Js
      let toF := ih.val.1
      let invF := ih.val.2
      let hdef : insertDesc I (J :: Js) = J :: insertDesc I Js := by dsimp only [insertDesc]; rw [if_neg hJI]
      let toF' : Fin ((J :: Js).length + 1) → Fin (insertDesc I (J :: Js)).length := fun x =>
        match x with
        | ⟨0, _⟩ => ⟨(toF ⟨0, Nat.zero_lt_succ _⟩).val + 1, by rw [hdef]; exact Nat.succ_lt_succ (toF _).isLt⟩
        | ⟨1, _⟩ => ⟨0, by rw [hdef]; exact Nat.zero_lt_succ _⟩
        | ⟨k + 2, hk⟩ =>
          ⟨(toF ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩).val + 1, by rw [hdef]; exact Nat.succ_lt_succ (toF _).isLt⟩
      let invF' : Fin (insertDesc I (J :: Js)).length → Fin ((J :: Js).length + 1) := fun y =>
        match y with
        | ⟨0, _⟩ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
        | ⟨k + 1, hk⟩ =>
          match invF ⟨k, by rw [hdef] at hk; exact Nat.lt_of_succ_lt_succ hk⟩ with
          | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
          | ⟨r + 1, hr⟩ => ⟨r + 2, Nat.succ_lt_succ hr⟩
      ⟨(toF', invF'),
       by
         intro x
         rcases x with ⟨_ | _ | k, hk⟩
         · dsimp only [toF', invF', toF, invF]
           have h1 := ih.property.1 ⟨0, Nat.zero_lt_succ _⟩
           rw [h1]
         · rfl
         · dsimp only [toF', invF', toF, invF]
           have h1 := ih.property.1 ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩
           rw [h1],
       by
         intro y
         rcases y with ⟨_ | k, hk⟩
         · rfl
         · dsimp only [invF']
           cases hinv : invF ⟨k, by rw [hdef] at hk; exact Nat.lt_of_succ_lt_succ hk⟩ with
           | mk v hv =>
             cases v with
             | zero =>
               dsimp only [toF']
               have h1 : toF ⟨0, Nat.zero_lt_succ _⟩ = ⟨k, by rw [hdef] at hk; exact Nat.lt_of_succ_lt_succ hk⟩ := by
                 rw [← hinv]; exact ih.property.2.1 _
               exact Fin.ext (congrArg (· + 1) (congrArg Fin.val h1))
             | succ r =>
               dsimp only [toF']
               have h1 : toF ⟨r + 1, hv⟩ = ⟨k, by rw [hdef] at hk; exact Nat.lt_of_succ_lt_succ hk⟩ := by
                 rw [← hinv]; exact ih.property.2.1 _
               exact Fin.ext (congrArg (· + 1) (congrArg Fin.val h1)),
       by
         intro x
         rw [list_get_eq_of_eq hdef]
         rcases x with ⟨_ | _ | k, hk⟩
         · exact ih.property.2.2 ⟨0, Nat.zero_lt_succ _⟩
         · rfl
         · exact ih.property.2.2 ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩⟩

private def sortDesc {m : Nat} : List (Interval m) → List (Interval m)
  | [] => []
  | I :: Is => insertDesc I (sortDesc Is)

private lemma insertDesc_sorted {m : Nat} (I : Interval m) (L : List (Interval m))
    (hL : ∀ (p q : Fin L.length), p.val < q.val → (L.get q).death ≤ (L.get p).death) :
    ∀ (p q : Fin (insertDesc I L).length), p.val < q.val →
      ((insertDesc I L).get q).death ≤ ((insertDesc I L).get p).death := by
  induction L with
  | nil =>
    intro p q hpq
    have hp := p.isLt; have hq := q.isLt
    dsimp only [insertDesc, List.length] at hp hq
    omega
  | cons J Js ih =>
    by_cases hJI : J.death ≤ I.death
    · have hdef : insertDesc I (J :: Js) = I :: J :: Js := by dsimp only [insertDesc]; rw [if_pos hJI]
      intro p q hpq
      rw [list_get_eq_of_eq hdef p, list_get_eq_of_eq hdef q]
      rcases p with ⟨_ | p', hp⟩
      · rcases q with ⟨_ | q', hq⟩
        · exact absurd hpq (Nat.not_lt_zero _)
        · rcases q' with _ | q''
          · exact hJI
          · have hq' : q'' + 1 < (J :: Js).length := by rw [hdef] at hq; exact Nat.lt_of_succ_lt_succ hq
            exact Nat.le_trans (hL ⟨0, Nat.zero_lt_succ _⟩ ⟨q'' + 1, hq'⟩ (Nat.zero_lt_succ _)) hJI
      · rcases q with ⟨_ | q', hq⟩
        · exact absurd hpq (Nat.not_lt_zero _)
        · have hp' : p' < (J :: Js).length := by rw [hdef] at hp; exact Nat.lt_of_succ_lt_succ hp
          have hq' : q' < (J :: Js).length := by rw [hdef] at hq; exact Nat.lt_of_succ_lt_succ hq
          exact hL ⟨p', hp'⟩ ⟨q', hq'⟩ (Nat.lt_of_succ_lt_succ hpq)
    · have hdef : insertDesc I (J :: Js) = J :: insertDesc I Js := by dsimp only [insertDesc]; rw [if_neg hJI]
      have hJs : ∀ (p q : Fin Js.length), p.val < q.val → (Js.get q).death ≤ (Js.get p).death :=
        fun p q hpq => hL ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩
          (Nat.succ_lt_succ hpq)
      have hrec := ih hJs
      intro p q hpq
      rw [list_get_eq_of_eq hdef p, list_get_eq_of_eq hdef q]
      rcases p with ⟨_ | p', hp⟩
      · rcases q with ⟨_ | q', hq⟩
        · exact absurd hpq (Nat.not_lt_zero _)
        · have hq' : q' < (insertDesc I Js).length := by rw [hdef] at hq; exact Nat.lt_of_succ_lt_succ hq
          have hperm := insertDesc_perm I Js
          have hget' : (insertDesc I Js).get ⟨q', hq'⟩ =
              (I :: Js).get (hperm.val.2 ⟨q', hq'⟩) := by
            have h1 := hperm.property.2.2 (hperm.val.2 ⟨q', hq'⟩)
            rw [hperm.property.2.1] at h1
            exact h1
          change ((insertDesc I Js).get ⟨q', hq'⟩).death ≤ J.death
          rw [hget']
          rcases hperm.val.2 ⟨q', hq'⟩ with ⟨_ | r, hr⟩
          · exact Nat.le_of_lt (Nat.lt_of_not_ge hJI)
          · exact hL ⟨0, Nat.zero_lt_succ _⟩ ⟨r + 1, hr⟩ (Nat.zero_lt_succ r)
      · rcases q with ⟨_ | q', hq⟩
        · exact absurd hpq (Nat.not_lt_zero _)
        · have hp' : p' < (insertDesc I Js).length := by rw [hdef] at hp; exact Nat.lt_of_succ_lt_succ hp
          have hq' : q' < (insertDesc I Js).length := by rw [hdef] at hq; exact Nat.lt_of_succ_lt_succ hq
          exact hrec ⟨p', hp'⟩ ⟨q', hq'⟩ (Nat.lt_of_succ_lt_succ hpq)

private lemma sortDesc_sorted {m : Nat} (B : List (Interval m)) :
    ∀ (p q : Fin (sortDesc B).length), p.val < q.val →
      ((sortDesc B).get q).death ≤ ((sortDesc B).get p).death := by
  induction B with
  | nil => intro p; exact Fin.elim0 p
  | cons I Is ih => exact insertDesc_sorted I (sortDesc Is) ih

private def sortDesc_perm {m : Nat} :
    ∀ (B : List (Interval m)),
      { p : (Fin B.length → Fin (sortDesc B).length) ×
            (Fin (sortDesc B).length → Fin B.length) //
        (∀ x, p.2 (p.1 x) = x) ∧ (∀ y, p.1 (p.2 y) = y) ∧
        (∀ x, (sortDesc B).get (p.1 x) = B.get x) }
  | [] => ⟨(fun x => x, fun y => y), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | I :: Is =>
    let ih := sortDesc_perm Is
    let toF := ih.val.1
    let invF := ih.val.2
    let ins := insertDesc_perm I (sortDesc Is)
    let toI := ins.val.1
    let invI := ins.val.2
    let liftTo : Fin (Is.length + 1) → Fin ((sortDesc Is).length + 1) := fun x =>
      match x with
      | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
      | ⟨k + 1, hk⟩ => ⟨(toF ⟨k, Nat.lt_of_succ_lt_succ hk⟩).val + 1, Nat.succ_lt_succ (toF _).isLt⟩
    let liftInv : Fin ((sortDesc Is).length + 1) → Fin (Is.length + 1) := fun y =>
      match y with
      | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
      | ⟨k + 1, hk⟩ => ⟨(invF ⟨k, Nat.lt_of_succ_lt_succ hk⟩).val + 1, Nat.succ_lt_succ (invF _).isLt⟩
    ⟨(fun x => toI (liftTo x), fun y => liftInv (invI y)),
     by
       intro x
       dsimp only [toI, invI]
       rw [ins.property.1 (liftTo x)]
       rcases x with ⟨_ | k, hk⟩
       · rfl
       · dsimp only [liftTo, liftInv, toF, invF]; exact Fin.ext (congrArg (· + 1) (congrArg Fin.val (ih.property.1 _))),
     by
       intro y
       dsimp only [sortDesc] at y ⊢
       have hmid : liftTo (liftInv (invI y)) = invI y := by
         rcases invI y with ⟨_ | k, hk⟩
         · rfl
         · dsimp only [liftTo, liftInv, toF, invF]; exact Fin.ext (congrArg (· + 1) (congrArg Fin.val (ih.property.2.1 _)))
       rw [hmid]; exact ins.property.2.1 y,
     by
       intro x
       show (insertDesc I (sortDesc Is)).get (toI (liftTo x)) = (I :: Is).get x
       rw [ins.property.2.2 (liftTo x)]
       rcases x with ⟨_ | k, hk⟩
       · rfl
       · exact ih.property.2.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩⟩

private lemma filter_finRange_sorted {m : Nat} (B : List (Interval m)) (i : Fin m)
    (hB : ∀ (p q : Fin B.length), p.val < q.val → (B.get q).death ≤ (B.get p).death) :
    ∀ (p q : Fin (activeBarIndices B i).length), p.val < q.val →
      (B.get ((activeBarIndices B i).get q)).death ≤ (B.get ((activeBarIndices B i).get p)).death := by
  have hmono : ∀ (l : List (Fin B.length)) (P : Fin B.length → Bool),
      (∀ (p q : Fin l.length), p.val < q.val → (l.get p).val < (l.get q).val) →
      ∀ (p q : Fin (l.filter P).length), p.val < q.val →
        ((l.filter P).get p).val < ((l.filter P).get q).val := by
    intro l P
    induction l with
    | nil => intro _ p; exact Fin.elim0 p
    | cons a as ih =>
      intro hl
      have has : ∀ (p q : Fin as.length), p.val < q.val → (as.get p).val < (as.get q).val :=
        fun p q hpq => hl ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩
          (Nat.succ_lt_succ hpq)
      dsimp only [List.filter]
      cases hPa : P a
      · exact ih has
      · intro p q hpq
        rcases p with ⟨_ | p', hp⟩
        · rcases q with ⟨_ | q', hq⟩
          · omega
          · have hmem : (as.filter P).get ⟨q', Nat.lt_of_succ_lt_succ hq⟩ ∈ as :=
              (List.mem_filter.mp (List.get_mem (as.filter P) _)).1
            rcases List.get_of_mem hmem with ⟨idx, hidx⟩
            have hlt := hl ⟨0, Nat.zero_lt_succ _⟩ ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩
              (Nat.zero_lt_succ _)
            exact hidx ▸ hlt
        · rcases q with ⟨_ | q', hq⟩
          · exact absurd hpq (Nat.not_lt_zero _)
          · exact ih has ⟨p', Nat.lt_of_succ_lt_succ hp⟩ ⟨q', Nat.lt_of_succ_lt_succ hq⟩
              (Nat.lt_of_succ_lt_succ hpq)
  intro p q hpq
  have hfr : ∀ (p q : Fin (List.finRange B.length).length), p.val < q.val →
      ((List.finRange B.length).get p).val < ((List.finRange B.length).get q).val := by
    intro p q hpq; simpa using hpq
  exact hB _ _ (hmono (List.finRange B.length) (fun idx => (B.get idx).contains i) hfr p q hpq)

/-- Restrict a persistence module of length `m + 1` to its tail of length `m` (indices `1..m`). -/
private def tailPers {K : Type} {F : SimpleField K} {m : Nat} (M : VecPers F (m + 1)) :
    VecPers F m where
  dim := fun i => M.dim ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  trans := fun i hi => M.trans (i + 1) (Nat.succ_lt_succ hi)

/-- Part 1a: Gabriel / Crawley-Boevey Barcode Decomposition Theorem over any `SimpleField K`
and any finite length `m`. -/
private theorem part1a_barcode_decomposition {K : Type} (F : SimpleField K) :
    ∀ (m : Nat) (M : VecPers F m),
      ∃ B : List (Interval m), Nonempty (VecPersIso M (barcodePers F m B)) := by
  intro m
  induction m with
  | zero =>
    intro M
    exact ⟨[], ⟨{ iso := fun i => Fin.elim0 i, comm := fun _ hi => absurd hi (Nat.not_lt_zero _) }⟩⟩
  | succ m ih =>
    intro M
    cases m with
    | zero =>
      let I0 : Interval 1 := ⟨0, 0, Nat.le_refl 0, by decide⟩
      let B : List (Interval 1) := List.replicate (M.dim ⟨0, Nat.zero_lt_one⟩) I0
      have hlen : (activeBarIndices B ⟨0, Nat.zero_lt_one⟩).length = M.dim ⟨0, Nat.zero_lt_one⟩ := by
        unfold activeBarIndices
        have hall : (List.finRange B.length).filter (fun idx => (B.get idx).contains ⟨0, Nat.zero_lt_one⟩) =
            List.finRange B.length := by
          apply List.filter_eq_self.mpr
          intro idx _
          have hget : B.get idx = I0 := by simp [B]
          rw [hget]; rfl
        rw [hall, List.length_finRange, List.length_replicate]
      refine ⟨B, ⟨{
        iso := fun i =>
          match i with
          | ⟨0, _⟩ =>
            reindexIso F
              (fun p => ⟨p.val, by dsimp only [barcodePers]; rw [hlen]; exact p.isLt⟩)
              (fun q => ⟨q.val, by have hq : q.val < (activeBarIndices B ⟨0, Nat.zero_lt_one⟩).length := q.isLt; rw [hlen] at hq; exact hq⟩)
              (fun _ => rfl) (fun _ => rfl)
        comm := fun i hi => by omega }⟩⟩
    | succ m' =>
      -- Tail has length m' + 1 ≥ 1
      rcases ih (tailPers M) with ⟨B_raw, ⟨Φ_raw⟩⟩
      let B_tail : List (Interval (m' + 1)) := sortDesc B_raw
      let hp := sortDesc_perm B_raw
      let Φ_tail : VecPersIso (tailPers M) (barcodePers F (m' + 1) B_tail) :=
        vecPersIso_trans Φ_raw (barcodePers_permIso F B_raw B_tail hp.val.1 hp.val.2
          hp.property.1 hp.property.2.1 hp.property.2.2)
      let l0 := activeBarIndices B_tail ⟨0, Nat.zero_lt_succ m'⟩
      let d₀ := M.dim ⟨0, Nat.zero_lt_succ (m' + 1)⟩
      let r := l0.length
      -- Transport M.trans 0 into barcodePers F (m' + 1) B_tail at index 0
      let T : LinMap F d₀ r :=
        linMap_comp (Φ_tail.iso ⟨0, Nat.zero_lt_succ m'⟩).toMap (M.trans 0 (Nat.succ_lt_succ (Nat.zero_lt_succ m')))
      -- Apply elder-rule matrix reduction to T
      rcases elder_matrix_reduction F T with ⟨ops, C, mCol, hmCol_inj, hred⟩
      have hsorted0 : ∀ (p q : Fin r), p.val < q.val →
          (B_tail.get (l0.get q)).death ≤ (B_tail.get (l0.get p)).death :=
        filter_finRange_sorted B_tail ⟨0, Nat.zero_lt_succ m'⟩ (sortDesc_sorted B_raw)
      let Ψ_tail : VecPersIso (tailPers M) (barcodePers F (m' + 1) B_tail) :=
        vecPersIso_trans Φ_tail (elderRowOps_barcodeAuto F B_tail (Nat.zero_lt_succ m') hsorted0 ops)
      have hred_full : ∀ (u : Fin d₀ → K) (i : Fin r),
          (Ψ_tail.iso ⟨0, Nat.zero_lt_succ m'⟩).toMap.toFun
            ((M.trans 0 (Nat.succ_lt_succ (Nat.zero_lt_succ m'))).toFun (C.toMap.toFun u)) i =
            match mCol i with
            | some c => u c
            | none => F.zero := by
        let lhs : LinMap F d₀ r :=
          linMap_comp (Ψ_tail.iso ⟨0, Nat.zero_lt_succ m'⟩).toMap
            (linMap_comp (M.trans 0 (Nat.succ_lt_succ (Nat.zero_lt_succ m'))) C.toMap)
        let rhs : LinMap F d₀ r :=
          { toFun := fun u i => match mCol i with | some c => u c | none => F.zero
            map_add := fun u v i => by cases mCol i; exact (F.zero_add F.zero).symm; rfl
            map_smul := fun s u i => by cases mCol i; exact (sf_mul_zero F s).symm; rfl }
        intro u i
        have heq := linMap_eq_of_basis lhs rhs (fun c => funext fun j => by
          have h0 : (Ψ_tail.iso ⟨0, Nat.zero_lt_succ m'⟩).toMap =
              linMap_comp (elderRowOpsIso F ops).toMap (Φ_tail.iso ⟨0, Nat.zero_lt_succ m'⟩).toMap := by
            show linMap_comp ((elderRowOps_barcodeAuto F B_tail _ hsorted0 ops).iso ⟨0, _⟩).toMap _ = _
            rw [elderRowOps_barcodeAuto_zero]; rfl
          show (Ψ_tail.iso ⟨0, Nat.zero_lt_succ m'⟩).toMap.toFun
              ((M.trans 0 _).toFun (C.toMap.toFun (vbasis F c))) j = _
          rw [h0]
          have h1 := hred c j
          dsimp only [linMap_comp, T] at h1 ⊢
          rw [h1]
          dsimp only [rhs, vbasis]
          cases hm : mCol j with
          | none => rfl
          | some c' =>
            by_cases hcc : c' = c
            · subst hcc; simp
            · have hne : (some c' : Option (Fin d₀)) ≠ some c := fun h => hcc (Option.some.inj h)
              simp [hne, hcc]) u
        exact congrFun heq i
      -- Construct the extended barcode B_new of length m' + 2:
      -- 1) For each bar idx in B_tail: if idx = l0.get p and mCol p = some _, extend to [0, death + 1];
      --    otherwise shift to [birth + 1, death + 1].
      -- 2) For each unmatched column c in Fin d₀ (not in image of mCol), add a bar [0, 0].
      let isMatchedBar : Fin B_tail.length → Bool := fun idx =>
        match findPosFin l0 idx with
        | some p => (mCol p).isSome
        | none => false
      let extBar : Fin B_tail.length → Interval (m' + 2) := fun idx =>
        let I := B_tail.get idx
        if isMatchedBar idx then
          ⟨0, I.death + 1, Nat.zero_le _, Nat.succ_lt_succ I.hlt⟩
        else
          ⟨I.birth + 1, I.death + 1, Nat.succ_le_succ I.hle, Nat.succ_lt_succ I.hlt⟩
      let matchedCols : List (Fin d₀) := (List.finRange r).filterMap mCol
      let unmatchedCols : List (Fin d₀) := (List.finRange d₀).filter (fun c => decide (c ∉ matchedCols))
      let B_ext : List (Interval (m' + 2)) := (List.finRange B_tail.length).map extBar
      let B_new0 : List (Interval (m' + 2)) :=
        unmatchedCols.map (fun _ => ⟨0, 0, Nat.le_refl 0, Nat.zero_lt_succ (m' + 1)⟩)
      let B_new : List (Interval (m' + 2)) := B_ext ++ B_new0
      have hlen_ext : B_ext.length = B_tail.length := by simp [B_ext]
      have hlen_new0 : B_new0.length = unmatchedCols.length := by simp [B_new0]
      have hlen_new : B_new.length = B_tail.length + unmatchedCols.length := by
        simp [B_new, hlen_ext, hlen_new0]
      -- Helper: bar at idx < B_tail.length in B_new is extBar idx
      have hget_left : ∀ (idx : Fin B_tail.length),
          B_new.get ⟨idx.val, by rw [hlen_new]; omega⟩ = extBar idx := by
        intro idx
        have hlt : idx.val < B_ext.length := by rw [hlen_ext]; exact idx.isLt
        show (B_ext ++ B_new0)[idx.val]'(by rw [List.length_append, hlen_ext, hlen_new0]; omega) = extBar idx
        rw [List.getElem_append_left hlt]
        simp [B_ext]
      have hget_right : ∀ (k : Nat) (hk : k < unmatchedCols.length),
          B_new.get ⟨B_tail.length + k, by rw [hlen_new]; omega⟩ =
            ⟨0, 0, Nat.le_refl 0, Nat.zero_lt_succ (m' + 1)⟩ := by
        intro k hk
        have hge : B_ext.length ≤ B_tail.length + k := by rw [hlen_ext]; omega
        show (B_ext ++ B_new0)[B_tail.length + k]'(by rw [List.length_append, hlen_ext, hlen_new0]; omega) = _
        rw [List.getElem_append_right hge]
        simp [B_new0, hlen_ext]
      -- At t + 1 (any t : Fin (m' + 1)), active bars in B_new are EXACTLY the left bars active in B_tail at t!
      have hact_succ : ∀ (t : Fin (m' + 1)) (idx : Fin B_new.length),
          (B_new.get idx).contains ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ = true ↔
          ∃ hlt : idx.val < B_tail.length, (B_tail.get ⟨idx.val, hlt⟩).contains t = true := by
        intro t idx
        by_cases hlt : idx.val < B_tail.length
        · have h1 : B_new.get idx = extBar ⟨idx.val, hlt⟩ := hget_left ⟨idx.val, hlt⟩
          rw [h1]
          dsimp only [extBar, Interval.contains]
          split
          · rename_i hm
            have h0in : (B_tail.get ⟨idx.val, hlt⟩).birth = 0 := by
              dsimp only [isMatchedBar] at hm
              cases hf : findPosFin l0 ⟨idx.val, hlt⟩ with
              | none => rw [hf] at hm; cases hm
              | some p =>
                have hmem := (mem_activeBarIndices B_tail ⟨0, Nat.zero_lt_succ m'⟩ ⟨idx.val, hlt⟩).mp
                  ((findPosFin_some_eq _ _ p hf) ▸ List.get_mem l0 p)
                unfold Interval.contains at hmem; simp only [decide_eq_true_eq] at hmem
                omega
            simp only [decide_eq_true_eq, h0in]
            exact ⟨fun h => ⟨hlt, Nat.zero_le _, Nat.le_of_succ_le_succ h.2⟩,
              fun ⟨_, _, hd⟩ => ⟨Nat.zero_le _, Nat.succ_le_succ hd⟩⟩
          · simp only [decide_eq_true_eq]
            exact ⟨fun h => ⟨hlt, Nat.le_of_succ_le_succ h.1, Nat.le_of_succ_le_succ h.2⟩,
              fun ⟨_, hb, hd⟩ => ⟨Nat.succ_le_succ hb, Nat.succ_le_succ hd⟩⟩
        · have hk : idx.val - B_tail.length < unmatchedCols.length := by omega
          have hget_idx : B_new.get idx = ⟨0, 0, Nat.le_refl 0, Nat.zero_lt_succ _⟩ := by
            have heq_idx : idx = ⟨B_tail.length + (idx.val - B_tail.length), Nat.lt_of_lt_of_eq (by omega) hlen_new.symm⟩ :=
              Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)).symm
            rw [heq_idx]; exact hget_right _ hk
          rw [hget_idx]
          unfold Interval.contains
          simp only [decide_eq_true_eq]
          exact ⟨fun h => by omega, fun ⟨h, _⟩ => absurd h hlt⟩
      -- Map active bar indices at t + 1 bijectively to activeBarIndices B_tail t
      let toSuccIdx : ∀ (t : Fin (m' + 1)), Fin (activeBarIndices B_tail t).length →
          Fin (activeBarIndices B_new ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩).length := fun t p =>
        let idxT := (activeBarIndices B_tail t).get p
        let idxN : Fin B_new.length := ⟨idxT.val, by rw [hlen_new]; omega⟩
        match h : findPosFin (activeBarIndices B_new ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩) idxN with
        | some q => q
        | none =>
          absurd (by
            rw [mem_activeBarIndices, hact_succ]
            exact ⟨idxT.isLt, (mem_activeBarIndices B_tail t idxT).mp (List.get_mem _ p)⟩)
            ((findPosFin_none_iff _ _).mp h)
      let invSuccIdx : ∀ (t : Fin (m' + 1)),
          Fin (activeBarIndices B_new ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩).length →
          Fin (activeBarIndices B_tail t).length := fun t q =>
        let idxN := (activeBarIndices B_new ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩).get q
        have hmem := (hact_succ t idxN).mp ((mem_activeBarIndices B_new _ idxN).mp (List.get_mem _ q))
        match h : findPosFin (activeBarIndices B_tail t) ⟨idxN.val, hmem.1⟩ with
        | some p => p
        | none =>
          absurd ((mem_activeBarIndices B_tail t _).mpr hmem.2) ((findPosFin_none_iff _ _).mp h)
      have htoSucc_get : ∀ t p,
          ((activeBarIndices B_new ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩).get (toSuccIdx t p)).val =
            ((activeBarIndices B_tail t).get p).val := by
        intro t p
        dsimp only [toSuccIdx]
        split
        · rename_i q hq; exact congrArg Fin.val (findPosFin_some_eq _ _ q hq)
        · rename_i hnone
          exact absurd (by
            rw [mem_activeBarIndices, hact_succ]
            exact ⟨_, (mem_activeBarIndices B_tail t _).mp (List.get_mem _ p)⟩)
            ((findPosFin_none_iff _ _).mp hnone)
      have hinvSucc_get : ∀ t q,
          ((activeBarIndices B_tail t).get (invSuccIdx t q)).val =
            ((activeBarIndices B_new ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩).get q).val := by
        intro t q
        dsimp only [invSuccIdx]
        split
        · rename_i p hp; exact congrArg Fin.val (findPosFin_some_eq _ _ p hp)
        · rename_i hnone
          have hmem := (hact_succ t _).mp ((mem_activeBarIndices B_new _ _).mp (List.get_mem _ q))
          exact absurd ((mem_activeBarIndices B_tail t _).mpr hmem.2) ((findPosFin_none_iff _ _).mp hnone)
      have hli_succ : ∀ t p, invSuccIdx t (toSuccIdx t p) = p := by
        intro t p
        have heq : (activeBarIndices B_tail t).get (invSuccIdx t (toSuccIdx t p)) =
            (activeBarIndices B_tail t).get p := Fin.ext ((hinvSucc_get t _).trans (htoSucc_get t p))
        have h1 := findPosFin_get (activeBarIndices B_tail t) (activeBarIndices_nodup B_tail t) (invSuccIdx t (toSuccIdx t p))
        have h2 := findPosFin_get (activeBarIndices B_tail t) (activeBarIndices_nodup B_tail t) p
        rw [heq] at h1
        exact Option.some.inj (h1.symm.trans h2)
      have hri_succ : ∀ t q, toSuccIdx t (invSuccIdx t q) = q := by
        intro t q
        have heq : (activeBarIndices B_new ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩).get (toSuccIdx t (invSuccIdx t q)) =
            (activeBarIndices B_new ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩).get q :=
          Fin.ext ((htoSucc_get t _).trans (hinvSucc_get t q))
        have h1 := findPosFin_get (activeBarIndices B_new _) (activeBarIndices_nodup B_new _) (toSuccIdx t (invSuccIdx t q))
        have h2 := findPosFin_get (activeBarIndices B_new _) (activeBarIndices_nodup B_new _) q
        rw [heq] at h1
        exact Option.some.inj (h1.symm.trans h2)
      -- Now construct the bijection at index 0 between Fin d₀ and Fin (activeBarIndices B_new 0).length!
      have hunm_nodup : unmatchedCols.Nodup :=
        nodup_filter _ _ (List.nodup_finRange d₀)
      have hact0_iff : ∀ (idx : Fin B_new.length),
          (B_new.get idx).contains ⟨0, Nat.zero_lt_succ (m' + 1)⟩ = true ↔
            (∃ hlt : idx.val < B_tail.length, isMatchedBar ⟨idx.val, hlt⟩ = true) ∨
            B_tail.length ≤ idx.val := by
        intro idx
        by_cases hlt : idx.val < B_tail.length
        · rw [hget_left ⟨idx.val, hlt⟩]
          dsimp only [extBar, Interval.contains]
          cases hm : isMatchedBar ⟨idx.val, hlt⟩
          · simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq]
            exact ⟨fun h => by omega, fun h => by rcases h with ⟨_, h1⟩ | h2; rw [hm] at h1; cases h1; omega⟩
          · simp only [ite_true, decide_eq_true_eq]
            exact ⟨fun _ => Or.inl ⟨hlt, hm⟩, fun _ => ⟨Nat.le_refl 0, Nat.zero_le _⟩⟩
        · have hk : idx.val - B_tail.length < unmatchedCols.length := by omega
          have hget_idx : B_new.get idx = ⟨0, 0, Nat.le_refl 0, Nat.zero_lt_succ _⟩ := by
            have heq_idx : idx = ⟨B_tail.length + (idx.val - B_tail.length), Nat.lt_of_lt_of_eq (by omega) hlen_new.symm⟩ :=
              Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)).symm
            rw [heq_idx]; exact hget_right _ hk
          rw [hget_idx]
          unfold Interval.contains; simp only [decide_eq_true_eq]
          exact ⟨fun _ => Or.inr (Nat.le_of_not_lt hlt), fun _ => ⟨Nat.le_refl 0, Nat.le_refl 0⟩⟩
      let colToBarIdx : Fin d₀ → Fin B_new.length := fun c =>
        match h : (List.finRange r).find? (fun p => decide (mCol p = some c)) with
        | some p => ⟨(l0.get p).val, by rw [hlen_new]; omega⟩
        | none =>
          match hu : findPosFin unmatchedCols c with
          | some k => ⟨B_tail.length + k.val, by rw [hlen_new]; omega⟩
          | none =>
            absurd (by
              have hnotm : c ∉ matchedCols := by
                intro hm
                rcases List.mem_filterMap.mp hm with ⟨p, _, hp⟩
                exact List.find?_eq_none.mp h p (List.mem_finRange p) (decide_eq_true hp)
              exact List.mem_filter.mpr ⟨List.mem_finRange c, decide_eq_true hnotm⟩)
              ((findPosFin_none_iff _ _).mp hu)
      have hcolToBar_active : ∀ c : Fin d₀,
          colToBarIdx c ∈ activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩ := by
        intro c
        rw [mem_activeBarIndices, hact0_iff]
        dsimp only [colToBarIdx]
        split
        · rename_i p h
          left
          refine ⟨(l0.get p).isLt, ?_⟩
          have hdec := List.find?_some h
          have hp : mCol p = some c := of_decide_eq_true hdec
          dsimp only [isMatchedBar]
          rw [findPosFin_get l0 (activeBarIndices_nodup B_tail _) p]; dsimp only; rw [hp]; rfl
        · rename_i h
          split
          · right; exact Nat.le_add_right _ _
          · rename_i hu
            have hnotm : c ∉ matchedCols := by
              intro hm
              rcases List.mem_filterMap.mp hm with ⟨p, _, hp⟩
              exact List.find?_eq_none.mp h p (List.mem_finRange p) (decide_eq_true hp)
            exact absurd (List.mem_filter.mpr ⟨List.mem_finRange c, decide_eq_true hnotm⟩)
              ((findPosFin_none_iff _ _).mp hu)
      let barIdxToCol : (idx : Fin B_new.length) →
          idx ∈ activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩ → Fin d₀ := fun idx hmem =>
        if hlt : idx.val < B_tail.length then
          match hf : findPosFin l0 ⟨idx.val, hlt⟩ with
          | some p =>
            match hm : mCol p with
            | some c => c
            | none =>
              absurd ((hact0_iff idx).mp ((mem_activeBarIndices B_new _ idx).mp hmem)) (by
                rintro (⟨_, hmb⟩ | hge)
                · dsimp only [isMatchedBar] at hmb; rw [hf] at hmb; dsimp only at hmb; rw [hm] at hmb; cases hmb
                · omega)
          | none =>
            absurd ((hact0_iff idx).mp ((mem_activeBarIndices B_new _ idx).mp hmem)) (by
              rintro (⟨_, hmb⟩ | hge)
              · dsimp only [isMatchedBar] at hmb; rw [hf] at hmb; cases hmb
              · omega)
        else
          unmatchedCols.get ⟨idx.val - B_tail.length, by omega⟩
      have hbar_col_li : ∀ c : Fin d₀, barIdxToCol (colToBarIdx c) (hcolToBar_active c) = c := by
        intro c
        have hcol_eq : ∀ (x : Fin B_new.length) (hx : x ∈ activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩),
            colToBarIdx c = x → barIdxToCol (colToBarIdx c) (hcolToBar_active c) = barIdxToCol x hx := by
          intro x hx hEq; subst hEq; rfl
        cases h : (List.finRange r).find? (fun p => decide (mCol p = some c)) with
        | some p =>
          have hdec := List.find?_some h
          have hp : mCol p = some c := of_decide_eq_true hdec
          have hcb : colToBarIdx c = ⟨(l0.get p).val, by rw [hlen_new]; omega⟩ := by
            dsimp only [colToBarIdx]
            split
            · rename_i p' h'; have hpp := Option.some.inj (h'.symm.trans h); subst hpp; rfl
            · rename_i h'; rw [h] at h'; cases h'
          rw [hcol_eq _ (hcb ▸ hcolToBar_active c) hcb]
          dsimp only [barIdxToCol]
          have hlt : (l0.get p).val < B_tail.length := (l0.get p).isLt
          simp only [hlt, dite_true]
          have hg := findPosFin_get l0 (activeBarIndices_nodup B_tail _) p
          split
          · rename_i p' hp'
            have hpp : p' = p := Option.some.inj (hp'.symm.trans hg)
            subst hpp
            split
            · rename_i c' hc'; exact Option.some.inj (hc'.symm.trans hp)
            · rename_i hnone; rw [hp] at hnone; cases hnone
          · rename_i hnone; rw [hg] at hnone; cases hnone
        | none =>
          cases hu : findPosFin unmatchedCols c with
          | some k =>
            have hcb : colToBarIdx c = ⟨B_tail.length + k.val, by rw [hlen_new]; omega⟩ := by
              dsimp only [colToBarIdx]
              split
              · rename_i p' h'; rw [h] at h'; cases h'
              · split
                · rename_i k' hu'; have hkk := Option.some.inj (hu'.symm.trans hu); subst hkk; rfl
                · rename_i hu'; rw [hu] at hu'; cases hu'
            rw [hcol_eq _ (hcb ▸ hcolToBar_active c) hcb]
            dsimp only [barIdxToCol]
            have hnlt : ¬ (B_tail.length + k.val < B_tail.length) := by omega
            simp only [hnlt, dite_false]
            have hfin : (⟨B_tail.length + k.val - B_tail.length, by omega⟩ : Fin unmatchedCols.length) = k :=
              Fin.ext (Nat.add_sub_cancel_left _ _)
            rw [hfin]
            exact findPosFin_some_eq unmatchedCols c k hu
          | none =>
            have hnotm : c ∉ matchedCols := by
              intro hm
              rcases List.mem_filterMap.mp hm with ⟨p, _, hp⟩
              exact List.find?_eq_none.mp h p (List.mem_finRange p) (decide_eq_true hp)
            exact absurd (List.mem_filter.mpr ⟨List.mem_finRange c, decide_eq_true hnotm⟩)
              ((findPosFin_none_iff _ _).mp hu)
      have hbar_col_ri : ∀ (idx : Fin B_new.length)
          (hmem : idx ∈ activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩),
          colToBarIdx (barIdxToCol idx hmem) = idx := by
        intro idx hmem
        dsimp only [barIdxToCol]
        by_cases hlt : idx.val < B_tail.length
        · simp only [hlt, dite_true]
          split
          · rename_i p hf
            split
            · rename_i c hm
              dsimp only [colToBarIdx]
              split
              · rename_i p' hfind
                have hdec := List.find?_some hfind
                have hp' : mCol p' = some c := of_decide_eq_true hdec
                have hpp : p' = p := hmCol_inj p' p c hp' hm
                subst hpp
                exact Fin.ext (show (l0.get p').val = idx.val from congrArg Fin.val (findPosFin_some_eq l0 ⟨idx.val, hlt⟩ p' hf))
              · rename_i hfind
                exact absurd (decide_eq_true hm) (List.find?_eq_none.mp hfind p (List.mem_finRange p))
            · rename_i hm
              exfalso
              rcases (hact0_iff idx).mp ((mem_activeBarIndices B_new _ idx).mp hmem) with ⟨_, hmb⟩ | hge
              · dsimp only [isMatchedBar] at hmb; rw [hf] at hmb; dsimp only at hmb; rw [hm] at hmb; cases hmb
              · omega
          · rename_i hf
            exfalso
            rcases (hact0_iff idx).mp ((mem_activeBarIndices B_new _ idx).mp hmem) with ⟨_, hmb⟩ | hge
            · dsimp only [isMatchedBar] at hmb; rw [hf] at hmb; cases hmb
            · omega
        · simp only [hlt, dite_false]
          let k : Fin unmatchedCols.length := ⟨idx.val - B_tail.length, by omega⟩
          let c := unmatchedCols.get k
          have hc_unm : c ∉ matchedCols := of_decide_eq_true (List.mem_filter.mp (List.get_mem unmatchedCols k)).2
          have hfind : (List.finRange r).find? (fun p' => decide (mCol p' = some c)) = none := by
            rw [List.find?_eq_none]
            intro p' _ hdec
            exact hc_unm (List.mem_filterMap.mpr ⟨p', List.mem_finRange p', of_decide_eq_true hdec⟩)
          dsimp only [colToBarIdx]
          split
          · rename_i p' hp'; rw [hfind] at hp'; cases hp'
          · split
            · rename_i k' hk'
              have hk_eq : k' = k := Option.some.inj (hk'.symm.trans (findPosFin_get unmatchedCols hunm_nodup k))
              subst hk_eq; exact Fin.ext (by dsimp only [k]; omega)
            · rename_i hu
              have hgetk := findPosFin_get unmatchedCols hunm_nodup k
              rw [hu] at hgetk; cases hgetk
      let toZeroIdx : Fin d₀ → Fin (activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩).length :=
        fun c =>
          match h : findPosFin (activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩) (colToBarIdx c) with
          | some q => q
          | none => absurd (hcolToBar_active c) ((findPosFin_none_iff _ _).mp h)
      let invZeroIdx : Fin (activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩).length → Fin d₀ :=
        fun q => barIdxToCol ((activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩).get q) (List.get_mem _ q)
      have htoZero_get : ∀ c,
          (activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩).get (toZeroIdx c) = colToBarIdx c := by
        intro c
        dsimp only [toZeroIdx]
        split
        · rename_i q hq; exact findPosFin_some_eq _ _ q hq
        · rename_i hnone; exact absurd (hcolToBar_active c) ((findPosFin_none_iff _ _).mp hnone)
      have hli_zero : ∀ c, invZeroIdx (toZeroIdx c) = c := by
        intro c
        dsimp only [invZeroIdx]
        have h1 := htoZero_get c
        have h2 : ∀ (idx₁ idx₂ : Fin B_new.length) (h₁ : idx₁ ∈ activeBarIndices B_new _)
            (h₂ : idx₂ ∈ activeBarIndices B_new _), idx₁ = idx₂ →
            barIdxToCol idx₁ h₁ = barIdxToCol idx₂ h₂ := fun _ _ _ _ heq => by subst heq; rfl
        exact (h2 _ _ (List.get_mem _ (toZeroIdx c)) (hcolToBar_active c) h1).trans (hbar_col_li c)
      have hri_zero : ∀ q, toZeroIdx (invZeroIdx q) = q := by
        intro q
        have heq : (activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩).get (toZeroIdx (invZeroIdx q)) =
            (activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩).get q :=
          (htoZero_get (invZeroIdx q)).trans (hbar_col_ri _ (List.get_mem _ q))
        have h1 := findPosFin_get (activeBarIndices B_new _) (activeBarIndices_nodup B_new _) (toZeroIdx (invZeroIdx q))
        have h2 := findPosFin_get (activeBarIndices B_new _) (activeBarIndices_nodup B_new _) q
        rw [heq] at h1
        exact Option.some.inj (h1.symm.trans h2)
      -- Assemble the full VecPersIso M (barcodePers F (m' + 2) B_new)!
      let iso0 : LinIso F d₀ (activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩).length :=
        linIso_trans (linIso_symm C) (reindexIso F toZeroIdx invZeroIdx hli_zero hri_zero)
      let isoSucc : ∀ t : Fin (m' + 1),
          LinIso F (M.dim ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)
            (activeBarIndices B_new ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩).length := fun t =>
        linIso_trans (Ψ_tail.iso t) (reindexIso F (toSuccIdx t) (invSuccIdx t) (hli_succ t) (hri_succ t))
      refine ⟨B_new, ⟨{
        iso := fun t =>
          match t with
          | ⟨0, _⟩ => iso0
          | ⟨k + 1, hk⟩ => isoSucc ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        comm := fun i hi u => funext fun q => by
          cases i with
          | zero =>
            -- Commutativity at 0 → 1
            let u' := C.invMap.toFun u
            have hu : u = C.toMap.toFun u' := (C.right_inv u).symm
            rw [hu]
            have h1 : (iso0.toMap.toFun (C.toMap.toFun u')) = fun q0 => u' (invZeroIdx q0) := by
              funext q0
              show C.invMap.toFun (C.toMap.toFun u') (invZeroIdx q0) = u' (invZeroIdx q0)
              rw [C.left_inv]
            dsimp only [isoSucc, linIso_trans, reindexIso, linMap_comp, barcodePers] at q ⊢
            rw [h1, hred_full u' (invSuccIdx ⟨0, Nat.zero_lt_succ m'⟩ q)]
            let p := invSuccIdx ⟨0, Nat.zero_lt_succ m'⟩ q
            have hqval : ((activeBarIndices B_new ⟨1, hi⟩).get q).val = (l0.get p).val :=
              (hinvSucc_get ⟨0, Nat.zero_lt_succ m'⟩ q).symm
            cases hm : mCol p with
            | some c =>
              have hfind0 : findPosFin (activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩)
                  ((activeBarIndices B_new ⟨1, hi⟩).get q) = some (toZeroIdx c) := by
                have hfind_c : (List.finRange r).find? (fun p' => decide (mCol p' = some c)) = some p := by
                  cases hf : (List.finRange r).find? (fun p' => decide (mCol p' = some c)) with
                  | none => exact absurd (decide_eq_true hm) (List.find?_eq_none.mp hf p (List.mem_finRange p))
                  | some p' =>
                    have hdec := List.find?_some hf
                    have hp' := of_decide_eq_true hdec
                    rw [hmCol_inj p' p c hp' hm]
                have hcol : colToBarIdx c = (activeBarIndices B_new ⟨1, hi⟩).get q := by
                  dsimp only [colToBarIdx]
                  split
                  · rename_i p' hp'
                    have hpp : p' = p := Option.some.inj (hp'.symm.trans hfind_c)
                    subst hpp; exact Fin.ext hqval.symm
                  · rename_i hnone; rw [hfind_c] at hnone; cases hnone
                have hget0 := htoZero_get c
                rw [hcol] at hget0
                have hg := findPosFin_get (activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩)
                  (activeBarIndices_nodup B_new _) (toZeroIdx c)
                rw [hget0] at hg
                exact hg
              rw [hfind0]; dsimp only; rw [hli_zero]
            | none =>
              have hnot0 : (activeBarIndices B_new ⟨1, hi⟩).get q ∉
                  activeBarIndices B_new ⟨0, Nat.zero_lt_succ (m' + 1)⟩ := by
                intro hmem0
                rcases (hact0_iff _).mp ((mem_activeBarIndices B_new _ _).mp hmem0) with ⟨hlt, hmb⟩ | hge
                · dsimp only [isMatchedBar] at hmb
                  have heq_idx : (⟨((activeBarIndices B_new ⟨1, hi⟩).get q).val, hlt⟩ : Fin B_tail.length) =
                      l0.get p := Fin.ext hqval
                  rw [heq_idx, findPosFin_get l0 (activeBarIndices_nodup B_tail _) p] at hmb; dsimp only at hmb; rw [hm] at hmb
                  cases hmb
                · exact Nat.not_lt_of_ge hge (hqval ▸ (l0.get p).isLt)
              rw [(findPosFin_none_iff _ _).mpr hnot0]
          | succ k =>
            -- Commutativity at k + 1 → k + 2 follows from Ψ_tail.comm
            have hk : k + 1 < m' + 1 := Nat.lt_of_succ_lt_succ hi
            dsimp only [isoSucc, linIso_trans, reindexIso, linMap_comp, barcodePers] at q ⊢
            have hcomm := Ψ_tail.comm k hk u
            dsimp only [tailPers, barcodePers] at hcomm
            rw [hcomm]
            have hqval : ((activeBarIndices B_new ⟨k + 2, hi⟩).get q).val =
                ((activeBarIndices B_tail ⟨k + 1, hk⟩).get (invSuccIdx ⟨k + 1, hk⟩ q)).val :=
              (hinvSucc_get ⟨k + 1, hk⟩ q).symm
            cases hf : findPosFin (activeBarIndices B_tail ⟨k, Nat.lt_of_succ_lt hk⟩)
                ((activeBarIndices B_tail ⟨k + 1, hk⟩).get (invSuccIdx ⟨k + 1, hk⟩ q)) with
            | some pT =>
              have hpT_get := findPosFin_some_eq _ _ pT hf
              have hfindN : findPosFin (activeBarIndices B_new ⟨k + 1, Nat.lt_of_succ_lt hi⟩)
                  ((activeBarIndices B_new ⟨k + 2, hi⟩).get q) =
                  some (toSuccIdx ⟨k, Nat.lt_of_succ_lt hk⟩ pT) := by
                have heqN : (activeBarIndices B_new ⟨k + 1, Nat.lt_of_succ_lt hi⟩).get
                    (toSuccIdx ⟨k, Nat.lt_of_succ_lt hk⟩ pT) =
                    (activeBarIndices B_new ⟨k + 2, hi⟩).get q :=
                  Fin.ext ((htoSucc_get ⟨k, Nat.lt_of_succ_lt hk⟩ pT).trans
                    ((congrArg Fin.val hpT_get).trans hqval.symm))
                have hg := findPosFin_get (activeBarIndices B_new ⟨k + 1, Nat.lt_of_succ_lt hi⟩)
                  (activeBarIndices_nodup B_new _) (toSuccIdx ⟨k, Nat.lt_of_succ_lt hk⟩ pT)
                rw [heqN] at hg
                exact hg
              rw [hfindN]; dsimp only; rw [hf]; dsimp only; rw [hli_succ]
            | none =>
              have hnotT := (findPosFin_none_iff _ _).mp hf
              have hnotN : (activeBarIndices B_new ⟨k + 2, hi⟩).get q ∉
                  activeBarIndices B_new ⟨k + 1, Nat.lt_of_succ_lt hi⟩ := by
                intro hmemN
                rcases (hact_succ ⟨k, Nat.lt_of_succ_lt hk⟩ _).mp
                    ((mem_activeBarIndices B_new _ _).mp hmemN) with ⟨hlt, hcon⟩
                apply hnotT
                have heqT : (⟨((activeBarIndices B_new ⟨k + 2, hi⟩).get q).val, hlt⟩ : Fin B_tail.length) =
                    (activeBarIndices B_tail ⟨k + 1, hk⟩).get (invSuccIdx ⟨k + 1, hk⟩ q) :=
                  Fin.ext hqval
                rw [mem_activeBarIndices, ← heqT]
                exact hcon
              rw [(findPosFin_none_iff _ _).mpr hnotN]; dsimp only; rw [hf] }⟩⟩

/-! ### Section 4: Part 1b — Barcode Uniqueness via Rank Invariants & Inclusion-Exclusion -/

/-- Composite transition map `M_b → M_{b + k}` for `b + k < m`. -/
private def compTrans {K : Type} {F : SimpleField K} {m : Nat} (M : VecPers F m) :
    ∀ (b k : Nat) (h : b + k < m),
      LinMap F (M.dim ⟨b, Nat.lt_of_le_of_lt (Nat.le_add_right b k) h⟩) (M.dim ⟨b + k, h⟩)
  | _, 0, _ => linMap_id F _
  | b, k + 1, h =>
    linMap_comp (M.trans (b + k) h) (compTrans M b k (Nat.lt_of_succ_lt h))

private lemma vecPersIso_comm_compTrans {K : Type} {F : SimpleField K} {m : Nat}
    {M N : VecPers F m} (Φ : VecPersIso M N) :
    ∀ (b k : Nat) (h : b + k < m)
      (u : Fin (M.dim ⟨b, Nat.lt_of_le_of_lt (Nat.le_add_right b k) h⟩) → K),
      (Φ.iso ⟨b + k, h⟩).toMap.toFun ((compTrans M b k h).toFun u) =
        (compTrans N b k h).toFun ((Φ.iso ⟨b, Nat.lt_of_le_of_lt (Nat.le_add_right b k) h⟩).toMap.toFun u)
  | _, 0, _, _ => rfl
  | b, k + 1, h, u => by
    show (Φ.iso ⟨b + k + 1, h⟩).toMap.toFun
        ((M.trans (b + k) h).toFun ((compTrans M b k (Nat.lt_of_succ_lt h)).toFun u)) =
      (N.trans (b + k) h).toFun
        ((compTrans N b k (Nat.lt_of_succ_lt h)).toFun
          ((Φ.iso ⟨b, _⟩).toMap.toFun u))
    rw [Φ.comm (b + k) h, vecPersIso_comm_compTrans Φ b k (Nat.lt_of_succ_lt h) u]

private lemma compTrans_barcodePers {K : Type} (F : SimpleField K) {m : Nat}
    (B : List (Interval m)) :
    ∀ (b k : Nat) (h : b + k < m)
      (u : Fin (activeBarIndices B ⟨b, Nat.lt_of_le_of_lt (Nat.le_add_right b k) h⟩).length → K)
      (q : Fin (activeBarIndices B ⟨b + k, h⟩).length),
      (compTrans (barcodePers F m B) b k h).toFun u q =
        match findPosFin (activeBarIndices B ⟨b, Nat.lt_of_le_of_lt (Nat.le_add_right b k) h⟩)
            ((activeBarIndices B ⟨b + k, h⟩).get q) with
        | some p => u p
        | none => F.zero
  | b, 0, h, u, q => by
    dsimp only [compTrans, linMap_id]
    have hq := findPosFin_get (activeBarIndices B ⟨b + 0, h⟩) (activeBarIndices_nodup B ⟨b + 0, h⟩) q
    simp only [Nat.add_zero] at hq ⊢
    rw [hq]
  | b, k + 1, h, u, q => by
    dsimp only [compTrans, linMap_comp]
    have htr : ∀ v : Fin ((barcodePers F m B).dim ⟨b + k, Nat.lt_of_succ_lt h⟩) → K,
        ((barcodePers F m B).trans (b + k) h).toFun v q =
        match findPosFin (activeBarIndices B ⟨b + k, Nat.lt_of_succ_lt h⟩)
            ((activeBarIndices B ⟨b + (k + 1), h⟩).get q) with
        | some p1 => v p1
        | none => F.zero := fun _ => by
          dsimp only [barcodePers]
          cases findPosFin (activeBarIndices B ⟨b + k, Nat.lt_of_succ_lt h⟩)
              ((activeBarIndices B ⟨b + (k + 1), h⟩).get q) <;> rfl
    rw [htr]
    cases h1 : findPosFin (activeBarIndices B ⟨b + k, Nat.lt_of_succ_lt h⟩)
        ((activeBarIndices B ⟨b + (k + 1), h⟩).get q) with
    | some p1 =>
      dsimp only
      rw [compTrans_barcodePers F B b k (Nat.lt_of_succ_lt h) u p1,
        findPosFin_some_eq _ _ p1 h1]
      cases findPosFin (activeBarIndices B ⟨b, Nat.lt_of_le_of_lt (Nat.le_add_right b (k + 1)) h⟩)
          ((activeBarIndices B ⟨b + (k + 1), h⟩).get q) <;> rfl
    | none =>
      have hnot1 := (findPosFin_none_iff _ _).mp h1
      have hnotb : (activeBarIndices B ⟨b + (k + 1), h⟩).get q ∉
          activeBarIndices B ⟨b, Nat.lt_of_le_of_lt (Nat.le_add_right b (k + 1)) h⟩ := by
        intro hmem
        apply hnot1
        have hcon1 := (mem_activeBarIndices B ⟨b + (k + 1), h⟩ _).mp (List.get_mem _ q)
        have hconb := (mem_activeBarIndices B ⟨b, _⟩ _).mp hmem
        rw [mem_activeBarIndices]
        unfold Interval.contains at hcon1 hconb ⊢
        simp only [decide_eq_true_eq] at hcon1 hconb ⊢
        exact ⟨Nat.le_trans hconb.1 (Nat.le_add_right b k), Nat.le_trans (Nat.le_succ _) hcon1.2⟩
      rw [(findPosFin_none_iff _ _).mpr hnotb]

private def spanIndices {m : Nat} (B : List (Interval m)) (b d : Nat) : List (Fin B.length) :=
  (List.finRange B.length).filter (fun idx => decide ((B.get idx).birth ≤ b ∧ d ≤ (B.get idx).death))

private lemma spanIndices_length {m : Nat} (B : List (Interval m)) (b d : Nat) :
    (spanIndices B b d).length =
      (B.filter (fun I => decide (I.birth ≤ b ∧ d ≤ I.death))).length := by
  unfold spanIndices
  have h : ∀ (L : List (Interval m)) (P : Interval m → Bool),
      ((List.finRange L.length).filter (fun idx => P (L.get idx))).length = (L.filter P).length := by
    intro L P
    induction L with
    | nil => rfl
    | cons a as ih =>
      have hfr : List.finRange (a :: as).length = ⟨0, Nat.zero_lt_succ _⟩ :: (List.finRange as.length).map Fin.succ :=
        List.finRange_succ
      rw [hfr, List.filter_cons, List.filter_cons]
      have hmap : (((List.finRange as.length).map Fin.succ).filter
          (fun idx : Fin (as.length + 1) => P ((a :: as).get idx))).length =
          ((List.finRange as.length).filter (fun idx => P (as.get idx))).length := by
        rw [List.filter_map, List.length_map]; rfl
      have hget0 : (a :: as).get ⟨0, Nat.zero_lt_succ _⟩ = a := rfl
      rw [hget0]
      cases hPa : P a
      · simp only [Bool.false_eq_true, ite_false]; exact hmap.trans ih
      · simp only [ite_true, List.length_cons]; exact congrArg (· + 1) (hmap.trans ih)
  exact h B (fun I => decide (I.birth ≤ b ∧ d ≤ I.death))

private lemma rankCount_le_of_iso {K : Type} (F : SimpleField K) {m : Nat}
    (B₁ B₂ : List (Interval m)) (Φ : VecPersIso (barcodePers F m B₁) (barcodePers F m B₂))
    (b d : Nat) (hbd : b ≤ d) (hd : d < m) :
    (spanIndices B₁ b d).length ≤ (spanIndices B₂ b d).length := by
  let k := d - b
  have hbk : b + k = d := Nat.add_sub_cancel' hbd
  have hbk_lt : b + k < m := hbk ▸ hd
  have hb_lt : b < m := Nat.lt_of_le_of_lt hbd hd
  let S₁ := spanIndices B₁ b d
  let S₂ := spanIndices B₂ b d
  have hS1_nd : S₁.Nodup := nodup_filter _ _ (List.nodup_finRange B₁.length)
  have hS2_nd : S₂.Nodup := nodup_filter _ _ (List.nodup_finRange B₂.length)
  -- Embed K^{S₁.length} into (barcodePers B₁)_b
  let emb : LinMap F S₁.length (activeBarIndices B₁ ⟨b, hb_lt⟩).length :=
    { toFun := fun u p =>
        match findPosFin S₁ ((activeBarIndices B₁ ⟨b, hb_lt⟩).get p) with
        | some s => u s
        | none => F.zero
      map_add := fun u v p => by
        dsimp only; split
        · rfl
        · exact (F.zero_add F.zero).symm
      map_smul := fun c u p => by
        dsimp only; split
        · rfl
        · exact (sf_mul_zero F c).symm }
  -- Project (barcodePers B₂)_d onto K^{S₂.length}
  let proj : LinMap F (activeBarIndices B₂ ⟨b + k, hbk_lt⟩).length S₂.length :=
    { toFun := fun v s =>
        match findPosFin (activeBarIndices B₂ ⟨b + k, hbk_lt⟩) (S₂.get s) with
        | some q => v q
        | none => F.zero
      map_add := fun u v s => by
        dsimp only; cases findPosFin (activeBarIndices B₂ ⟨b + k, hbk_lt⟩) (S₂.get s)
        · exact (F.zero_add F.zero).symm
        · rfl
      map_smul := fun c u s => by
        dsimp only; cases findPosFin (activeBarIndices B₂ ⟨b + k, hbk_lt⟩) (S₂.get s)
        · exact (sf_mul_zero F c).symm
        · rfl }
  let f : LinMap F S₁.length S₂.length :=
    linMap_comp proj (linMap_comp (Φ.iso ⟨b + k, hbk_lt⟩).toMap
      (linMap_comp (compTrans (barcodePers F m B₁) b k hbk_lt) emb))
  apply linMap_injective_le F S₁.length S₂.length f
  intro u v huv
  -- Show that on the image of compTrans B₂ b k, proj is injective!
  have hproj_inj : ∀ w₁ w₂ : Fin (activeBarIndices B₂ ⟨b, hb_lt⟩).length → K,
      proj.toFun ((compTrans (barcodePers F m B₂) b k hbk_lt).toFun w₁) =
        proj.toFun ((compTrans (barcodePers F m B₂) b k hbk_lt).toFun w₂) →
      (compTrans (barcodePers F m B₂) b k hbk_lt).toFun w₁ =
        (compTrans (barcodePers F m B₂) b k hbk_lt).toFun w₂ := by
    intro w₁ w₂ hp
    funext q
    rw [compTrans_barcodePers F B₂ b k hbk_lt w₁ q, compTrans_barcodePers F B₂ b k hbk_lt w₂ q]
    cases hf : findPosFin (activeBarIndices B₂ ⟨b, hb_lt⟩) ((activeBarIndices B₂ ⟨b + k, hbk_lt⟩).get q) with
    | none => rfl
    | some p2 =>
      -- Then idx = (activeBarIndices B₂ d).get q is active at both b and d, so idx ∈ S₂!
      let idx := (activeBarIndices B₂ ⟨b + k, hbk_lt⟩).get q
      have hmemS2 : idx ∈ S₂ := by
        have hget_p2 := findPosFin_some_eq _ _ p2 hf
        have hmem_b : idx ∈ activeBarIndices B₂ ⟨b, hb_lt⟩ := by
          dsimp only [idx]; rw [← hget_p2]; exact List.get_mem _ p2
        have hconb := (mem_activeBarIndices B₂ ⟨b, hb_lt⟩ idx).mp hmem_b
        have hcond := (mem_activeBarIndices B₂ ⟨b + k, hbk_lt⟩ idx).mp (List.get_mem _ q)
        unfold S₂ spanIndices
        rw [List.mem_filter]
        refine ⟨List.mem_finRange idx, ?_⟩
        unfold Interval.contains at hconb hcond
        simp only [decide_eq_true_eq] at hconb hcond ⊢
        exact ⟨hconb.1, hbk ▸ hcond.2⟩
      cases hs : findPosFin S₂ idx with
      | none => exact absurd hmemS2 ((findPosFin_none_iff _ _).mp hs)
      | some s =>
        have hps := congrFun hp s
        dsimp only [proj] at hps
        have hgetS := findPosFin_some_eq S₂ idx s hs
        have hfq : findPosFin (activeBarIndices B₂ ⟨b + k, hbk_lt⟩) (S₂.get s) = some q := by
          rw [hgetS]; exact findPosFin_get _ (activeBarIndices_nodup B₂ _) q
        rw [hfq] at hps; dsimp only at hps
        rw [compTrans_barcodePers F B₂ b k hbk_lt w₁ q, compTrans_barcodePers F B₂ b k hbk_lt w₂ q, hf] at hps
        exact hps
  -- Transport huv through vecPersIso_comm_compTrans
  have huv' : proj.toFun ((compTrans (barcodePers F m B₂) b k hbk_lt).toFun
        ((Φ.iso ⟨b, hb_lt⟩).toMap.toFun (emb.toFun u))) =
      proj.toFun ((compTrans (barcodePers F m B₂) b k hbk_lt).toFun
        ((Φ.iso ⟨b, hb_lt⟩).toMap.toFun (emb.toFun v))) := by
    rw [← vecPersIso_comm_compTrans Φ b k hbk_lt (emb.toFun u),
      ← vecPersIso_comm_compTrans Φ b k hbk_lt (emb.toFun v)]
    exact huv
  have hcomp_eq := hproj_inj _ _ huv'
  rw [← vecPersIso_comm_compTrans Φ b k hbk_lt (emb.toFun u),
    ← vecPersIso_comm_compTrans Φ b k hbk_lt (emb.toFun v)] at hcomp_eq
  have h1 := congrArg (Φ.iso ⟨b + k, hbk_lt⟩).invMap.toFun hcomp_eq
  rw [(Φ.iso ⟨b + k, hbk_lt⟩).left_inv, (Φ.iso ⟨b + k, hbk_lt⟩).left_inv] at h1
  -- Evaluate h1 at every s : Fin S₁.length
  funext s
  let idx := S₁.get s
  have hmemS1 := List.mem_filter.mp (List.get_mem S₁ s)
  have hbd_idx : (B₁.get idx).birth ≤ b ∧ d ≤ (B₁.get idx).death := of_decide_eq_true hmemS1.2
  have hmem_b : idx ∈ activeBarIndices B₁ ⟨b, hb_lt⟩ := by
    rw [mem_activeBarIndices]; unfold Interval.contains; simp only [decide_eq_true_eq]
    exact ⟨hbd_idx.1, Nat.le_trans hbd hbd_idx.2⟩
  have hmem_d : idx ∈ activeBarIndices B₁ ⟨b + k, hbk_lt⟩ := by
    rw [mem_activeBarIndices]; unfold Interval.contains; simp only [decide_eq_true_eq]
    exact ⟨Nat.le_trans hbd_idx.1 (hbk.symm ▸ hbd), hbk.symm ▸ hbd_idx.2⟩
  cases hq : findPosFin (activeBarIndices B₁ ⟨b + k, hbk_lt⟩) idx with
  | none => exact absurd hmem_d ((findPosFin_none_iff _ _).mp hq)
  | some q =>
    have hq_eq := congrFun h1 q
    rw [compTrans_barcodePers F B₁ b k hbk_lt, compTrans_barcodePers F B₁ b k hbk_lt] at hq_eq
    have hgetq := findPosFin_some_eq _ idx q hq
    rw [hgetq] at hq_eq
    cases hp : findPosFin (activeBarIndices B₁ ⟨b, hb_lt⟩) idx with
    | none => exact absurd hmem_b ((findPosFin_none_iff _ _).mp hp)
    | some p =>
      rw [hp] at hq_eq
      dsimp only [emb] at hq_eq
      rw [findPosFin_some_eq _ idx p hp, findPosFin_get S₁ hS1_nd s] at hq_eq
      exact hq_eq

/-- Inclusion-exclusion recovering `B.count I` from the rank counts `c(b, d)`. -/
private lemma list_count_inclusion_exclusion {m : Nat} (B : List (Interval m)) (I : Interval m) :
    let c := fun b d => (B.filter (fun J => decide (J.birth ≤ b ∧ d ≤ J.death))).length
    B.count I +
      (if 0 < I.birth then c (I.birth - 1) I.death else 0) +
      (if I.death + 1 < m then c I.birth (I.death + 1) else 0) =
    c I.birth I.death +
      (if 0 < I.birth ∧ I.death + 1 < m then c (I.birth - 1) (I.death + 1) else 0) := by
  induction B with
  | nil => simp
  | cons J Js ih =>
    dsimp only at ih ⊢
    have flen : ∀ (P : Interval m → Bool),
        ((J :: Js).filter P).length = (if P J then 1 else 0) + (Js.filter P).length := by
      intro P; rw [List.filter_cons]; cases P J <;> simp [Nat.add_comm]
    have hfl00 := flen (fun X => decide (X.birth ≤ I.birth ∧ I.death ≤ X.death))
    have hfl10 := flen (fun X => decide (X.birth ≤ I.birth - 1 ∧ I.death ≤ X.death))
    have hfl01 := flen (fun X => decide (X.birth ≤ I.birth ∧ I.death + 1 ≤ X.death))
    have hfl11 := flen (fun X => decide (X.birth ≤ I.birth - 1 ∧ I.death + 1 ≤ X.death))
    have hcnt : (J :: Js).count I = (if J = I then 1 else 0) + Js.count I := by
      rw [List.count_cons]
      by_cases hJI : J = I
      · subst hJI; simp [Nat.add_comm]
      · have hne : (J == I) = false := beq_false_of_ne hJI
        simp [hJI, hne]
    rw [hcnt, hfl00, hfl10, hfl01, hfl11]
    have hJeI : J = I ↔ J.birth = I.birth ∧ J.death = I.death := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨hb, hd⟩; cases J; cases I; congr
    have hJlt := J.hlt
    have hIlt := I.hlt
    have h1 : (if J = I then 1 else 0) +
        (if 0 < I.birth then (if decide (J.birth ≤ I.birth - 1 ∧ I.death ≤ J.death) = true then 1 else 0) else 0) +
        (if I.death + 1 < m then (if decide (J.birth ≤ I.birth ∧ I.death + 1 ≤ J.death) = true then 1 else 0) else 0) =
        (if decide (J.birth ≤ I.birth ∧ I.death ≤ J.death) = true then 1 else 0) +
        (if 0 < I.birth ∧ I.death + 1 < m then (if decide (J.birth ≤ I.birth - 1 ∧ I.death + 1 ≤ J.death) = true then 1 else 0) else 0) := by
      simp only [decide_eq_true_eq]
      by_cases hJI : J = I
      · subst hJI
        simp only [Nat.le_refl, and_true, Nat.not_succ_le_self, and_false, ite_true, ite_false, ite_self]
        by_cases hb : 0 < J.birth
        · have hlt : ¬ (J.birth ≤ J.birth - 1) := by omega
          simp only [hb, hlt, ite_true, ite_false]
        · simp only [hb, ite_false]
      · have hne : ¬ (J.birth = I.birth ∧ J.death = I.death) := fun h => hJI (hJeI.mpr h)
        by_cases hb : 0 < I.birth <;> by_cases hd : I.death + 1 < m <;>
          by_cases h1 : J.birth ≤ I.birth <;> by_cases h2 : I.death ≤ J.death <;>
          by_cases h3 : J.birth ≤ I.birth - 1 <;> by_cases h4 : I.death + 1 ≤ J.death <;>
          simp only [hJI, hb, hd, h1, h2, h3, h4, and_true, and_false, ite_true, ite_false] <;> omega
    by_cases hb : 0 < I.birth <;> by_cases hd : I.death + 1 < m <;>
      simp only [hb, hd, and_true, and_false, ite_true, ite_false] at ih h1 ⊢ <;>
      omega

/-- Part 1b: Barcode Uniqueness Theorem over any `SimpleField K` and any length `m`. -/
private theorem part1b_barcode_uniqueness {K : Type} (F : SimpleField K) (m : Nat)
    (B₁ B₂ : List (Interval m))
    (hiso : Nonempty (VecPersIso (barcodePers F m B₁) (barcodePers F m B₂))) :
    ∀ I : Interval m, B₁.count I = B₂.count I := by
  rcases hiso with ⟨Φ⟩
  have hc_eq : ∀ b d : Nat, b ≤ d → d < m →
      (B₁.filter (fun J => decide (J.birth ≤ b ∧ d ≤ J.death))).length =
        (B₂.filter (fun J => decide (J.birth ≤ b ∧ d ≤ J.death))).length := by
    intro b d hbd hd
    rw [← spanIndices_length, ← spanIndices_length]
    exact Nat.le_antisymm
      (rankCount_le_of_iso F B₁ B₂ Φ b d hbd hd)
      (rankCount_le_of_iso F B₂ B₁ (vecPersIso_symm Φ) b d hbd hd)
  intro I
  have hie1 := list_count_inclusion_exclusion B₁ I
  have hie2 := list_count_inclusion_exclusion B₂ I
  dsimp only at hie1 hie2
  have hleI := I.hle; have hltI := I.hlt
  have h00 := hc_eq I.birth I.death hleI hltI
  by_cases hb : 0 < I.birth <;> by_cases hd : I.death + 1 < m
  · have h10 := hc_eq (I.birth - 1) I.death (by omega) I.hlt
    have h01 := hc_eq I.birth (I.death + 1) (by omega) hd
    have h11 := hc_eq (I.birth - 1) (I.death + 1) (by omega) hd
    simp only [hb, hd, and_self, ite_true] at hie1 hie2
    omega
  · have h10 := hc_eq (I.birth - 1) I.death (by omega) I.hlt
    simp only [hb, hd, and_false, ite_true, ite_false] at hie1 hie2
    omega
  · have h01 := hc_eq I.birth (I.death + 1) (by omega) hd
    simp only [hb, hd, false_and, ite_true, ite_false] at hie1 hie2
    omega
  · simp only [hb, hd, and_self, ite_false] at hie1 hie2
    omega

/-! ### Section 5: Part 2 — Failure for Persistent Abelian Groups (`π_k, k ≥ 2` and Integral `H_k`) -/

private lemma abHom_map_zero {G H : Type} {sG : SimpleAbGroup G} {sH : SimpleAbGroup H}
    (f : AbHom sG sH) : f.toFun sG.zero = sH.zero := by
  have h1 : sH.add (f.toFun sG.zero) (f.toFun sG.zero) = f.toFun sG.zero := by
    rw [← f.map_add, sG.zero_add]
  have h2 := congrArg (sH.add (sH.neg (f.toFun sG.zero))) h1
  rw [← sH.add_assoc, sH.neg_add_cancel, sH.zero_add] at h2
  exact h2

private lemma abHom_map_neg {G H : Type} {sG : SimpleAbGroup G} {sH : SimpleAbGroup H}
    (f : AbHom sG sH) (x : G) : f.toFun (sG.neg x) = sH.neg (f.toFun x) := by
  have h1 : sH.add (f.toFun (sG.neg x)) (f.toFun x) = sH.zero := by
    rw [← f.map_add, sG.neg_add_cancel, abHom_map_zero]
  have h2 := congrArg (fun z => sH.add z (sH.neg (f.toFun x))) h1
  rw [sH.add_assoc, sH.add_comm (f.toFun x), sH.neg_add_cancel, sH.add_comm _ sH.zero,
    sH.zero_add, sH.zero_add] at h2
  exact h2

private def abNsMul {G : Type} (sG : SimpleAbGroup G) : Nat → G → G
  | 0, _ => sG.zero
  | n + 1, x => sG.add (abNsMul sG n x) x

private def abZMul {G : Type} (sG : SimpleAbGroup G) (k : Int) (x : G) : G :=
  match k with
  | Int.ofNat n => abNsMul sG n x
  | Int.negSucc n => sG.neg (abNsMul sG (n + 1) x)

private lemma abHom_map_nsMul {G H : Type} {sG : SimpleAbGroup G} {sH : SimpleAbGroup H}
    (f : AbHom sG sH) (n : Nat) (x : G) :
    f.toFun (abNsMul sG n x) = abNsMul sH n (f.toFun x) := by
  induction n with
  | zero => exact abHom_map_zero f
  | succ k ih =>
    show f.toFun (sG.add (abNsMul sG k x) x) = sH.add (abNsMul sH k (f.toFun x)) (f.toFun x)
    rw [f.map_add, ih]

private lemma abHom_map_zMul {G H : Type} {sG : SimpleAbGroup G} {sH : SimpleAbGroup H}
    (f : AbHom sG sH) (k : Int) (x : G) :
    f.toFun (abZMul sG k x) = abZMul sH k (f.toFun x) := by
  cases k with
  | ofNat n => exact abHom_map_nsMul f n x
  | negSucc n =>
    show f.toFun (sG.neg (abNsMul sG (n + 1) x)) = sH.neg (abNsMul sH (n + 1) (f.toFun x))
    rw [abHom_map_neg, abHom_map_nsMul]

private lemma abZMul_int (k x : Int) : abZMul intAbGroup k x = k * x := by
  have hnat : ∀ n : Nat, abNsMul intAbGroup n x = (n : Int) * x := by
    intro n
    induction n with
    | zero => exact (Int.zero_mul x).symm
    | succ r ih =>
      show abNsMul intAbGroup r x + x = ((r + 1 : Nat) : Int) * x
      rw [ih, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    show -(abNsMul intAbGroup (n + 1) x) = Int.negSucc n * x
    rw [hnat (n + 1)]
    change -(((n + 1 : Nat) : Int) * x) = -((n + 1 : Nat) : Int) * x
    rw [Int.neg_mul]

private lemma abPersIso_preserves_interval {m : Nat} {M N : AbPers m}
    (Φ : AbPersIso M N) (hN : IsIntervalAb N) : IsIntervalAb M := by
  rcases hN with ⟨I, htriv, hbij⟩
  refine ⟨I, ?_, ?_⟩
  · intro i hi x
    have h1 : (Φ.iso i).toHom.toFun x = (N.ab i).zero := htriv i hi _
    have h2 := congrArg (Φ.iso i).invHom.toFun h1
    rw [(Φ.iso i).left_inv, abHom_map_zero] at h2
    exact h2
  · intro i hi hb hd
    rcases hbij i hi hb hd with ⟨hinj, hsurj⟩
    constructor
    · intro x y hxy
      have h1 := congrArg (Φ.iso ⟨i + 1, hi⟩).toHom.toFun hxy
      rw [Φ.comm i hi x, Φ.comm i hi y] at h1
      have h2 := hinj _ _ h1
      have h3 := congrArg (Φ.iso ⟨i, Nat.lt_of_succ_lt hi⟩).invHom.toFun h2
      rw [(Φ.iso _).left_inv, (Φ.iso _).left_inv] at h3
      exact h3
    · intro y
      rcases hsurj ((Φ.iso ⟨i + 1, hi⟩).toHom.toFun y) with ⟨x', hx'⟩
      refine ⟨(Φ.iso ⟨i, Nat.lt_of_succ_lt hi⟩).invHom.toFun x', ?_⟩
      have h1 := Φ.comm i hi ((Φ.iso ⟨i, Nat.lt_of_succ_lt hi⟩).invHom.toFun x')
      rw [(Φ.iso _).right_inv, hx'] at h1
      have h2 := congrArg (Φ.iso ⟨i + 1, hi⟩).invHom.toFun h1
      rw [(Φ.iso _).left_inv, (Φ.iso _).left_inv] at h2
      exact h2

private def abPersIso_elimLeftTriv {m : Nat} {M P Q : AbPers m}
    (Φ : AbPersIso M (AbPers.directSum P Q)) (hP : P.isTrivial) : AbPersIso M Q where
  iso := fun i =>
    { toHom :=
        { toFun := fun x => ((Φ.iso i).toHom.toFun x).2
          map_add := fun a b => congrArg Prod.snd ((Φ.iso i).toHom.map_add a b) }
      invHom :=
        { toFun := fun q => (Φ.iso i).invHom.toFun ((P.ab i).zero, q)
          map_add := fun a b => by
            have h1 := (Φ.iso i).invHom.map_add ((P.ab i).zero, a) ((P.ab i).zero, b)
            change (Φ.iso i).invHom.toFun ((P.ab i).add (P.ab i).zero (P.ab i).zero, (Q.ab i).add a b) = _ at h1
            rw [(P.ab i).zero_add] at h1
            exact h1 }
      left_inv := fun a => by
        have hp : ((Φ.iso i).toHom.toFun a).1 = (P.ab i).zero := hP i _
        have hpair : ((P.ab i).zero, ((Φ.iso i).toHom.toFun a).2) = (Φ.iso i).toHom.toFun a :=
          Prod.ext hp.symm rfl
        dsimp only; rw [hpair, (Φ.iso i).left_inv]
      right_inv := fun b => congrArg Prod.snd ((Φ.iso i).right_inv ((P.ab i).zero, b)) }
  comm := fun i hi x => congrArg Prod.snd (Φ.comm i hi x)

private def abPersIso_elimRightTriv {m : Nat} {M P Q : AbPers m}
    (Φ : AbPersIso M (AbPers.directSum P Q)) (hQ : Q.isTrivial) : AbPersIso M P where
  iso := fun i =>
    { toHom :=
        { toFun := fun x => ((Φ.iso i).toHom.toFun x).1
          map_add := fun a b => congrArg Prod.fst ((Φ.iso i).toHom.map_add a b) }
      invHom :=
        { toFun := fun p => (Φ.iso i).invHom.toFun (p, (Q.ab i).zero)
          map_add := fun a b => by
            have h1 := (Φ.iso i).invHom.map_add (a, (Q.ab i).zero) (b, (Q.ab i).zero)
            change (Φ.iso i).invHom.toFun ((P.ab i).add a b, (Q.ab i).add (Q.ab i).zero (Q.ab i).zero) = _ at h1
            rw [(Q.ab i).zero_add] at h1
            exact h1 }
      left_inv := fun a => by
        have hq : ((Φ.iso i).toHom.toFun a).2 = (Q.ab i).zero := hQ i _
        have hpair : (((Φ.iso i).toHom.toFun a).1, (Q.ab i).zero) = (Φ.iso i).toHom.toFun a :=
          Prod.ext rfl hq.symm
        dsimp only; rw [hpair, (Φ.iso i).left_inv]
      right_inv := fun b => congrArg Prod.fst ((Φ.iso i).right_inv (b, (Q.ab i).zero)) }
  comm := fun i hi x => congrArg Prod.fst (Φ.comm i hi x)

/-- Any indecomposable non-interval abelian persistence module cannot be isomorphic to any finite
direct sum of interval modules. -/
private theorem no_interval_decomp_of_indec {m : Nat} (M : AbPers m)
    (hindec : IsIndecomposableAb M) (hnot : ¬ IsIntervalAb M) :
    ∀ L : List (AbPers m), (∀ N ∈ L, IsIntervalAb N) →
      ¬ Nonempty (AbPersIso M (AbPers.directSumList L)) := by
  intro L
  induction L with
  | nil =>
    intro _ ⟨Φ⟩
    apply hindec.1
    intro i x
    have h1 : (Φ.iso i).toHom.toFun x = ((AbPers.directSumList []).ab i).zero := rfl
    have h2 := congrArg (Φ.iso i).invHom.toFun h1
    rw [(Φ.iso i).left_inv, abHom_map_zero] at h2
    exact h2
  | cons N Ns ih =>
    intro hall ⟨Φ⟩
    rcases hindec.2 N (AbPers.directSumList Ns) ⟨Φ⟩ with hNtriv | hNstriv
    · exact ih (fun K hK => hall K (List.mem_cons_of_mem N hK)) ⟨abPersIso_elimLeftTriv Φ hNtriv⟩
    · exact hnot (abPersIso_preserves_interval (abPersIso_elimRightTriv Φ hNstriv)
        (hall N (List.mem_cons_self ..)))

/-- `ℤ` is indecomposable as an abelian group. -/
private lemma int_indecomposable {P Q : Type} (sP : SimpleAbGroup P) (sQ : SimpleAbGroup Q)
    (e : AbIso intAbGroup (prodAbGroup sP sQ)) :
    IsTrivialAb sP ∨ IsTrivialAb sQ := by
  apply Classical.byContradiction; intro h
  have hP : ∃ a : P, a ≠ sP.zero := by
    apply Classical.byContradiction; intro hnone
    apply h; left; intro a
    apply Classical.byContradiction; intro hne; exact hnone ⟨a, hne⟩
  have hQ : ∃ b : Q, b ≠ sQ.zero := by
    apply Classical.byContradiction; intro hnone
    apply h; right; intro b
    apply Classical.byContradiction; intro hne; exact hnone ⟨b, hne⟩
  rcases hP with ⟨a, ha⟩
  rcases hQ with ⟨b, hb⟩
  let u : Int := e.invHom.toFun (a, sQ.zero)
  let v : Int := e.invHom.toFun (sP.zero, b)
  have hu : u ≠ 0 := by
    intro hu0
    have h1 := congrArg e.toHom.toFun hu0
    change e.toHom.toFun (e.invHom.toFun (a, sQ.zero)) = e.toHom.toFun intAbGroup.zero at h1
    rw [e.right_inv, abHom_map_zero] at h1
    exact ha (congrArg Prod.fst h1)
  have hv : v ≠ 0 := by
    intro hv0
    have h1 := congrArg e.toHom.toFun hv0
    change e.toHom.toFun (e.invHom.toFun (sP.zero, b)) = e.toHom.toFun intAbGroup.zero at h1
    rw [e.right_inv, abHom_map_zero] at h1
    exact hb (congrArg Prod.snd h1)
  have hcomm : abZMul intAbGroup v u = abZMul intAbGroup u v := by
    rw [abZMul_int, abZMul_int, Int.mul_comm]
  have h1 := congrArg e.toHom.toFun hcomm
  rw [abHom_map_zMul, abHom_map_zMul, e.right_inv, e.right_inv] at h1
  have hprod_zmul : ∀ (k : Int) (x : P) (y : Q),
      abZMul (prodAbGroup sP sQ) k (x, y) = (abZMul sP k x, abZMul sQ k y) := by
    intro k x y
    have hnat : ∀ n : Nat, abNsMul (prodAbGroup sP sQ) n (x, y) = (abNsMul sP n x, abNsMul sQ n y) := by
      intro n
      induction n with
      | zero => rfl
      | succ r ih =>
        change (sP.add (abNsMul (prodAbGroup sP sQ) r (x, y)).1 x,
          sQ.add (abNsMul (prodAbGroup sP sQ) r (x, y)).2 y) = _
        rw [ih]; rfl
    cases k with
    | ofNat n => exact hnat n
    | negSucc n =>
      show ((prodAbGroup sP sQ).neg (abNsMul (prodAbGroup sP sQ) (n + 1) (x, y))) = _
      rw [hnat (n + 1)]; rfl
  have hzmul_zero : ∀ {G : Type} (sG : SimpleAbGroup G) (k : Int), abZMul sG k sG.zero = sG.zero := by
    intro G sG k
    have hnat : ∀ n : Nat, abNsMul sG n sG.zero = sG.zero := by
      intro n
      induction n with
      | zero => rfl
      | succ r ih => show sG.add (abNsMul sG r sG.zero) sG.zero = sG.zero; rw [ih, sG.zero_add]
    have hneg0 : sG.neg sG.zero = sG.zero := by
      have h0 := sG.neg_add_cancel sG.zero
      rw [sG.add_comm, sG.zero_add] at h0; exact h0
    cases k with
    | ofNat n => exact hnat n
    | negSucc n => show sG.neg (abNsMul sG (n + 1) sG.zero) = sG.zero; rw [hnat (n + 1), hneg0]
  rw [hprod_zmul, hprod_zmul, hzmul_zero sQ v, hzmul_zero sP u] at h1
  have hva0 : abZMul sP v a = sP.zero := congrArg Prod.fst h1
  have h2 : abZMul intAbGroup v u = 0 := by
    have h3 := congrArg e.invHom.toFun (show e.toHom.toFun (abZMul intAbGroup v u) = (prodAbGroup sP sQ).zero by
      rw [abHom_map_zMul, e.right_inv, hprod_zmul, hva0, hzmul_zero sQ v]; rfl)
    rw [e.left_inv, abHom_map_zero] at h3
    exact h3
  rw [abZMul_int] at h2
  rcases Int.mul_eq_zero.mp h2 with hv0 | hu0
  · exact hv hv0
  · exact hu hu0

/-- Part 2a: For every `p ≥ 2`, `ℤ --(×p)--> ℤ` is indecomposable, non-interval, and admits no
finite barcode decomposition. -/
private theorem part2a_mulNatPers (p : Nat) (hp : 2 ≤ p) :
    IsIndecomposableAb (mulNatPers p) ∧
    ¬ IsIntervalAb (mulNatPers p) ∧
    ∀ L : List (AbPers 2), (∀ M ∈ L, IsIntervalAb M) →
      ¬ Nonempty (AbPersIso (mulNatPers p) (AbPers.directSumList L)) := by
  have hindec : IsIndecomposableAb (mulNatPers p) := by
    refine ⟨?_, ?_⟩
    · intro htriv
      have h1 : (1 : Int) = 0 := htriv ⟨0, by decide⟩ (1 : Int)
      omega
    · intro P Q ⟨Φ⟩
      have h0 := int_indecomposable (P.ab ⟨0, by decide⟩) (Q.ab ⟨0, by decide⟩) (Φ.iso ⟨0, by decide⟩)
      have h1 := int_indecomposable (P.ab ⟨1, by decide⟩) (Q.ab ⟨1, by decide⟩) (Φ.iso ⟨1, by decide⟩)
      rcases h0 with hP0 | hQ0 <;> rcases h1 with hP1 | hQ1
      · left; intro i; rcases i with ⟨_ | _ | _, hi⟩; exact hP0; exact hP1; omega
      · exfalso
        have hcomm := Φ.comm 0 (by decide) (1 : Int)
        have hzero : ((AbPers.directSum P Q).trans 0 (by decide)).toFun
            ((Φ.iso ⟨0, by decide⟩).toHom.toFun (1 : Int)) = ((AbPers.directSum P Q).ab ⟨1, by decide⟩).zero := by
          apply Prod.ext
          · show (P.trans 0 (by decide)).toFun ((Φ.iso ⟨0, by decide⟩).toHom.toFun (show (mulNatPers p).carrier ⟨0, by decide⟩ from (1 : Int))).1 = _
            rw [hP0 ((Φ.iso ⟨0, by decide⟩).toHom.toFun (show (mulNatPers p).carrier ⟨0, by decide⟩ from (1 : Int))).1, abHom_map_zero]; rfl
          · exact hQ1 _
        rw [hzero] at hcomm
        have hinv := congrArg (Φ.iso ⟨1, by decide⟩).invHom.toFun hcomm
        rw [(Φ.iso ⟨1, by decide⟩).left_inv, abHom_map_zero] at hinv
        change (p : Int) * 1 = 0 at hinv
        omega
      · exfalso
        have hcomm := Φ.comm 0 (by decide) (1 : Int)
        have hzero : ((AbPers.directSum P Q).trans 0 (by decide)).toFun
            ((Φ.iso ⟨0, by decide⟩).toHom.toFun (1 : Int)) = ((AbPers.directSum P Q).ab ⟨1, by decide⟩).zero := by
          apply Prod.ext
          · exact hP1 _
          · show (Q.trans 0 (by decide)).toFun ((Φ.iso ⟨0, by decide⟩).toHom.toFun (show (mulNatPers p).carrier ⟨0, by decide⟩ from (1 : Int))).2 = _
            rw [hQ0 ((Φ.iso ⟨0, by decide⟩).toHom.toFun (show (mulNatPers p).carrier ⟨0, by decide⟩ from (1 : Int))).2, abHom_map_zero]; rfl
        rw [hzero] at hcomm
        have hinv := congrArg (Φ.iso ⟨1, by decide⟩).invHom.toFun hcomm
        rw [(Φ.iso ⟨1, by decide⟩).left_inv, abHom_map_zero] at hinv
        change (p : Int) * 1 = 0 at hinv
        omega
      · right; intro i; rcases i with ⟨_ | _ | _, hi⟩; exact hQ0; exact hQ1; omega
  have hnot : ¬ IsIntervalAb (mulNatPers p) := by
    rintro ⟨I, htriv, hbij⟩
    have hb0 : I.birth = 0 := by
      apply Classical.byContradiction; intro hne
      have hcon : I.contains ⟨0, by decide⟩ = false := by
        unfold Interval.contains; simp; omega
      have h1 : (1 : Int) = 0 := htriv ⟨0, by decide⟩ hcon (1 : Int)
      omega
    have hd1 : I.death = 1 := by
      apply Classical.byContradiction; intro hne
      have hcon : I.contains ⟨1, by decide⟩ = false := by
        unfold Interval.contains; have := I.hlt; simp; omega
      have h1 : (1 : Int) = 0 := htriv ⟨1, by decide⟩ hcon (1 : Int)
      omega
    rcases (hbij 0 (by decide) (by omega) (by omega)).2 (show (mulNatPers p).carrier ⟨1, by decide⟩ from (1 : Int)) with ⟨x, hx⟩
    let x' : Int := x
    change (p : Int) * x' = 1 at hx
    have hge2 : (2 : Int) ≤ (p : Int) := by omega
    by_cases hx0 : x' = 0
    · rw [hx0, Int.mul_zero] at hx; omega
    · by_cases hxpos : 0 < x'
      · have h2 : (2 : Int) * 1 ≤ (p : Int) * x' := Int.mul_le_mul hge2 hxpos (by omega) (by omega)
        omega
      · have h2 : (p : Int) * x' ≤ (2 : Int) * (-1) := by
          have hxneg : x' ≤ -1 := by omega
          have h3 : (p : Int) * (-x') ≥ (2 : Int) * 1 := Int.mul_le_mul hge2 (by omega) (by omega) (by omega)
          rw [Int.mul_neg] at h3; omega
        omega
  exact ⟨hindec, hnot, no_interval_decomp_of_indec (mulNatPers p) hindec hnot⟩

/-- `ℤ/4ℤ` is indecomposable as an abelian group. -/
private lemma zmod4_indecomposable {P Q : Type} (sP : SimpleAbGroup P) (sQ : SimpleAbGroup Q)
    (e : AbIso (zmodAbGroup 4 (by decide)) (prodAbGroup sP sQ)) :
    IsTrivialAb sP ∨ IsTrivialAb sQ := by
  apply Classical.byContradiction; intro h
  have hP : ∃ a : P, a ≠ sP.zero := by
    apply Classical.byContradiction; intro hnone; apply h; left; intro a; apply Classical.byContradiction; intro hne; exact hnone ⟨a, hne⟩
  have hQ : ∃ b : Q, b ≠ sQ.zero := by
    apply Classical.byContradiction; intro hnone; apply h; right; intro b; apply Classical.byContradiction; intro hne; exact hnone ⟨b, hne⟩
  rcases hP with ⟨a, ha⟩
  rcases hQ with ⟨b, hb⟩
  let u : Fin 4 := e.invHom.toFun (a, sQ.zero)
  let v : Fin 4 := e.invHom.toFun (sP.zero, b)
  have hu : u ≠ ⟨0, by decide⟩ := by
    intro hu0
    have h1 := congrArg e.toHom.toFun hu0
    change e.toHom.toFun (e.invHom.toFun (a, sQ.zero)) = e.toHom.toFun (zmodAbGroup 4 (by decide)).zero at h1
    rw [e.right_inv, abHom_map_zero] at h1
    exact ha (congrArg Prod.fst h1)
  have hv : v ≠ ⟨0, by decide⟩ := by
    intro hv0
    have h1 := congrArg e.toHom.toFun hv0
    change e.toHom.toFun (e.invHom.toFun (sP.zero, b)) = e.toHom.toFun (zmodAbGroup 4 (by decide)).zero at h1
    rw [e.right_inv, abHom_map_zero] at h1
    exact hb (congrArg Prod.snd h1)
  -- For any two nonzero elements u, v ∈ Fin 4, either u = v, or v = 2u, or v = 3u, or u = 2v
  have hrel_all : ∀ a b : Fin 4, a ≠ ⟨0, by decide⟩ → b ≠ ⟨0, by decide⟩ →
      a = b ∨ abNsMul (zmodAbGroup 4 (by decide)) 2 a = b ∨
      abNsMul (zmodAbGroup 4 (by decide)) 3 a = b ∨
      abNsMul (zmodAbGroup 4 (by decide)) 2 b = a := by decide
  have hrel := hrel_all u v hu hv
  have hprod_ns : ∀ (n : Nat) (x : P) (y : Q),
      abNsMul (prodAbGroup sP sQ) n (x, y) = (abNsMul sP n x, abNsMul sQ n y) := by
    intro n x y
    induction n with
    | zero => rfl
    | succ r ih =>
      change (sP.add (abNsMul (prodAbGroup sP sQ) r (x, y)).1 x,
        sQ.add (abNsMul (prodAbGroup sP sQ) r (x, y)).2 y) = _
      rw [ih]; rfl
  have hns_zero : ∀ {G : Type} (sG : SimpleAbGroup G) (n : Nat), abNsMul sG n sG.zero = sG.zero := by
    intro G sG n
    induction n with
    | zero => rfl
    | succ r ih => show sG.add (abNsMul sG r sG.zero) sG.zero = sG.zero; rw [ih, sG.zero_add]
  rcases hrel with heq | h2u | h3u | h2v
  · have h1 := congrArg e.toHom.toFun heq
    rw [e.right_inv, e.right_inv] at h1
    exact ha (congrArg Prod.fst h1)
  · have h1 := congrArg e.toHom.toFun h2u
    rw [abHom_map_nsMul, e.right_inv, e.right_inv, hprod_ns, hns_zero sQ 2] at h1
    exact hb (congrArg Prod.snd h1).symm
  · have h1 := congrArg e.toHom.toFun h3u
    rw [abHom_map_nsMul, e.right_inv, e.right_inv, hprod_ns, hns_zero sQ 3] at h1
    exact hb (congrArg Prod.snd h1).symm
  · have h1 := congrArg e.toHom.toFun h2v
    rw [abHom_map_nsMul, e.right_inv, e.right_inv, hprod_ns, hns_zero sP 2] at h1
    exact ha (congrArg Prod.fst h1).symm

/-- Part 2b: The finite abelian persistence module `ℤ/2ℤ --(×2)--> ℤ/4ℤ` is indecomposable,
non-interval, and admits no finite barcode decomposition. -/
private theorem part2b_z2ToZ4Pers :
    IsIndecomposableAb z2ToZ4Pers ∧
    ¬ IsIntervalAb z2ToZ4Pers ∧
    ∀ L : List (AbPers 2), (∀ M ∈ L, IsIntervalAb M) →
      ¬ Nonempty (AbPersIso z2ToZ4Pers (AbPers.directSumList L)) := by
  have hindec : IsIndecomposableAb z2ToZ4Pers := by
    refine ⟨?_, ?_⟩
    · intro htriv
      have h1 : (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ :=
        htriv ⟨0, Nat.zero_lt_two⟩ (⟨1, by decide⟩ : Fin 2)
      cases h1
    · intro P Q ⟨Φ⟩
      have h1 := zmod4_indecomposable (P.ab ⟨1, by decide⟩) (Q.ab ⟨1, by decide⟩) (Φ.iso ⟨1, by decide⟩)
      have hinj0 : ∀ x : z2ToZ4Pers.carrier ⟨0, by decide⟩,
          (z2ToZ4Pers.trans 0 (by decide)).toFun x = (z2ToZ4Pers.ab ⟨1, by decide⟩).zero →
          x = (z2ToZ4Pers.ab ⟨0, by decide⟩).zero := by
        intro x hx
        rcases x with ⟨x', hx'⟩
        have hv : (2 * x') % 4 = 0 := congrArg Fin.val hx
        rcases (show x' = 0 ∨ x' = 1 by omega) with rfl | rfl
        · rfl
        · cases hv
      rcases h1 with hP1 | hQ1
      · left
        intro i
        rcases i with ⟨_ | _ | _, hi⟩
        · intro p
          let x : z2ToZ4Pers.carrier ⟨0, hi⟩ := (Φ.iso ⟨0, hi⟩).invHom.toFun (p, (Q.ab ⟨0, hi⟩).zero)
          have hri : (Φ.iso ⟨0, Nat.lt_of_succ_lt (by decide : 0 + 1 < 2)⟩).toHom.toFun x =
              (p, (Q.ab ⟨0, hi⟩).zero) := (Φ.iso ⟨0, hi⟩).right_inv (p, (Q.ab ⟨0, hi⟩).zero)
          have hcomm := Φ.comm 0 (by decide) x
          rw [hri] at hcomm
          have h0 : ((AbPers.directSum P Q).trans 0 (by decide)).toFun (p, (Q.ab ⟨0, hi⟩).zero) =
              ((AbPers.directSum P Q).ab ⟨1, by decide⟩).zero :=
            Prod.ext (hP1 _) (abHom_map_zero (Q.trans 0 (by decide)))
          rw [h0] at hcomm
          have hinv := congrArg (Φ.iso ⟨1, by decide⟩).invHom.toFun hcomm
          rw [(Φ.iso _).left_inv, abHom_map_zero] at hinv
          have hx0 : x = (z2ToZ4Pers.ab ⟨0, hi⟩).zero := hinj0 x hinv
          have h2 := congrArg (Φ.iso ⟨0, hi⟩).toHom.toFun hx0
          rw [hri, abHom_map_zero] at h2
          exact congrArg Prod.fst h2
        · exact hP1
        · omega
      · right
        intro i
        rcases i with ⟨_ | _ | _, hi⟩
        · intro q
          let x : z2ToZ4Pers.carrier ⟨0, hi⟩ := (Φ.iso ⟨0, hi⟩).invHom.toFun ((P.ab ⟨0, hi⟩).zero, q)
          have hri : (Φ.iso ⟨0, Nat.lt_of_succ_lt (by decide : 0 + 1 < 2)⟩).toHom.toFun x =
              ((P.ab ⟨0, hi⟩).zero, q) := (Φ.iso ⟨0, hi⟩).right_inv ((P.ab ⟨0, hi⟩).zero, q)
          have hcomm := Φ.comm 0 (by decide) x
          rw [hri] at hcomm
          have h0 : ((AbPers.directSum P Q).trans 0 (by decide)).toFun ((P.ab ⟨0, hi⟩).zero, q) =
              ((AbPers.directSum P Q).ab ⟨1, by decide⟩).zero :=
            Prod.ext (abHom_map_zero (P.trans 0 (by decide))) (hQ1 _)
          rw [h0] at hcomm
          have hinv := congrArg (Φ.iso ⟨1, by decide⟩).invHom.toFun hcomm
          rw [(Φ.iso _).left_inv, abHom_map_zero] at hinv
          have hx0 : x = (z2ToZ4Pers.ab ⟨0, hi⟩).zero := hinj0 x hinv
          have h2 := congrArg (Φ.iso ⟨0, hi⟩).toHom.toFun hx0
          rw [hri, abHom_map_zero] at h2
          exact congrArg Prod.snd h2
        · exact hQ1
        · omega
  have hnot : ¬ IsIntervalAb z2ToZ4Pers := by
    rintro ⟨I, htriv, hbij⟩
    have hb0 : I.birth = 0 := by
      apply Classical.byContradiction; intro hne
      have hcon : I.contains ⟨0, by decide⟩ = false := by unfold Interval.contains; simp; omega
      have h1 : (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ :=
        htriv ⟨0, Nat.zero_lt_two⟩ hcon (⟨1, by decide⟩ : Fin 2)
      cases h1
    have hd1 : I.death = 1 := by
      apply Classical.byContradiction; intro hne
      have hcon : I.contains ⟨1, by decide⟩ = false := by
        unfold Interval.contains; have := I.hlt; simp; omega
      have h1 : (⟨1, by decide⟩ : Fin 4) = ⟨0, by decide⟩ :=
        htriv ⟨1, Nat.one_lt_two⟩ hcon (⟨1, by decide⟩ : Fin 4)
      cases h1
    rcases (hbij 0 (by decide) (by omega) (by omega)).2 ⟨1, by decide⟩ with ⟨x, hx⟩
    have hv : (2 * x.val) % 4 = 1 := congrArg Fin.val hx
    omega
  exact ⟨hindec, hnot, no_interval_decomp_of_indec z2ToZ4Pers hindec hnot⟩

/-! ### Section 6: Part 3 (Rationalization Recovery) & Part 4 (Non-Abelian `π_1` Obstruction) -/

/-- Part 3: Rationalizing `ℤ --(×p)--> ℤ` to `ℚ --(×p)--> ℚ` recovers the single interval bar
`I_{[0, 1]}(ℚ)`. -/
private theorem part3_rationalization_recovery (p : Nat) (hp : 2 ≤ p) :
    Nonempty (VecPersIso (ratMulNatPers p)
      (barcodePers ratField 2 [⟨0, 1, Nat.zero_le 1, by decide⟩])) := by
  have hp_ne : (p : Rat) ≠ 0 := by
    intro h
    have h0 : p = 0 := by
      have hnum : ((p : Rat)).num = 0 := congrArg Rat.num h
      change (p : Int) = 0 at hnum
      omega
    omega
  let B : List (Interval 2) := [⟨0, 1, Nat.zero_le 1, by decide⟩]
  have hlen : ∀ i : Fin 2, (activeBarIndices B i).length = 1 := by
    intro i; rcases i with ⟨_ | _ | _, hi⟩; rfl; rfl; omega
  let iso0 : LinIso ratField 1 (activeBarIndices B ⟨0, by decide⟩).length :=
    { toMap :=
        { toFun := fun u _ => u ⟨0, Nat.zero_lt_one⟩
          map_add := fun _ _ _ => rfl
          map_smul := fun _ _ _ => rfl }
      invMap :=
        { toFun := fun v _ => v ⟨0, by rw [hlen]; exact Nat.zero_lt_one⟩
          map_add := fun _ _ _ => rfl
          map_smul := fun _ _ _ => rfl }
      left_inv := fun u => funext fun i => by
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hi; rfl
      right_inv := fun v => funext fun q => by
        have hq : q = ⟨0, by rw [hlen]; exact Nat.zero_lt_one⟩ :=
          Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq q.isLt (hlen ⟨0, by decide⟩)))
        subst hq; rfl }
  let iso1 : LinIso ratField 1 (activeBarIndices B ⟨1, by decide⟩).length :=
    { toMap :=
        { toFun := fun u _ => (p : Rat)⁻¹ * u ⟨0, Nat.zero_lt_one⟩
          map_add := fun u v _ => Rat.mul_add _ _ _
          map_smul := fun c u _ => by
            show (p : Rat)⁻¹ * (c * u ⟨0, Nat.zero_lt_one⟩) = c * ((p : Rat)⁻¹ * u ⟨0, Nat.zero_lt_one⟩)
            rw [← Rat.mul_assoc, Rat.mul_comm (p : Rat)⁻¹ c, Rat.mul_assoc] }
      invMap :=
        { toFun := fun v _ => (p : Rat) * v ⟨0, by rw [hlen]; exact Nat.zero_lt_one⟩
          map_add := fun u v _ => Rat.mul_add _ _ _
          map_smul := fun c u _ => by
            show (p : Rat) * (c * u ⟨0, Nat.zero_lt_one⟩) = c * ((p : Rat) * u ⟨0, Nat.zero_lt_one⟩)
            rw [← Rat.mul_assoc, Rat.mul_comm (p : Rat) c, Rat.mul_assoc] }
      left_inv := fun u => funext fun i => by
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hi
        show (p : Rat) * ((p : Rat)⁻¹ * u ⟨0, Nat.zero_lt_one⟩) = u ⟨0, Nat.zero_lt_one⟩
        rw [← Rat.mul_assoc, Rat.mul_inv_cancel (p : Rat) hp_ne, Rat.one_mul]
      right_inv := fun v => funext fun q => by
        have hq : q = ⟨0, by rw [hlen]; exact Nat.zero_lt_one⟩ :=
          Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq q.isLt (hlen ⟨1, by decide⟩)))
        subst hq
        show (p : Rat)⁻¹ * ((p : Rat) * v ⟨0, _⟩) = v ⟨0, _⟩
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel (p : Rat) hp_ne, Rat.one_mul] }
  refine ⟨{
    iso := fun i =>
      match i with
      | ⟨0, _⟩ => iso0
      | ⟨1, _⟩ => iso1
    comm := fun i hi u => funext fun q => by
      cases i with
      | zero =>
        dsimp only [iso0, iso1, ratMulNatPers, barcodePers]
        have hq : q = ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (hlen ⟨1, by decide⟩).symm⟩ :=
          Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq q.isLt (hlen ⟨1, by decide⟩)))
        subst hq
        show (p : Rat)⁻¹ * ((p : Rat) * u ⟨0, Nat.zero_lt_one⟩) = u ⟨0, Nat.zero_lt_one⟩
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel (p : Rat) hp_ne, Rat.one_mul]
      | succ _ => omega }⟩

private lemma grpHom_map_one {G H : Type} {sG : SimpleGroup G} {sH : SimpleGroup H}
    (f : GrpHom sG sH) : f.toFun sG.one = sH.one := by
  have h1 : sH.mul (f.toFun sG.one) (f.toFun sG.one) = f.toFun sG.one := by
    rw [← f.map_mul, sG.one_mul]
  have h2 := congrArg (sH.mul (sH.inv (f.toFun sG.one))) h1
  rw [← sH.mul_assoc, sH.inv_mul_cancel, sH.one_mul] at h2
  exact h2

/-- Part 4: Non-abelian obstruction for `π_1` (`C_2 ↪ S_3`). -/
private theorem part4_nonabelian_pi1_obstruction :
    (∃ a b : S3, s3Group.mul a b ≠ s3Group.mul b a) ∧
    IsIndecomposableGrp c2ToS3Pers ∧
    ¬ IsIntervalGrp c2ToS3Pers := by
  refine ⟨⟨⟨.r1, false⟩, ⟨.r0, true⟩, by decide⟩, ?_, ?_⟩
  · -- Indecomposability of C_2 ↪ S_3
    refine ⟨?_, ?_⟩
    · intro htriv
      have h1 : true = false := htriv ⟨0, Nat.zero_lt_two⟩ true
      cases h1
    · intro P Q ⟨Φ⟩
      -- First prove S_3 is indecomposable as P_1 × Q_1
      have hS3_indec : IsTrivialGrp (P.grp ⟨1, by decide⟩) ∨ IsTrivialGrp (Q.grp ⟨1, by decide⟩) := by
        apply Classical.byContradiction; intro h
        have hP : ∃ a : P.carrier ⟨1, by decide⟩, a ≠ (P.grp ⟨1, by decide⟩).one := by
          apply Classical.byContradiction; intro hnone; apply h; left; intro a; apply Classical.byContradiction; intro hne; exact hnone ⟨a, hne⟩
        have hQ : ∃ b : Q.carrier ⟨1, by decide⟩, b ≠ (Q.grp ⟨1, by decide⟩).one := by
          apply Classical.byContradiction; intro hnone; apply h; right; intro b; apply Classical.byContradiction; intro hne; exact hnone ⟨b, hne⟩
        rcases hP with ⟨a, ha⟩
        rcases hQ with ⟨b, hb⟩
        let e : GrpIso s3Group (prodGroup (P.grp ⟨1, by decide⟩) (Q.grp ⟨1, by decide⟩)) := Φ.iso ⟨1, by decide⟩
        let u : S3 := e.invHom.toFun (a, (Q.grp ⟨1, by decide⟩).one)
        let v : S3 := e.invHom.toFun ((P.grp ⟨1, by decide⟩).one, b)
        have hu : u ≠ s3Group.one := by
          intro hu1
          have h1 := congrArg e.toHom.toFun hu1
          change e.toHom.toFun (e.invHom.toFun (a, (Q.grp ⟨1, by decide⟩).one)) = e.toHom.toFun s3Group.one at h1
          rw [e.right_inv, grpHom_map_one] at h1
          exact ha (congrArg Prod.fst h1)
        have hv : v ≠ s3Group.one := by
          intro hv1
          have h1 := congrArg e.toHom.toFun hv1
          change e.toHom.toFun (e.invHom.toFun ((P.grp ⟨1, by decide⟩).one, b)) = e.toHom.toFun s3Group.one at h1
          rw [e.right_inv, grpHom_map_one] at h1
          exact hb (congrArg Prod.snd h1)
        have hcomm : s3Group.mul u v = s3Group.mul v u := by
          have h1 : e.toHom.toFun (s3Group.mul u v) = e.toHom.toFun (s3Group.mul v u) := by
            rw [e.toHom.map_mul, e.toHom.map_mul]
            dsimp only [u, v]
            rw [e.right_inv, e.right_inv]
            apply Prod.ext
            · show (P.grp ⟨1, by decide⟩).mul a (P.grp ⟨1, by decide⟩).one =
                (P.grp ⟨1, by decide⟩).mul (P.grp ⟨1, by decide⟩).one a
              rw [(P.grp _).mul_one, (P.grp _).one_mul]
            · show (Q.grp ⟨1, by decide⟩).mul (Q.grp ⟨1, by decide⟩).one b =
                (Q.grp ⟨1, by decide⟩).mul b (Q.grp ⟨1, by decide⟩).one
              rw [(Q.grp _).one_mul, (Q.grp _).mul_one]
          have h2 := congrArg e.invHom.toFun h1
          rw [e.left_inv, e.left_inv] at h2
          exact h2
        -- In S_3, any two nontrivial commuting elements satisfy u = v ∨ u * u = v
        have hrel : u = v ∨ s3Group.mul u u = v := by
          rcases u with ⟨ru, su⟩; rcases v with ⟨rv, sv⟩
          cases ru <;> cases su <;> cases rv <;> cases sv <;> first | exact absurd rfl hu | exact absurd rfl hv | (left; rfl) | (right; rfl) | cases hcomm
        rcases hrel with heq | hsq
        · have h1 := congrArg e.toHom.toFun heq
          dsimp only [u, v] at h1
          rw [e.right_inv, e.right_inv] at h1
          exact ha (congrArg Prod.fst h1)
        · have h1 := congrArg e.toHom.toFun hsq
          rw [e.toHom.map_mul] at h1
          dsimp only [u, v] at h1
          rw [e.right_inv, e.right_inv] at h1
          have h2 : (Q.grp ⟨1, by decide⟩).mul (Q.grp ⟨1, by decide⟩).one (Q.grp ⟨1, by decide⟩).one = b :=
            congrArg Prod.snd h1
          rw [(Q.grp _).one_mul] at h2
          exact hb h2.symm
      -- Since C_2 ↪ S_3 is injective, whichever of P_1, Q_1 is trivial forces P_0 or Q_0 trivial
      have hinj0 : ∀ b : c2ToS3Pers.carrier ⟨0, by decide⟩,
          (c2ToS3Pers.trans 0 (by decide)).toFun b = (c2ToS3Pers.grp ⟨1, by decide⟩).one →
          b = (c2ToS3Pers.grp ⟨0, by decide⟩).one := by
        intro b hb; cases b; rfl; cases hb
      rcases hS3_indec with hP1 | hQ1
      · left
        intro i; rcases i with ⟨_ | _ | _, hi⟩
        · intro p
          let x : c2ToS3Pers.carrier ⟨0, hi⟩ := (Φ.iso ⟨0, hi⟩).invHom.toFun (p, (Q.grp ⟨0, hi⟩).one)
          have hri : (Φ.iso ⟨0, Nat.lt_of_succ_lt (by decide : 0 + 1 < 2)⟩).toHom.toFun x =
              (p, (Q.grp ⟨0, hi⟩).one) := (Φ.iso ⟨0, hi⟩).right_inv (p, (Q.grp ⟨0, hi⟩).one)
          have hcomm := Φ.comm 0 (by decide) x
          rw [hri] at hcomm
          have h0 : ((GrpPers.directProd P Q).trans 0 (by decide)).toFun (p, (Q.grp ⟨0, hi⟩).one) =
              ((GrpPers.directProd P Q).grp ⟨1, by decide⟩).one :=
            Prod.ext (hP1 _) (grpHom_map_one (Q.trans 0 (by decide)))
          rw [h0] at hcomm
          have hinv := congrArg (Φ.iso ⟨1, by decide⟩).invHom.toFun hcomm
          rw [(Φ.iso _).left_inv, grpHom_map_one] at hinv
          have hx0 : x = (c2ToS3Pers.grp ⟨0, hi⟩).one := hinj0 x hinv
          have h2 := congrArg (Φ.iso ⟨0, hi⟩).toHom.toFun hx0
          rw [hri, grpHom_map_one] at h2
          exact congrArg Prod.fst h2
        · exact hP1
        · omega
      · right
        intro i; rcases i with ⟨_ | _ | _, hi⟩
        · intro q
          let x : c2ToS3Pers.carrier ⟨0, hi⟩ := (Φ.iso ⟨0, hi⟩).invHom.toFun ((P.grp ⟨0, hi⟩).one, q)
          have hri : (Φ.iso ⟨0, Nat.lt_of_succ_lt (by decide : 0 + 1 < 2)⟩).toHom.toFun x =
              ((P.grp ⟨0, hi⟩).one, q) := (Φ.iso ⟨0, hi⟩).right_inv ((P.grp ⟨0, hi⟩).one, q)
          have hcomm := Φ.comm 0 (by decide) x
          rw [hri] at hcomm
          have h0 : ((GrpPers.directProd P Q).trans 0 (by decide)).toFun ((P.grp ⟨0, hi⟩).one, q) =
              ((GrpPers.directProd P Q).grp ⟨1, by decide⟩).one :=
            Prod.ext (grpHom_map_one (P.trans 0 (by decide))) (hQ1 _)
          rw [h0] at hcomm
          have hinv := congrArg (Φ.iso ⟨1, by decide⟩).invHom.toFun hcomm
          rw [(Φ.iso _).left_inv, grpHom_map_one] at hinv
          have hx0 : x = (c2ToS3Pers.grp ⟨0, hi⟩).one := hinj0 x hinv
          have h2 := congrArg (Φ.iso ⟨0, hi⟩).toHom.toFun hx0
          rw [hri, grpHom_map_one] at h2
          exact congrArg Prod.snd h2
        · exact hQ1
        · omega
  · -- Not an interval module
    rintro ⟨I, htriv, hbij⟩
    have hb0 : I.birth = 0 := by
      apply Classical.byContradiction; intro hne
      have hcon : I.contains ⟨0, by decide⟩ = false := by unfold Interval.contains; simp; omega
      have h1 : true = false := htriv ⟨0, Nat.zero_lt_two⟩ hcon true
      cases h1
    have hd1 : I.death = 1 := by
      apply Classical.byContradiction; intro hne
      have hcon : I.contains ⟨1, by decide⟩ = false := by
        unfold Interval.contains; have := I.hlt; simp; omega
      have h1 : (⟨.r1, false⟩ : S3) = ⟨.r0, false⟩ :=
        htriv ⟨1, Nat.one_lt_two⟩ hcon (⟨.r1, false⟩ : S3)
      cases h1
    rcases (hbij 0 (by decide) (by omega) (by omega)).2 (⟨.r1, false⟩ : S3) with ⟨b, hb⟩
    cases b <;> cases hb

/-! ### Section 7: Assembly of `OMA.solution` -/

private theorem main_proof :
    (∀ {K : Type} (F : SimpleField K) (m : Nat) (M : VecPers F m),
      ∃ B : List (Interval m), Nonempty (VecPersIso M (barcodePers F m B))) ∧
    (∀ {K : Type} (F : SimpleField K) (m : Nat) (B₁ B₂ : List (Interval m)),
      Nonempty (VecPersIso (barcodePers F m B₁) (barcodePers F m B₂)) →
      ∀ I : Interval m, B₁.count I = B₂.count I) ∧
    (∀ p : Nat, 2 ≤ p →
      IsIndecomposableAb (mulNatPers p) ∧
      ¬ IsIntervalAb (mulNatPers p) ∧
      ∀ L : List (AbPers 2), (∀ M ∈ L, IsIntervalAb M) →
        ¬ Nonempty (AbPersIso (mulNatPers p) (AbPers.directSumList L))) ∧
    (IsIndecomposableAb z2ToZ4Pers ∧
      ¬ IsIntervalAb z2ToZ4Pers ∧
      ∀ L : List (AbPers 2), (∀ M ∈ L, IsIntervalAb M) →
        ¬ Nonempty (AbPersIso z2ToZ4Pers (AbPers.directSumList L))) ∧
    (∀ p : Nat, 2 ≤ p →
      Nonempty (VecPersIso (ratMulNatPers p)
        (barcodePers ratField 2 [⟨0, 1, Nat.zero_le 1, by decide⟩]))) ∧
    ((∃ a b : S3, s3Group.mul a b ≠ s3Group.mul b a) ∧
      IsIndecomposableGrp c2ToS3Pers ∧
      ¬ IsIntervalGrp c2ToS3Pers) :=
  ⟨fun F m M => part1a_barcode_decomposition F m M,
   fun F m B₁ B₂ h => part1b_barcode_uniqueness F m B₁ B₂ h,
   part2a_mulNatPers,
   part2b_z2ToZ4Pers,
   part3_rationalization_recovery,
   part4_nonabelian_pi1_obstruction⟩

end OMA.P_mo_393354

theorem OMA.solution : type_of% @OMA.S_mo_393354.main :=
  OMA.P_mo_393354.main_proof
