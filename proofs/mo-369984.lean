import OMAStatements.S_mo_369984

open OMA.S_mo_369984

/-! ### Section 1: SimplexMap Helpers and Part 1A (Real Segal Space → AntiInvMonoid) -/

private theorem SimplexMap.ext {m n : Nat} {f g : SimplexMap m n}
    (h : ∀ i : Fin (m + 1), f.toFun i = g.toFun i) : f = g := by
  cases f; cases g
  congr 1
  funext i
  exact h i

private theorem spineMap_rev (n : Nat) (k : Fin n) :
    (spineMap n k).rev = spineMap n ⟨n - 1 - k.val, by omega⟩ := by
  apply SimplexMap.ext
  intro ⟨i, hi⟩
  apply Fin.ext
  match i, hi with
  | 0, _ =>
    change n - (k.val + 1) = n - 1 - k.val
    omega
  | 1, _ =>
    change n - k.val = n - 1 - k.val + 1
    omega

private theorem compFaceMap_rev : compFaceMap.rev = compFaceMap := by
  apply SimplexMap.ext
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem degen0Map_rev : degen0Map.rev = degen0Map := by
  apply SimplexMap.ext
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem segalMap_tau (X : RealSSet) (n : Nat) (x : X.obj n) :
    segalMap X n (X.tau x) = segalTargetTau X n (segalMap X n x) := by
  funext k
  simp only [segalMap, segalTargetTau]
  rw [X.map_tau, spineMap_rev]

private def degenLeft2 : SimplexMap 2 1 where
  toFun := fun i => if i.val ≤ 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val ≤ 1 <;> by_cases hj : j.val ≤ 1 <;> simp only [hi, hj, ↓reduceIte] <;> omega

private def degenRight2 : SimplexMap 2 1 where
  toFun := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

private def const0Map (n : Nat) : SimplexMap 0 n where
  toFun := fun _ => ⟨0, by omega⟩
  mono := fun _ _ _ => Nat.le_refl 0

private def const1Map : SimplexMap 0 1 where
  toFun := fun _ => ⟨1, by omega⟩
  mono := fun _ _ _ => Nat.le_refl 1

private def face3_0 : SimplexMap 2 3 where
  toFun := fun i => ⟨i.val + 1, by omega⟩
  mono := fun _ _ hij => Nat.add_le_add_right hij 1

private def face3_1 : SimplexMap 2 3 where
  toFun := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨i.val + 1, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

private def face3_2 : SimplexMap 2 3 where
  toFun := fun i => if i.val ≤ 1 then ⟨i.val, by omega⟩ else ⟨3, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val ≤ 1 <;> by_cases hj : j.val ≤ 1 <;> simp only [hi, hj, ↓reduceIte] <;> omega

private def face3_3 : SimplexMap 2 3 where
  toFun := fun i => ⟨i.val, by omega⟩
  mono := fun _ _ hij => hij

private theorem segal_one_mul (X : SegalRealSpace) (a : X.sSet.obj 1) :
    segalMul X (segalUnit X) a = a := by
  have hseg : segalMap X.sSet 2 (X.sSet.map degenLeft2 a) =
      fun k => if k.val = 0 then segalUnit X else a := by
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      simp only [segalMap, ↓reduceIte, segalUnit]
      rw [← X.sSet.map_comp]
      have hcomp : SimplexMap.comp degenLeft2 (spineMap 2 ⟨0, by omega⟩) =
          SimplexMap.comp (const0Map 1) degen0Map := by
        apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      rw [hcomp, X.sSet.map_comp, X.pt0_uniq (X.sSet.map (const0Map 1) a)]
    | 1, _ =>
      simp only [segalMap, Nat.one_ne_zero, ↓reduceIte]
      rw [← X.sSet.map_comp]
      have hcomp : SimplexMap.comp degenLeft2 (spineMap 2 ⟨1, by omega⟩) = SimplexMap.id 1 := by
        apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      rw [hcomp, X.sSet.map_id]
  have hinv : X.segalInv 2 (fun k => if k.val = 0 then segalUnit X else a) =
      X.sSet.map degenLeft2 a := by
    rw [← hseg, X.segal_left_inv]
  simp only [segalMul, hinv]
  rw [← X.sSet.map_comp]
  have hcomp : SimplexMap.comp degenLeft2 compFaceMap = SimplexMap.id 1 := by
    apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
  rw [hcomp, X.sSet.map_id]

private theorem segal_mul_one (X : SegalRealSpace) (a : X.sSet.obj 1) :
    segalMul X a (segalUnit X) = a := by
  have hseg : segalMap X.sSet 2 (X.sSet.map degenRight2 a) =
      fun k => if k.val = 0 then a else segalUnit X := by
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      simp only [segalMap, ↓reduceIte]
      rw [← X.sSet.map_comp]
      have hcomp : SimplexMap.comp degenRight2 (spineMap 2 ⟨0, by omega⟩) = SimplexMap.id 1 := by
        apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      rw [hcomp, X.sSet.map_id]
    | 1, _ =>
      simp only [segalMap, Nat.one_ne_zero, ↓reduceIte, segalUnit]
      rw [← X.sSet.map_comp]
      have hcomp : SimplexMap.comp degenRight2 (spineMap 2 ⟨1, by omega⟩) =
          SimplexMap.comp const1Map degen0Map := by
        apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      rw [hcomp, X.sSet.map_comp, X.pt0_uniq (X.sSet.map const1Map a)]
  have hinv : X.segalInv 2 (fun k => if k.val = 0 then a else segalUnit X) =
      X.sSet.map degenRight2 a := by
    rw [← hseg, X.segal_left_inv]
  simp only [segalMul, hinv]
  rw [← X.sSet.map_comp]
  have hcomp : SimplexMap.comp degenRight2 compFaceMap = SimplexMap.id 1 := by
    apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
  rw [hcomp, X.sSet.map_id]

private theorem segal_mul_assoc (X : SegalRealSpace) (a b c : X.sSet.obj 1) :
    segalMul X (segalMul X a b) c = segalMul X a (segalMul X b c) := by
  let v3 : Fin 3 → X.sSet.obj 1 := fun k => if k.val = 0 then a else if k.val = 1 then b else c
  let z : X.sSet.obj 3 := X.segalInv 3 v3
  have hz : ∀ k : Fin 3, X.sSet.map (spineMap 3 k) z = v3 k := fun k =>
    congrFun (X.segal_right_inv 3 v3) k
  have hf3 : X.sSet.map face3_3 z = X.segalInv 2 (fun k => if k.val = 0 then a else b) := by
    rw [← X.segal_left_inv 2 (X.sSet.map face3_3 z)]
    congr 1; funext ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      simp only [segalMap, ← X.sSet.map_comp]
      have hcomp : SimplexMap.comp face3_3 (spineMap 2 ⟨0, by omega⟩) = spineMap 3 ⟨0, by omega⟩ := by
        apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      rw [hcomp, hz]; rfl
    | 1, _ =>
      simp only [segalMap, ← X.sSet.map_comp]
      have hcomp : SimplexMap.comp face3_3 (spineMap 2 ⟨1, by omega⟩) = spineMap 3 ⟨1, by omega⟩ := by
        apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      rw [hcomp, hz]; rfl
  have hf0 : X.sSet.map face3_0 z = X.segalInv 2 (fun k => if k.val = 0 then b else c) := by
    rw [← X.segal_left_inv 2 (X.sSet.map face3_0 z)]
    congr 1; funext ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      simp only [segalMap, ← X.sSet.map_comp]
      have hcomp : SimplexMap.comp face3_0 (spineMap 2 ⟨0, by omega⟩) = spineMap 3 ⟨1, by omega⟩ := by
        apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      rw [hcomp, hz]; rfl
    | 1, _ =>
      simp only [segalMap, ← X.sSet.map_comp]
      have hcomp : SimplexMap.comp face3_0 (spineMap 2 ⟨1, by omega⟩) = spineMap 3 ⟨2, by omega⟩ := by
        apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      rw [hcomp, hz]; rfl
  have hf1 : X.sSet.map face3_1 z = X.segalInv 2 (fun k => if k.val = 0 then segalMul X a b else c) := by
    rw [← X.segal_left_inv 2 (X.sSet.map face3_1 z)]
    congr 1; funext ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      simp only [segalMap, ↓reduceIte, segalMul, ← hf3, ← X.sSet.map_comp]
      congr 1; apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    | 1, _ =>
      simp only [segalMap, Nat.one_ne_zero, ↓reduceIte, ← X.sSet.map_comp]
      have hcomp : SimplexMap.comp face3_1 (spineMap 2 ⟨1, by omega⟩) = spineMap 3 ⟨2, by omega⟩ := by
        apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      rw [hcomp, hz]; rfl
  have hf2 : X.sSet.map face3_2 z = X.segalInv 2 (fun k => if k.val = 0 then a else segalMul X b c) := by
    rw [← X.segal_left_inv 2 (X.sSet.map face3_2 z)]
    congr 1; funext ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      simp only [segalMap, ↓reduceIte, ← X.sSet.map_comp]
      have hcomp : SimplexMap.comp face3_2 (spineMap 2 ⟨0, by omega⟩) = spineMap 3 ⟨0, by omega⟩ := by
        apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      rw [hcomp, hz]; rfl
    | 1, _ =>
      simp only [segalMap, Nat.one_ne_zero, ↓reduceIte, segalMul, ← hf0, ← X.sSet.map_comp]
      congr 1; apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
  change X.sSet.map compFaceMap (X.segalInv 2 (fun k => if k.val = 0 then segalMul X a b else c)) =
    X.sSet.map compFaceMap (X.segalInv 2 (fun k => if k.val = 0 then a else segalMul X b c))
  rw [← hf1, ← hf2, ← X.sSet.map_comp, ← X.sSet.map_comp]
  congr 1; apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl

private theorem segal_tau_unit (X : SegalRealSpace) :
    X.sSet.tau (segalUnit X) = segalUnit X := by
  simp only [segalUnit]
  have h1 : X.sSet.map degen0Map (X.sSet.tau X.pt0) = X.sSet.tau (X.sSet.map degen0Map.rev X.pt0) :=
    X.sSet.map_tau degen0Map X.pt0
  rw [degen0Map_rev, X.pt0_uniq (X.sSet.tau X.pt0)] at h1
  exact h1.symm

private theorem segal_tau_mul (X : SegalRealSpace) (a b : X.sSet.obj 1) :
    X.sSet.tau (segalMul X a b) = segalMul X (X.sSet.tau b) (X.sSet.tau a) := by
  let x2 := X.segalInv 2 (fun k => if k.val = 0 then a else b)
  have htau2 : X.sSet.tau x2 = X.segalInv 2 (fun k => if k.val = 0 then X.sSet.tau b else X.sSet.tau a) := by
    rw [← X.segal_left_inv 2 (X.sSet.tau x2)]
    congr 1
    rw [segalMap_tau, X.segal_right_inv]
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  simp only [segalMul, ← htau2]
  have h := X.sSet.map_tau compFaceMap x2
  rw [compFaceMap_rev] at h
  exact h.symm

/-! ### Section 2: Real Nerve `B_R M`, Part 1B (Uniqueness), and Part 1C (`Ω^σ(B_R M)^{C_2}`) -/

private def prodRange (M : AntiInvMonoid) {n : Nat} (v : Fin n → M.Carrier) (a : Nat) :
    (b : Nat) → b ≤ n → M.Carrier
  | 0, _ => M.one
  | b + 1, hb =>
    if a ≤ b then
      M.mul (prodRange M v a b (by omega)) (v ⟨b, by omega⟩)
    else
      M.one

private theorem prodRange_congr (M : AntiInvMonoid) {n : Nat} (v : Fin n → M.Carrier)
    {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂) (hb₁ : b₁ ≤ n) (hb₂ : b₂ ≤ n) :
    prodRange M v a₁ b₁ hb₁ = prodRange M v a₂ b₂ hb₂ := by
  subst ha; subst hb; rfl

private theorem prodRange_eq_one_of_ge (M : AntiInvMonoid) {n : Nat} (v : Fin n → M.Carrier)
    {a b : Nat} (hb : b ≤ n) (h : b ≤ a) : prodRange M v a b hb = M.one := by
  cases b with
  | zero => rfl
  | succ b' =>
    have hnot : ¬ (a ≤ b') := by omega
    simp only [prodRange, hnot, ↓reduceIte]

private theorem prodRange_succ (M : AntiInvMonoid) {n : Nat} (v : Fin n → M.Carrier)
    {a b : Nat} (hb : b + 1 ≤ n) (hab : a ≤ b) :
    prodRange M v a (b + 1) hb = M.mul (prodRange M v a b (by omega)) (v ⟨b, by omega⟩) := by
  simp only [prodRange, hab, ↓reduceIte]

private theorem prodRange_single (M : AntiInvMonoid) {n : Nat} (v : Fin n → M.Carrier)
    (k : Fin n) : prodRange M v k.val (k.val + 1) (by omega) = v k := by
  rw [prodRange_succ M v (by omega) (Nat.le_refl k.val),
      prodRange_eq_one_of_ge M v (by omega) (Nat.le_refl k.val), M.one_mul]

private theorem prodRange_split (M : AntiInvMonoid) {n : Nat} (v : Fin n → M.Carrier)
    {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ n) :
    M.mul (prodRange M v a b (by omega)) (prodRange M v b c hc) = prodRange M v a c hc := by
  induction c with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    rw [prodRange_eq_one_of_ge M v hc (Nat.le_refl 0), M.mul_one]
  | succ c' ih =>
    by_cases hbc' : b ≤ c'
    · rw [prodRange_succ M v hc hbc', prodRange_succ M v hc (by omega), ← M.mul_assoc,
          ih hbc' (by omega)]
    · have hbe : b = c' + 1 := by omega
      subst hbe
      rw [prodRange_eq_one_of_ge M v hc (Nat.le_refl (c' + 1)), M.mul_one]

private def revTauTuple (M : AntiInvMonoid) {n : Nat} (v : Fin n → M.Carrier) : Fin n → M.Carrier :=
  fun k => M.tau (v ⟨n - 1 - k.val, by omega⟩)

private theorem prodRange_tau (M : AntiInvMonoid) {n : Nat} (v : Fin n → M.Carrier)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ n) :
    M.tau (prodRange M v a b hb) = prodRange M (revTauTuple M v) (n - b) (n - a) (by omega) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    rw [prodRange_eq_one_of_ge M v hb (Nat.le_refl 0), M.tau_one,
        prodRange_eq_one_of_ge M _ (by omega) (Nat.le_refl (n - 0))]
  | succ b' ih =>
    by_cases hab' : a ≤ b'
    · rw [prodRange_succ M v hb hab', M.tau_mul, ih hab' (by omega)]
      have hsingle : M.tau (v ⟨b', by omega⟩) =
          prodRange M (revTauTuple M v) (n - (b' + 1)) (n - b') (by omega) := by
        have hidx : (⟨n - 1 - (n - (b' + 1)), by omega⟩ : Fin n) = ⟨b', by omega⟩ := by
          apply Fin.ext; simp only []; omega
        have hs := prodRange_single M (revTauTuple M v) ⟨n - (b' + 1), by omega⟩
        simp only [revTauTuple, hidx] at hs
        rw [← hs]
        exact prodRange_congr M (revTauTuple M v) rfl (by omega) _ _
      rw [hsingle, prodRange_split M (revTauTuple M v) (by omega) (by omega) (by omega)]
    · have hae : a = b' + 1 := by omega
      subst hae
      rw [prodRange_eq_one_of_ge M v hb (Nat.le_refl (b' + 1)), M.tau_one,
          prodRange_eq_one_of_ge M _ (by omega) (Nat.le_refl (n - (b' + 1)))]

private theorem prodRange_map (M : AntiInvMonoid) {m n : Nat}
    (g : SimplexMap m n) (v : Fin n → M.Carrier)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ m) :
    prodRange M (fun i : Fin m =>
      prodRange M v (g.toFun ⟨i.val, by omega⟩).val (g.toFun ⟨i.val + 1, by omega⟩).val
        (Nat.le_of_lt_succ (g.toFun ⟨i.val + 1, by omega⟩).isLt)) a b hb =
    prodRange M v (g.toFun ⟨a, by omega⟩).val (g.toFun ⟨b, by omega⟩).val
      (Nat.le_of_lt_succ (g.toFun ⟨b, by omega⟩).isLt) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    rw [prodRange_eq_one_of_ge M _ hb (Nat.le_refl 0),
        prodRange_eq_one_of_ge M v _ (Nat.le_refl _)]
  | succ b' ih =>
    by_cases hab' : a ≤ b'
    · rw [prodRange_succ M _ hb hab', ih hab' (by omega)]
      have h1 : (g.toFun ⟨a, by omega⟩).val ≤ (g.toFun ⟨b', by omega⟩).val :=
        g.mono ⟨a, by omega⟩ ⟨b', by omega⟩ hab'
      have h2 : (g.toFun ⟨b', by omega⟩).val ≤ (g.toFun ⟨b' + 1, by omega⟩).val :=
        g.mono ⟨b', by omega⟩ ⟨b' + 1, by omega⟩ (Nat.le_succ b')
      exact prodRange_split M v h1 h2 (Nat.le_of_lt_succ (g.toFun ⟨b' + 1, by omega⟩).isLt)
    · have hae : a = b' + 1 := by omega
      subst hae
      rw [prodRange_eq_one_of_ge M _ hb (Nat.le_refl (b' + 1)),
          prodRange_eq_one_of_ge M v _ (Nat.le_refl _)]

private def realNerveSSet (M : AntiInvMonoid) : RealSSet where
  obj := fun n => Fin n → M.Carrier
  map := fun {m n} f v k =>
    prodRange M v (f.toFun ⟨k.val, by omega⟩).val (f.toFun ⟨k.val + 1, by omega⟩).val
      (Nat.le_of_lt_succ (f.toFun ⟨k.val + 1, by omega⟩).isLt)
  map_id := fun {n} v => by
    funext k
    exact prodRange_single M v k
  map_comp := fun {k m n} f g v => by
    funext i
    have hle : (f.toFun ⟨i.val, by omega⟩).val ≤ (f.toFun ⟨i.val + 1, by omega⟩).val :=
      f.mono ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (Nat.le_succ i.val)
    have hlt : (f.toFun ⟨i.val + 1, by omega⟩).val ≤ m :=
      Nat.le_of_lt_succ (f.toFun ⟨i.val + 1, by omega⟩).isLt
    exact (prodRange_map M g v hle hlt).symm
  tau := fun {n} v => revTauTuple M v
  tau_invol := fun {n} v => by
    funext k
    simp only [revTauTuple]
    have hidx : (⟨n - 1 - (n - 1 - k.val), by omega⟩ : Fin n) = k := by
      apply Fin.ext; simp only []; omega
    rw [hidx, M.tau_invol]
  map_tau := fun {m n} f v => by
    funext k
    simp only [revTauTuple]
    have hle' : (f.rev.toFun ⟨m - 1 - k.val, by omega⟩).val ≤
        (f.rev.toFun ⟨m - 1 - k.val + 1, by omega⟩).val :=
      f.rev.mono ⟨m - 1 - k.val, by omega⟩ ⟨m - 1 - k.val + 1, by omega⟩ (Nat.le_succ _)
    rw [prodRange_tau M v hle' (Nat.le_of_lt_succ (f.rev.toFun ⟨m - 1 - k.val + 1, by omega⟩).isLt)]
    have ha : (f.toFun ⟨k.val, by omega⟩).val =
        n - (f.rev.toFun ⟨m - 1 - k.val + 1, by omega⟩).val := by
      simp only [SimplexMap.rev, revFin]
      have h1 : (⟨m - (m - 1 - k.val + 1), by omega⟩ : Fin (m + 1)) = ⟨k.val, by omega⟩ := by
        apply Fin.ext; simp only []; omega
      rw [h1]
      have h2 := Nat.le_of_lt_succ (f.toFun ⟨k.val, by omega⟩).isLt
      omega
    have hb : (f.toFun ⟨k.val + 1, by omega⟩).val =
        n - (f.rev.toFun ⟨m - 1 - k.val, by omega⟩).val := by
      simp only [SimplexMap.rev, revFin]
      have h1 : (⟨m - (m - 1 - k.val), by omega⟩ : Fin (m + 1)) = ⟨k.val + 1, by omega⟩ := by
        apply Fin.ext; simp only []; omega
      rw [h1]
      have h2 := Nat.le_of_lt_succ (f.toFun ⟨k.val + 1, by omega⟩).isLt
      omega
    exact prodRange_congr M (revTauTuple M v) ha hb _ _

private def realNerveSegal (M : AntiInvMonoid) : SegalRealSpace where
  sSet := realNerveSSet M
  pt0 := Fin.elim0
  pt0_uniq := fun x => by funext k; exact Fin.elim0 k
  segalInv := fun n v k => v k ⟨0, by omega⟩
  segal_left_inv := fun n x => by
    funext k
    simp only [segalMap, realNerveSSet, spineMap, ↓reduceIte]
    exact prodRange_single M x k
  segal_right_inv := fun n v => by
    funext k j
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hj
    simp only [segalMap, realNerveSSet, spineMap, ↓reduceIte]
    exact prodRange_single M (fun i => v i ⟨0, by omega⟩) k

private def intervalMap (n a b : Nat) (hab : a ≤ b) (hb : b ≤ n) : SimplexMap 1 n where
  toFun := fun i => if i.val = 0 then ⟨a, by omega⟩ else ⟨b, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

private theorem segal_map_interval (Y : SegalRealSpace) (M : AntiInvMonoid)
    (toG : M.Carrier → Y.sSet.obj 1)
    (h1 : toG M.one = segalUnit Y)
    (hm : ∀ a b, toG (M.mul a b) = segalMul Y (toG a) (toG b))
    {n : Nat} (v : Fin n → M.Carrier) {a b : Nat} (hab : a ≤ b) (hb : b ≤ n) :
    Y.sSet.map (intervalMap n a b hab hb) (Y.segalInv n (fun k => toG (v k))) =
    toG (prodRange M v a b hb) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    rw [prodRange_eq_one_of_ge M v hb (Nat.le_refl 0), h1]
    have hcomp : intervalMap n 0 0 hab hb = SimplexMap.comp (const0Map n) degen0Map := by
      apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    rw [hcomp, Y.sSet.map_comp, Y.pt0_uniq (Y.sSet.map (const0Map n) (Y.segalInv n (fun k => toG (v k))))]
    rfl
  | succ b' ih =>
    by_cases hab' : a ≤ b'
    · rw [prodRange_succ M v hb hab', hm, ← ih hab' (by omega)]
      let tri : SimplexMap 2 n :=
        { toFun := fun ⟨i, hi⟩ =>
            match i, hi with
            | 0, _ => ⟨a, by omega⟩
            | 1, _ => ⟨b', by omega⟩
            | 2, _ => ⟨b' + 1, by omega⟩
          mono := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
            match i, hi, j, hj with
            | 0, _, 0, _ => exact Nat.le_refl _
            | 0, _, 1, _ => exact hab'
            | 0, _, 2, _ => exact Nat.le_trans hab' (Nat.le_succ b')
            | 1, _, 0, _ => exact False.elim (Nat.not_succ_le_zero 0 hij)
            | 1, _, 1, _ => exact Nat.le_refl _
            | 1, _, 2, _ => exact Nat.le_succ b'
            | 2, _, 0, _ => exact False.elim (Nat.not_succ_le_zero 1 hij)
            | 2, _, 1, _ => exact False.elim (by change 2 ≤ 1 at hij; omega)
            | 2, _, 2, _ => exact Nat.le_refl _ }
      let z := Y.segalInv n (fun k => toG (v k))
      have htri : Y.sSet.map tri z =
          Y.segalInv 2 (fun k =>
            if k.val = 0 then Y.sSet.map (intervalMap n a b' hab' (by omega)) z
            else toG (v ⟨b', by omega⟩)) := by
        rw [← Y.segal_left_inv 2 (Y.sSet.map tri z)]
        congr 1; funext ⟨k, hk⟩
        match k, hk with
        | 0, _ =>
          simp only [segalMap, ↓reduceIte, ← Y.sSet.map_comp]
          congr 1; apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
        | 1, _ =>
          simp only [segalMap, Nat.one_ne_zero, ↓reduceIte, ← Y.sSet.map_comp]
          have hcomp : SimplexMap.comp tri (spineMap 2 ⟨1, by omega⟩) = spineMap n ⟨b', by omega⟩ := by
            apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
          rw [hcomp]
          exact congrFun (Y.segal_right_inv n (fun k => toG (v k))) ⟨b', by omega⟩
      change Y.sSet.map (intervalMap n a (b' + 1) hab hb) z =
        Y.sSet.map compFaceMap (Y.segalInv 2 (fun k =>
          if k.val = 0 then Y.sSet.map (intervalMap n a b' hab' (by omega)) z
          else toG (v ⟨b', by omega⟩)))
      rw [← htri, ← Y.sSet.map_comp]
      congr 1; apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    · have hae : a = b' + 1 := by omega
      subst hae
      rw [prodRange_eq_one_of_ge M v hb (Nat.le_refl (b' + 1)), h1]
      let constB : SimplexMap 0 n :=
        { toFun := fun _ => ⟨b' + 1, by omega⟩
          mono := fun _ _ _ => Nat.le_refl _ }
      have hcomp : intervalMap n (b' + 1) (b' + 1) hab hb =
          SimplexMap.comp constB degen0Map := by
        apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      rw [hcomp, Y.sSet.map_comp, Y.pt0_uniq (Y.sSet.map constB (Y.segalInv n (fun k => toG (v k))))]
      rfl

private theorem realNerve_unique (M : AntiInvMonoid) (Y : SegalRealSpace)
    (toG : (realNerveSegal M).sSet.obj 1 → Y.sSet.obj 1)
    (invG : Y.sSet.obj 1 → (realNerveSegal M).sSet.obj 1)
    (hL : ∀ a, invG (toG a) = a) (hR : ∀ b, toG (invG b) = b)
    (h1 : toG (segalUnit (realNerveSegal M)) = segalUnit Y)
    (hm : ∀ a b, toG (segalMul (realNerveSegal M) a b) = segalMul Y (toG a) (toG b))
    (ht : ∀ a, toG ((realNerveSegal M).sSet.tau a) = Y.sSet.tau (toG a)) :
    Nonempty (RealSSetIso (realNerveSegal M).sSet Y.sSet) := by
  let emb : M.Carrier → (realNerveSegal M).sSet.obj 1 := fun a _ => a
  let toM : M.Carrier → Y.sSet.obj 1 := fun a => toG (emb a)
  have h1' : toM M.one = segalUnit Y := by
    have he : emb M.one = segalUnit (realNerveSegal M) := by
      funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
    exact (congrArg toG he).trans h1
  have hm' : ∀ a b, toM (M.mul a b) = segalMul Y (toM a) (toM b) := by
    intro a b
    have he : emb (M.mul a b) = segalMul (realNerveSegal M) (emb a) (emb b) := by
      funext ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        change M.mul a b = M.mul (M.mul M.one a) b
        rw [M.one_mul]
    exact (congrArg toG he).trans (hm (emb a) (emb b))
  have ht' : ∀ a, toM (M.tau a) = Y.sSet.tau (toM a) := by
    intro a
    have he : emb (M.tau a) = (realNerveSegal M).sSet.tau (emb a) := by
      funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
    exact (congrArg toG he).trans (ht (emb a))
  refine ⟨{
    toFun := fun {n} v => Y.segalInv n (fun k => toM (v k))
    invFun := fun {n} y k => invG (segalMap Y.sSet n y k) ⟨0, by omega⟩
    left_inv := fun {n} v => by
      funext k
      rw [Y.segal_right_inv]
      change invG (toG (emb (v k))) ⟨0, by omega⟩ = v k
      rw [hL]
    right_inv := fun {n} y => by
      rw [← Y.segal_left_inv n y]
      congr 1; funext k
      rw [Y.segal_left_inv n y]
      have he : emb (invG (segalMap Y.sSet n y k) ⟨0, by omega⟩) =
          invG (segalMap Y.sSet n y k) := by
        funext ⟨j, hj⟩; match j, hj with | 0, _ => rfl
      change toG (emb (invG (segalMap Y.sSet n y k) ⟨0, by omega⟩)) = segalMap Y.sSet n y k
      rw [he, hR]
    map_toFun := fun {m n} f v => by
      rw [← Y.segal_left_inv m (Y.sSet.map f (Y.segalInv n (fun k => toM (v k))))]
      congr 1; funext k
      simp only [segalMap, ← Y.sSet.map_comp]
      have hle : (f.toFun ⟨k.val, by omega⟩).val ≤ (f.toFun ⟨k.val + 1, by omega⟩).val :=
        f.mono ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (Nat.le_succ k.val)
      have hlt : (f.toFun ⟨k.val + 1, by omega⟩).val ≤ n :=
        Nat.le_of_lt_succ (f.toFun ⟨k.val + 1, by omega⟩).isLt
      have hcomp : SimplexMap.comp f (spineMap m k) =
          intervalMap n (f.toFun ⟨k.val, by omega⟩).val (f.toFun ⟨k.val + 1, by omega⟩).val hle hlt := by
        apply SimplexMap.ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      rw [hcomp]
      exact (segal_map_interval Y M toM h1' hm' v hle hlt).symm
    tau_toFun := fun {n} v => by
      rw [← Y.segal_left_inv n (Y.sSet.tau (Y.segalInv n (fun k => toM (v k))))]
      congr 1
      rw [segalMap_tau, Y.segal_right_inv]
      funext k
      simp only [segalTargetTau, realNerveSegal, realNerveSSet, revTauTuple]
      exact ht' (v ⟨n - 1 - k.val, by omega⟩) }⟩

private theorem antiInvGroup_tau_inv (M : AntiInvGroup) (a : M.Carrier) :
    M.tau (M.inv a) = M.inv (M.tau a) := by
  have h1 : M.mul (M.tau (M.inv a)) (M.tau a) = M.one := by
    rw [← M.tau_mul, M.mul_right_inv, M.tau_one]
  calc M.tau (M.inv a)
      = M.mul (M.tau (M.inv a)) M.one := (M.mul_one _).symm
    _ = M.mul (M.tau (M.inv a)) (M.mul (M.tau a) (M.inv (M.tau a))) := by rw [M.mul_right_inv]
    _ = M.mul (M.mul (M.tau (M.inv a)) (M.tau a)) (M.inv (M.tau a)) := (M.mul_assoc _ _ _).symm
    _ = M.mul M.one (M.inv (M.tau a)) := by rw [h1]
    _ = M.inv (M.tau a) := M.one_mul _

private theorem antiInvGroup_inv_mul (M : AntiInvGroup) (a b : M.Carrier) :
    M.inv (M.mul a b) = M.mul (M.inv b) (M.inv a) := by
  have h1 : M.mul (M.mul (M.inv b) (M.inv a)) (M.mul a b) = M.one := by
    rw [M.mul_assoc, ← M.mul_assoc (M.inv a) a b, M.mul_left_inv, M.one_mul, M.mul_left_inv]
  calc M.inv (M.mul a b)
      = M.mul M.one (M.inv (M.mul a b)) := (M.one_mul _).symm
    _ = M.mul (M.mul (M.mul (M.inv b) (M.inv a)) (M.mul a b)) (M.inv (M.mul a b)) := by rw [h1]
    _ = M.mul (M.mul (M.inv b) (M.inv a)) (M.mul (M.mul a b) (M.inv (M.mul a b))) := M.mul_assoc _ _ _
    _ = M.mul (M.mul (M.inv b) (M.inv a)) M.one := by rw [M.mul_right_inv]
    _ = M.mul (M.inv b) (M.inv a) := M.mul_one _

private theorem antiInvGroup_inv_one (M : AntiInvGroup) : M.inv M.one = M.one := by
  calc M.inv M.one = M.mul (M.inv M.one) M.one := (M.mul_one _).symm
    _ = M.one := M.mul_left_inv M.one

private theorem part1C_sigma_loop (M : AntiInvGroup) :
    ∃ X : SegalRealSpace,
      (∃ (e0 : symElems M.toAntiInvMonoid → realFix0 X.sSet)
         (e0Inv : realFix0 X.sSet → symElems M.toAntiInvMonoid),
        (∀ g, e0Inv (e0 g) = g) ∧ (∀ x, e0 (e0Inv x) = x) ∧
        ∃ (e1 : M.Carrier × symElems M.toAntiInvMonoid → realFix1 X.sSet)
          (e1Inv : realFix1 X.sSet → M.Carrier × symElems M.toAntiInvMonoid),
          (∀ p, e1Inv (e1 p) = p) ∧ (∀ y, e1 (e1Inv y) = y) ∧
          (∀ (a : M.Carrier) (g : symElems M.toAntiInvMonoid),
            X.sSet.map edgewiseFace0 (e1 (a, g)).val = (e0 g).val ∧
            X.sSet.map edgewiseFace1 (e1 (a, g)).val =
              (e0 (twistedConj M.toAntiInvMonoid a g)).val)) ∧
      (∃ (toSym : Quot (sigmaLoopRel M) → symElems M.toAntiInvMonoid)
         (ofSym : symElems M.toAntiInvMonoid → Quot (sigmaLoopRel M)),
        (∀ q, ofSym (toSym q) = q) ∧ (∀ g, toSym (ofSym g) = g)) := by
  let X := realNerveSegal M.toAntiInvMonoid
  refine ⟨X, ?_, ?_⟩
  · let e0 : symElems M.toAntiInvMonoid → realFix0 X.sSet := fun g =>
      ⟨fun _ => g.val, by funext ⟨k, hk⟩; match k, hk with | 0, _ => exact g.property⟩
    let e0Inv : realFix0 X.sSet → symElems M.toAntiInvMonoid := fun x =>
      ⟨x.val ⟨0, by omega⟩, congrFun x.property ⟨0, by omega⟩⟩
    let e1 : M.Carrier × symElems M.toAntiInvMonoid → realFix1 X.sSet := fun ⟨a, g⟩ =>
      ⟨fun ⟨k, hk⟩ => match k, hk with | 0, _ => a | 1, _ => g.val | 2, _ => M.tau a, by
        funext ⟨k, hk⟩
        match k, hk with
        | 0, _ => exact M.tau_invol a
        | 1, _ => exact g.property
        | 2, _ => rfl⟩
    let e1Inv : realFix1 X.sSet → M.Carrier × symElems M.toAntiInvMonoid := fun y =>
      (y.val ⟨0, by omega⟩, ⟨y.val ⟨1, by omega⟩, congrFun y.property ⟨1, by omega⟩⟩)
    refine ⟨e0, e0Inv, fun _ => rfl, fun x => ?_, e1, e1Inv, fun ⟨_, _⟩ => rfl, fun y => ?_, ?_⟩
    · apply Subtype.ext; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
    · apply Subtype.ext; funext ⟨k, hk⟩
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => exact congrFun y.property ⟨2, by omega⟩
    · intro a g
      constructor
      · funext ⟨k, hk⟩
        match k, hk with
        | 0, _ => exact M.one_mul g.val
      · funext ⟨k, hk⟩
        match k, hk with
        | 0, _ =>
          change M.mul (M.mul (M.mul M.one a) g.val) (M.tau a) = M.mul (M.mul a g.val) (M.tau a)
          rw [M.one_mul]
  · let toSymRaw : symElems M.toAntiInvMonoid × M.Carrier → symElems M.toAntiInvMonoid := fun p =>
      twistedConj M.toAntiInvMonoid (M.inv p.2) p.1
    have hresp : ∀ p q, sigmaLoopRel M p q → toSymRaw p = toSymRaw q := by
      rintro ⟨g, m⟩ ⟨g', m'⟩ ⟨a, h1, h2⟩
      have h1' : M.mul (M.mul a g.val) (M.tau a) = g'.val := congrArg Subtype.val h1
      have h2' : M.mul a m = m' := h2
      apply Subtype.ext
      change M.mul (M.mul (M.inv m) g.val) (M.tau (M.inv m)) =
        M.mul (M.mul (M.inv m') g'.val) (M.tau (M.inv m'))
      rw [← h2', ← h1']
      rw [antiInvGroup_inv_mul, antiInvGroup_tau_inv, M.tau_mul]
      rw [M.mul_assoc (M.inv m) (M.inv a), ← M.mul_assoc (M.inv a) (M.mul a g.val) (M.tau a),
          ← M.mul_assoc (M.inv a) a g.val, M.mul_left_inv, M.one_mul]
      rw [← M.mul_assoc (M.inv m) g.val (M.tau a),
          M.mul_assoc (M.mul (M.inv m) g.val) (M.tau a),
          ← M.mul_assoc (M.tau a) (M.tau (M.inv a)),
          antiInvGroup_tau_inv, M.mul_right_inv, M.one_mul, antiInvGroup_tau_inv]
    let toSym : Quot (sigmaLoopRel M) → symElems M.toAntiInvMonoid := Quot.lift toSymRaw hresp
    let ofSym : symElems M.toAntiInvMonoid → Quot (sigmaLoopRel M) :=
      fun g => Quot.mk (sigmaLoopRel M) (g, M.one)
    refine ⟨toSym, ofSym, ?_, ?_⟩
    · intro q
      induction q using Quot.ind with
      | _ p =>
        rcases p with ⟨g, m⟩
        apply Quot.sound
        refine ⟨m, ?_, M.mul_one m⟩
        apply Subtype.ext
        change M.mul (M.mul m (M.mul (M.mul (M.inv m) g.val) (M.tau (M.inv m)))) (M.tau m) = g.val
        rw [antiInvGroup_tau_inv]
        rw [← M.mul_assoc m (M.mul (M.inv m) g.val), ← M.mul_assoc m (M.inv m) g.val,
            M.mul_right_inv, M.one_mul, M.mul_assoc, M.mul_left_inv, M.mul_one]
    · intro g
      apply Subtype.ext
      change M.mul (M.mul (M.inv M.one) g.val) (M.tau (M.inv M.one)) = g.val
      rw [antiInvGroup_inv_one, M.tau_one, M.one_mul, M.mul_one]

/-! ### Section 3: Part 2A & 2B — Mixed `(p, q)`-Segal Spaces, Eckmann–Hilton, and `S_3` Separation -/

private theorem eqRec_trans {α : Type} {P : α → Type} {a b c : α} (h1 : a = b) (h2 : b = c) (x : P a) :
    h2 ▸ (h1 ▸ x) = (h1.trans h2) ▸ x := by
  subst h1; subst h2; rfl

private theorem eqRec_symm_cancel {α : Type} {P : α → Type} {a b : α} (h : a = b) (x : P a) :
    h.symm ▸ (h ▸ x) = x := by
  subst h; rfl

private theorem eqRec_cancel_symm {α : Type} {P : α → Type} {a b : α} (h : a = b) (x : P b) :
    h ▸ (h.symm ▸ x) = x := by
  subst h; rfl

private theorem eqRec_simplexMap_rev {m n₁ n₂ : Nat} (h : n₁ = n₂) (f : SimplexMap m n₁) :
    (h ▸ f : SimplexMap m n₂).rev = h ▸ f.rev := by
  subst h; rfl

private theorem eqRec_mapAt_trans {p q : Nat} (M : MixedC2MSset p q)
    {v₁ v₂ v₃ : Fin (p + q) → Nat} (h : v₁ = v₂) (i : Fin (p + q)) {k : Nat}
    (h2 : updateDim v₂ i k = v₃) {n : Nat} (hn : n = v₁ i) (f : SimplexMap k n) (x : M.obj v₁) :
    h2 ▸ M.mapAt i ((hn.trans (congrArg (fun v => v i) h)) ▸ f) (h ▸ x) =
    ((congrArg (fun v => updateDim v i k) h).trans h2) ▸ M.mapAt i (hn ▸ f) x := by
  subst h; subst h2; rfl

private theorem updateDim_self {d : Nat} (v : Fin d → Nat) (i : Fin d) (k : Nat) :
    updateDim v i k i = k := by
  simp only [updateDim, ↓reduceIte]

private theorem updateDim_other {d : Nat} (v : Fin d → Nat) {i j : Fin d} (hij : j ≠ i) (k : Nat) :
    updateDim v i k j = v j := by
  simp only [updateDim, hij, ↓reduceIte]

private theorem updateDim_idem {d : Nat} (v : Fin d → Nat) (i : Fin d) (k₁ k₂ : Nat) :
    updateDim (updateDim v i k₁) i k₂ = updateDim v i k₂ := by
  funext j
  by_cases h : j = i <;> simp only [updateDim, h, ↓reduceIte]

private theorem updateDim_comm {d : Nat} (v : Fin d → Nat) {i j : Fin d} (hij : i ≠ j) (k₁ k₂ : Nat) :
    updateDim (updateDim v i k₁) j k₂ = updateDim (updateDim v j k₂) i k₁ := by
  funext l
  by_cases h1 : l = j
  · subst h1
    have hli : l ≠ i := hij.symm
    simp only [updateDim, hli, ↓reduceIte]
  · by_cases h2 : l = i
    · subst h2
      simp only [updateDim, hij, ↓reduceIte]
    · simp only [updateDim, h1, h2, ↓reduceIte]

private theorem updateDim_eq_self {d : Nat} (v : Fin d → Nat) (i : Fin d) (k : Nat) (h : v i = k) :
    updateDim v i k = v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp only [updateDim, ↓reduceIte, h]
  · simp only [updateDim, hj, ↓reduceIte]

private theorem eqRec_tau {p q : Nat} (X : MixedC2MSset p q)
    {v₁ v₂ : Fin (p + q) → Nat} (hv : v₁ = v₂) (x : X.obj v₁) :
    hv ▸ X.tau x = X.tau (hv ▸ x) := by
  subst hv; rfl

private theorem mixedMul_unit_left {p q : Nat} (X : MixedSegalSpace p q) (i : Fin (p + q))
    (a : X.mSet.obj (allOnes (p + q))) :
    mixedMul X i (mixedUnit X i) a = a := by
  let v1 := allOnes (p + q)
  let v2 := updateDim v1 i 2
  let v0 := updateDim v1 i 0
  have hv1 : v1 i = 1 := rfl
  have hv2 : v2 i = 2 := updateDim_self v1 i 2
  have hv0 : v0 i = 0 := updateDim_self v1 i 0
  have h1self : updateDim v1 i 1 = allOnes (p + q) := updateDim_eq_self v1 i 1 hv1
  have h21 : updateDim v2 i 1 = allOnes (p + q) := (updateDim_idem v1 i 2 1).trans h1self
  have h01 : updateDim v0 i 1 = allOnes (p + q) := (updateDim_idem v1 i 0 1).trans h1self
  let dl : SimplexMap 2 (v1 i) := degenLeft2
  let y : X.mSet.obj v2 := X.mSet.mapAt i dl a
  let f0 : SimplexMap 1 (v2 i) := hv2.symm ▸ spineMap 2 ⟨0, by omega⟩
  let f1 : SimplexMap 1 (v2 i) := hv2.symm ▸ spineMap 2 ⟨1, by omega⟩
  let fc : SimplexMap 1 (v2 i) := hv2.symm ▸ compFaceMap
  let fd0 : SimplexMap 1 (v0 i) := hv0.symm ▸ degen0Map
  have hseg : mixedSegal2 X.mSet v2 i hv2 y = (h21.symm ▸ mixedUnit X i, h21.symm ▸ a) := by
    apply Prod.ext
    · change X.mSet.mapAt i f0 y = h21.symm ▸ mixedUnit X i
      have hcomp : updateDim_idem v1 i 2 1 ▸ X.mSet.mapAt i f0 y =
          X.mSet.mapAt i (SimplexMap.comp dl (spineMap 2 ⟨0, by omega⟩)) a :=
        X.mSet.mapAt_comp i (m := 2) (k := 1) (spineMap 2 ⟨0, by omega⟩) dl a hv2 (updateDim_idem v1 i 2 1)
      have hmap : SimplexMap.comp dl (spineMap 2 ⟨0, by omega⟩) =
          SimplexMap.comp (const0Map 1 : SimplexMap 0 (v1 i)) degen0Map := by
        apply SimplexMap.ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
      have hcomp2 : updateDim_idem v1 i 0 1 ▸ X.mSet.mapAt i fd0 (X.mSet.mapAt i (const0Map 1 : SimplexMap 0 (v1 i)) a) =
          X.mSet.mapAt i (SimplexMap.comp (const0Map 1 : SimplexMap 0 (v1 i)) degen0Map) a :=
        X.mSet.mapAt_comp i (m := 0) (k := 1) degen0Map (const0Map 1 : SimplexMap 0 (v1 i)) a hv0 (updateDim_idem v1 i 0 1)
      have hpt : X.mSet.mapAt i (const0Map 1 : SimplexMap 0 (v1 i)) a = X.pt0At v0 i hv0 :=
        X.pt0At_uniq v0 i hv0 _
      calc X.mSet.mapAt i f0 y
          = (updateDim_idem v1 i 2 1).symm ▸ (updateDim_idem v1 i 2 1 ▸ X.mSet.mapAt i f0 y) :=
            (eqRec_symm_cancel _ _).symm
        _ = (updateDim_idem v1 i 2 1).symm ▸ X.mSet.mapAt i (SimplexMap.comp dl (spineMap 2 ⟨0, by omega⟩)) a := by
            rw [hcomp]
        _ = (updateDim_idem v1 i 2 1).symm ▸ X.mSet.mapAt i (SimplexMap.comp (const0Map 1 : SimplexMap 0 (v1 i)) degen0Map) a := by
            rw [hmap]; rfl
        _ = (updateDim_idem v1 i 2 1).symm ▸ (updateDim_idem v1 i 0 1 ▸
              X.mSet.mapAt i fd0 (X.mSet.mapAt i (const0Map 1 : SimplexMap 0 (v1 i)) a)) := by
            rw [← hcomp2]
        _ = (updateDim_idem v1 i 2 1).symm ▸ (updateDim_idem v1 i 0 1 ▸ X.mSet.mapAt i fd0 (X.pt0At v0 i hv0)) := by
            rw [hpt]
        _ = h21.symm ▸ (h01 ▸ X.mSet.mapAt i fd0 (X.pt0At v0 i hv0)) := by
            rw [eqRec_trans, eqRec_trans]
        _ = h21.symm ▸ mixedUnit X i := rfl
    · change X.mSet.mapAt i f1 y = h21.symm ▸ a
      have hcomp : updateDim_idem v1 i 2 1 ▸ X.mSet.mapAt i f1 y =
          X.mSet.mapAt i (SimplexMap.comp dl (spineMap 2 ⟨1, by omega⟩)) a :=
        X.mSet.mapAt_comp i (m := 2) (k := 1) (spineMap 2 ⟨1, by omega⟩) dl a hv2 (updateDim_idem v1 i 2 1)
      have hmap : SimplexMap.comp dl (spineMap 2 ⟨1, by omega⟩) = SimplexMap.id (v1 i) := by
        apply SimplexMap.ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
      have hid : h1self ▸ X.mSet.mapAt i (SimplexMap.id (v1 i)) a = a := X.mSet.mapAt_id i a h1self
      calc X.mSet.mapAt i f1 y
          = (updateDim_idem v1 i 2 1).symm ▸ (updateDim_idem v1 i 2 1 ▸ X.mSet.mapAt i f1 y) :=
            (eqRec_symm_cancel _ _).symm
        _ = (updateDim_idem v1 i 2 1).symm ▸ X.mSet.mapAt i (SimplexMap.id (v1 i)) a := by
            rw [hcomp, hmap]
        _ = (updateDim_idem v1 i 2 1).symm ▸ (h1self.symm ▸ (h1self ▸ X.mSet.mapAt i (SimplexMap.id (v1 i)) a)) := by
            rw [eqRec_symm_cancel]
        _ = h21.symm ▸ a := by rw [hid, eqRec_trans]
  have hinv : X.segal2Inv v2 i hv2 (h21.symm ▸ mixedUnit X i, h21.symm ▸ a) = y := by
    rw [← hseg, X.segal2_left_inv]
  have hdef : mixedMul X i (mixedUnit X i) a =
      h21 ▸ X.mSet.mapAt i fc (X.segal2Inv v2 i hv2 (h21.symm ▸ mixedUnit X i, h21.symm ▸ a)) := rfl
  rw [hdef, hinv]
  have hcomp : updateDim_idem v1 i 2 1 ▸ X.mSet.mapAt i fc y =
      X.mSet.mapAt i (SimplexMap.comp dl compFaceMap) a :=
    X.mSet.mapAt_comp i (m := 2) (k := 1) compFaceMap dl a hv2 (updateDim_idem v1 i 2 1)
  have hmap : SimplexMap.comp dl compFaceMap = SimplexMap.id (v1 i) := by
    apply SimplexMap.ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
  calc h21 ▸ X.mSet.mapAt i fc y
      = h1self ▸ (updateDim_idem v1 i 2 1 ▸ X.mSet.mapAt i fc y) := (eqRec_trans _ _ _).symm
    _ = h1self ▸ X.mSet.mapAt i (SimplexMap.id (v1 i)) a := by rw [hcomp, hmap]
    _ = a := X.mSet.mapAt_id i a h1self

private theorem mixedMul_unit_right {p q : Nat} (X : MixedSegalSpace p q) (i : Fin (p + q))
    (a : X.mSet.obj (allOnes (p + q))) :
    mixedMul X i a (mixedUnit X i) = a := by
  let v1 := allOnes (p + q)
  let v2 := updateDim v1 i 2
  let v0 := updateDim v1 i 0
  have hv1 : v1 i = 1 := rfl
  have hv2 : v2 i = 2 := updateDim_self v1 i 2
  have hv0 : v0 i = 0 := updateDim_self v1 i 0
  have h1self : updateDim v1 i 1 = allOnes (p + q) := updateDim_eq_self v1 i 1 hv1
  have h21 : updateDim v2 i 1 = allOnes (p + q) := (updateDim_idem v1 i 2 1).trans h1self
  have h01 : updateDim v0 i 1 = allOnes (p + q) := (updateDim_idem v1 i 0 1).trans h1self
  let dr : SimplexMap 2 (v1 i) := degenRight2
  let y : X.mSet.obj v2 := X.mSet.mapAt i dr a
  let f0 : SimplexMap 1 (v2 i) := hv2.symm ▸ spineMap 2 ⟨0, by omega⟩
  let f1 : SimplexMap 1 (v2 i) := hv2.symm ▸ spineMap 2 ⟨1, by omega⟩
  let fc : SimplexMap 1 (v2 i) := hv2.symm ▸ compFaceMap
  let fd0 : SimplexMap 1 (v0 i) := hv0.symm ▸ degen0Map
  have hseg : mixedSegal2 X.mSet v2 i hv2 y = (h21.symm ▸ a, h21.symm ▸ mixedUnit X i) := by
    apply Prod.ext
    · change X.mSet.mapAt i f0 y = h21.symm ▸ a
      have hcomp : updateDim_idem v1 i 2 1 ▸ X.mSet.mapAt i f0 y =
          X.mSet.mapAt i (SimplexMap.comp dr (spineMap 2 ⟨0, by omega⟩)) a :=
        X.mSet.mapAt_comp i (m := 2) (k := 1) (spineMap 2 ⟨0, by omega⟩) dr a hv2 (updateDim_idem v1 i 2 1)
      have hmap : SimplexMap.comp dr (spineMap 2 ⟨0, by omega⟩) = SimplexMap.id (v1 i) := by
        apply SimplexMap.ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
      have hid : h1self ▸ X.mSet.mapAt i (SimplexMap.id (v1 i)) a = a := X.mSet.mapAt_id i a h1self
      calc X.mSet.mapAt i f0 y
          = (updateDim_idem v1 i 2 1).symm ▸ (updateDim_idem v1 i 2 1 ▸ X.mSet.mapAt i f0 y) :=
            (eqRec_symm_cancel _ _).symm
        _ = (updateDim_idem v1 i 2 1).symm ▸ X.mSet.mapAt i (SimplexMap.id (v1 i)) a := by
            rw [hcomp, hmap]
        _ = (updateDim_idem v1 i 2 1).symm ▸ (h1self.symm ▸ (h1self ▸ X.mSet.mapAt i (SimplexMap.id (v1 i)) a)) := by
            rw [eqRec_symm_cancel]
        _ = h21.symm ▸ a := by rw [hid, eqRec_trans]
    · change X.mSet.mapAt i f1 y = h21.symm ▸ mixedUnit X i
      have hcomp : updateDim_idem v1 i 2 1 ▸ X.mSet.mapAt i f1 y =
          X.mSet.mapAt i (SimplexMap.comp dr (spineMap 2 ⟨1, by omega⟩)) a :=
        X.mSet.mapAt_comp i (m := 2) (k := 1) (spineMap 2 ⟨1, by omega⟩) dr a hv2 (updateDim_idem v1 i 2 1)
      have hmap : SimplexMap.comp dr (spineMap 2 ⟨1, by omega⟩) =
          SimplexMap.comp (const1Map : SimplexMap 0 (v1 i)) degen0Map := by
        apply SimplexMap.ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
      have hcomp2 : updateDim_idem v1 i 0 1 ▸ X.mSet.mapAt i fd0 (X.mSet.mapAt i (const1Map : SimplexMap 0 (v1 i)) a) =
          X.mSet.mapAt i (SimplexMap.comp (const1Map : SimplexMap 0 (v1 i)) degen0Map) a :=
        X.mSet.mapAt_comp i (m := 0) (k := 1) degen0Map (const1Map : SimplexMap 0 (v1 i)) a hv0 (updateDim_idem v1 i 0 1)
      have hpt : X.mSet.mapAt i (const1Map : SimplexMap 0 (v1 i)) a = X.pt0At v0 i hv0 :=
        X.pt0At_uniq v0 i hv0 _
      calc X.mSet.mapAt i f1 y
          = (updateDim_idem v1 i 2 1).symm ▸ (updateDim_idem v1 i 2 1 ▸ X.mSet.mapAt i f1 y) :=
            (eqRec_symm_cancel _ _).symm
        _ = (updateDim_idem v1 i 2 1).symm ▸ X.mSet.mapAt i (SimplexMap.comp dr (spineMap 2 ⟨1, by omega⟩)) a := by
            rw [hcomp]
        _ = (updateDim_idem v1 i 2 1).symm ▸ X.mSet.mapAt i (SimplexMap.comp (const1Map : SimplexMap 0 (v1 i)) degen0Map) a := by
            rw [hmap]; rfl
        _ = (updateDim_idem v1 i 2 1).symm ▸ (updateDim_idem v1 i 0 1 ▸
              X.mSet.mapAt i fd0 (X.mSet.mapAt i (const1Map : SimplexMap 0 (v1 i)) a)) := by
            rw [← hcomp2]
        _ = (updateDim_idem v1 i 2 1).symm ▸ (updateDim_idem v1 i 0 1 ▸ X.mSet.mapAt i fd0 (X.pt0At v0 i hv0)) := by
            rw [hpt]
        _ = h21.symm ▸ (h01 ▸ X.mSet.mapAt i fd0 (X.pt0At v0 i hv0)) := by
            rw [eqRec_trans, eqRec_trans]
        _ = h21.symm ▸ mixedUnit X i := rfl
  have hinv : X.segal2Inv v2 i hv2 (h21.symm ▸ a, h21.symm ▸ mixedUnit X i) = y := by
    rw [← hseg, X.segal2_left_inv]
  have hdef : mixedMul X i a (mixedUnit X i) =
      h21 ▸ X.mSet.mapAt i fc (X.segal2Inv v2 i hv2 (h21.symm ▸ a, h21.symm ▸ mixedUnit X i)) := rfl
  rw [hdef, hinv]
  have hcomp : updateDim_idem v1 i 2 1 ▸ X.mSet.mapAt i fc y =
      X.mSet.mapAt i (SimplexMap.comp dr compFaceMap) a :=
    X.mSet.mapAt_comp i (m := 2) (k := 1) compFaceMap dr a hv2 (updateDim_idem v1 i 2 1)
  have hmap : SimplexMap.comp dr compFaceMap = SimplexMap.id (v1 i) := by
    apply SimplexMap.ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
  calc h21 ▸ X.mSet.mapAt i fc y
      = h1self ▸ (updateDim_idem v1 i 2 1 ▸ X.mSet.mapAt i fc y) := (eqRec_trans _ _ _).symm
    _ = h1self ▸ X.mSet.mapAt i (SimplexMap.id (v1 i)) a := by rw [hcomp, hmap]
    _ = a := X.mSet.mapAt_id i a h1self

private theorem mixedMul_tau_triv {p q : Nat} (X : MixedSegalSpace p q)
    (i : Fin (p + q)) (hi : i.val < p) (a b : X.mSet.obj (allOnes (p + q))) :
    X.mSet.tau (mixedMul X i a b) = mixedMul X i (X.mSet.tau a) (X.mSet.tau b) := by
  let v1 := allOnes (p + q)
  let v2 := updateDim v1 i 2
  have hv2 : v2 i = 2 := updateDim_self v1 i 2
  have h21 : updateDim v2 i 1 = v1 := (updateDim_idem v1 i 2 1).trans (updateDim_eq_self v1 i 1 rfl)
  let x := X.segal2Inv v2 i hv2 (h21.symm ▸ a, h21.symm ▸ b)
  have hseg : mixedSegal2 X.mSet v2 i hv2 (X.mSet.tau x) =
      (h21.symm ▸ X.mSet.tau a, h21.symm ▸ X.mSet.tau b) := by
    have hrx := X.segal2_right_inv v2 i hv2 (h21.symm ▸ a, h21.symm ▸ b)
    have h0 : X.mSet.mapAt i (hv2.symm ▸ spineMap 2 ⟨0, by omega⟩) x = h21.symm ▸ a := congrArg Prod.fst hrx
    have h1 : X.mSet.mapAt i (hv2.symm ▸ spineMap 2 ⟨1, by omega⟩) x = h21.symm ▸ b := congrArg Prod.snd hrx
    apply Prod.ext
    · change X.mSet.mapAt i (hv2.symm ▸ spineMap 2 ⟨0, by omega⟩) (X.mSet.tau x) = h21.symm ▸ X.mSet.tau a
      rw [X.mSet.mapAt_tau_triv i hi, h0, eqRec_tau]
    · change X.mSet.mapAt i (hv2.symm ▸ spineMap 2 ⟨1, by omega⟩) (X.mSet.tau x) = h21.symm ▸ X.mSet.tau b
      rw [X.mSet.mapAt_tau_triv i hi, h1, eqRec_tau]
  have htau : X.mSet.tau x = X.segal2Inv v2 i hv2 (h21.symm ▸ X.mSet.tau a, h21.symm ▸ X.mSet.tau b) := by
    rw [← hseg, X.segal2_left_inv]
  change X.mSet.tau (h21 ▸ X.mSet.mapAt i (hv2.symm ▸ compFaceMap) x) =
    h21 ▸ X.mSet.mapAt i (hv2.symm ▸ compFaceMap) (X.segal2Inv v2 i hv2 (h21.symm ▸ X.mSet.tau a, h21.symm ▸ X.mSet.tau b))
  rw [← htau, ← eqRec_tau, X.mSet.mapAt_tau_triv i hi]

private theorem mixedMul_tau_sign {p q : Nat} (X : MixedSegalSpace p q)
    (i : Fin (p + q)) (hi : p ≤ i.val) (a b : X.mSet.obj (allOnes (p + q))) :
    X.mSet.tau (mixedMul X i a b) = mixedMul X i (X.mSet.tau b) (X.mSet.tau a) := by
  let v1 := allOnes (p + q)
  let v2 := updateDim v1 i 2
  have hv2 : v2 i = 2 := updateDim_self v1 i 2
  have h21 : updateDim v2 i 1 = v1 := (updateDim_idem v1 i 2 1).trans (updateDim_eq_self v1 i 1 rfl)
  let x := X.segal2Inv v2 i hv2 (h21.symm ▸ a, h21.symm ▸ b)
  have hseg : mixedSegal2 X.mSet v2 i hv2 (X.mSet.tau x) =
      (h21.symm ▸ X.mSet.tau b, h21.symm ▸ X.mSet.tau a) := by
    have hrx := X.segal2_right_inv v2 i hv2 (h21.symm ▸ a, h21.symm ▸ b)
    have h0 : X.mSet.mapAt i (hv2.symm ▸ spineMap 2 ⟨0, by omega⟩) x = h21.symm ▸ a := congrArg Prod.fst hrx
    have h1 : X.mSet.mapAt i (hv2.symm ▸ spineMap 2 ⟨1, by omega⟩) x = h21.symm ▸ b := congrArg Prod.snd hrx
    have hrev0 : (hv2.symm ▸ spineMap 2 ⟨0, by omega⟩ : SimplexMap 1 (v2 i)).rev =
        (hv2.symm ▸ spineMap 2 ⟨1, by omega⟩) := by
      rw [eqRec_simplexMap_rev, spineMap_rev]; rfl
    have hrev1 : (hv2.symm ▸ spineMap 2 ⟨1, by omega⟩ : SimplexMap 1 (v2 i)).rev =
        (hv2.symm ▸ spineMap 2 ⟨0, by omega⟩) := by
      rw [eqRec_simplexMap_rev, spineMap_rev]; rfl
    apply Prod.ext
    · change X.mSet.mapAt i (hv2.symm ▸ spineMap 2 ⟨0, by omega⟩) (X.mSet.tau x) = h21.symm ▸ X.mSet.tau b
      rw [X.mSet.mapAt_tau_sign i hi, hrev0, h1, eqRec_tau]
    · change X.mSet.mapAt i (hv2.symm ▸ spineMap 2 ⟨1, by omega⟩) (X.mSet.tau x) = h21.symm ▸ X.mSet.tau a
      rw [X.mSet.mapAt_tau_sign i hi, hrev1, h0, eqRec_tau]
  have htau : X.mSet.tau x = X.segal2Inv v2 i hv2 (h21.symm ▸ X.mSet.tau b, h21.symm ▸ X.mSet.tau a) := by
    rw [← hseg, X.segal2_left_inv]
  have hrevc : (hv2.symm ▸ compFaceMap : SimplexMap 1 (v2 i)).rev = (hv2.symm ▸ compFaceMap) := by
    rw [eqRec_simplexMap_rev, compFaceMap_rev]
  change X.mSet.tau (h21 ▸ X.mSet.mapAt i (hv2.symm ▸ compFaceMap) x) =
    h21 ▸ X.mSet.mapAt i (hv2.symm ▸ compFaceMap) (X.segal2Inv v2 i hv2 (h21.symm ▸ X.mSet.tau b, h21.symm ▸ X.mSet.tau a))
  rw [← htau, ← eqRec_tau, X.mSet.mapAt_tau_sign i hi, hrevc]

private theorem mixedMul_interchange {p q : Nat} (X : MixedSegalSpace p q)
    {i j : Fin (p + q)} (hij : i ≠ j) (a b c d : X.mSet.obj (allOnes (p + q))) :
    mixedMul X i (mixedMul X j a b) (mixedMul X j c d) =
    mixedMul X j (mixedMul X i a c) (mixedMul X i b d) := by
  let v1 := allOnes (p + q)
  let vi := updateDim v1 i 2
  let vj := updateDim v1 j 2
  let vij := updateDim vj i 2
  have hvi_i : vi i = 2 := updateDim_self v1 i 2
  have hvj_j : vj j = 2 := updateDim_self v1 j 2
  have hvij_i : vij i = 2 := updateDim_self vj i 2
  have hvij_j : vij j = 2 := (updateDim_other vj hij.symm 2).trans hvj_j
  have hvi1 : updateDim vi i 1 = allOnes (p + q) := (updateDim_idem v1 i 2 1).trans (updateDim_eq_self v1 i 1 rfl)
  have hvj1 : updateDim vj j 1 = allOnes (p + q) := (updateDim_idem v1 j 2 1).trans (updateDim_eq_self v1 j 1 rfl)
  have hvij_i1 : updateDim vij i 1 = vj :=
    (updateDim_idem vj i 2 1).trans (updateDim_eq_self vj i 1 (updateDim_other v1 hij 2))
  have hvij_j1 : updateDim vij j 1 = vi :=
    (updateDim_comm vj hij 2 1).trans
      (by rw [updateDim_idem, updateDim_eq_self v1 j 1 rfl])
  -- Helper: commuting mapAt i f and mapAt j g on z with uniform output in v1
  have hcomm_to_v1 : ∀ (f g : SimplexMap 1 2) (w : X.mSet.obj vij),
      hvi1 ▸ X.mSet.mapAt i (hvi_i.symm ▸ f) (hvij_j1 ▸ X.mSet.mapAt j (hvij_j.symm ▸ g) w) =
      hvj1 ▸ X.mSet.mapAt j (hvj_j.symm ▸ g) (hvij_i1 ▸ X.mSet.mapAt i (hvij_i.symm ▸ f) w) := by
    intro f g w
    have hcomm := X.mSet.mapAt_comm i j hij
      (hvij_i.symm ▸ f) (hvij_j.symm ▸ g) w
      (updateDim_comm vij hij 1 1) (updateDim_other vij hij 1) (updateDim_other vij hij.symm 1)
    have hL : hvi1 ▸ X.mSet.mapAt i (hvi_i.symm ▸ f) (hvij_j1 ▸ X.mSet.mapAt j (hvij_j.symm ▸ g) w) =
        ((congrArg (fun v => updateDim v i 1) hvij_j1).trans hvi1) ▸
          X.mSet.mapAt i ((hvij_i.symm.trans (updateDim_other vij hij 1).symm) ▸ f)
            (X.mSet.mapAt j (hvij_j.symm ▸ g) w) :=
      eqRec_mapAt_trans X.mSet hvij_j1 i hvi1 (hvij_i.symm.trans (updateDim_other vij hij 1).symm) f
        (X.mSet.mapAt j (hvij_j.symm ▸ g) w)
    have hR : hvj1 ▸ X.mSet.mapAt j (hvj_j.symm ▸ g) (hvij_i1 ▸ X.mSet.mapAt i (hvij_i.symm ▸ f) w) =
        ((congrArg (fun v => updateDim v j 1) hvij_i1).trans hvj1) ▸
          X.mSet.mapAt j ((hvij_j.symm.trans (updateDim_other vij hij.symm 1).symm) ▸ g)
            (X.mSet.mapAt i (hvij_i.symm ▸ f) w) :=
      eqRec_mapAt_trans X.mSet hvij_i1 j hvj1 (hvij_j.symm.trans (updateDim_other vij hij.symm 1).symm) g
        (X.mSet.mapAt i (hvij_i.symm ▸ f) w)
    have hf_eq : (hvij_i.symm.trans (updateDim_other vij hij 1).symm) ▸ f =
        (updateDim_other vij hij 1).symm ▸ (hvij_i.symm ▸ f) := (eqRec_trans _ _ f).symm
    have hg_eq : (hvij_j.symm.trans (updateDim_other vij hij.symm 1).symm) ▸ g =
        (updateDim_other vij hij.symm 1).symm ▸ (hvij_j.symm ▸ g) := (eqRec_trans _ _ g).symm
    rw [hL, hR, hf_eq, hg_eq, ← hcomm, eqRec_trans]
  let ab : X.mSet.obj vj := X.segal2Inv vj j hvj_j (hvj1.symm ▸ a, hvj1.symm ▸ b)
  let cd : X.mSet.obj vj := X.segal2Inv vj j hvj_j (hvj1.symm ▸ c, hvj1.symm ▸ d)
  let z : X.mSet.obj vij := X.segal2Inv vij i hvij_i (hvij_i1.symm ▸ ab, hvij_i1.symm ▸ cd)
  have hz_i := X.segal2_right_inv vij i hvij_i (hvij_i1.symm ▸ ab, hvij_i1.symm ▸ cd)
  have hz_i0 : hvij_i1 ▸ X.mSet.mapAt i (hvij_i.symm ▸ spineMap 2 ⟨0, by omega⟩) z = ab := by
    have h0 : X.mSet.mapAt i (hvij_i.symm ▸ spineMap 2 ⟨0, by omega⟩) z = hvij_i1.symm ▸ ab := congrArg Prod.fst hz_i
    rw [h0, eqRec_cancel_symm]
  have hz_i1 : hvij_i1 ▸ X.mSet.mapAt i (hvij_i.symm ▸ spineMap 2 ⟨1, by omega⟩) z = cd := by
    have h1 : X.mSet.mapAt i (hvij_i.symm ▸ spineMap 2 ⟨1, by omega⟩) z = hvij_i1.symm ▸ cd := congrArg Prod.snd hz_i
    rw [h1, eqRec_cancel_symm]
  have hab_s := X.segal2_right_inv vj j hvj_j (hvj1.symm ▸ a, hvj1.symm ▸ b)
  have hab0 : hvj1 ▸ X.mSet.mapAt j (hvj_j.symm ▸ spineMap 2 ⟨0, by omega⟩) ab = a := by
    have h0 : X.mSet.mapAt j (hvj_j.symm ▸ spineMap 2 ⟨0, by omega⟩) ab = hvj1.symm ▸ a := congrArg Prod.fst hab_s
    rw [h0, eqRec_cancel_symm]
  have hab1 : hvj1 ▸ X.mSet.mapAt j (hvj_j.symm ▸ spineMap 2 ⟨1, by omega⟩) ab = b := by
    have h1 : X.mSet.mapAt j (hvj_j.symm ▸ spineMap 2 ⟨1, by omega⟩) ab = hvj1.symm ▸ b := congrArg Prod.snd hab_s
    rw [h1, eqRec_cancel_symm]
  have hcd_s := X.segal2_right_inv vj j hvj_j (hvj1.symm ▸ c, hvj1.symm ▸ d)
  have hcd0 : hvj1 ▸ X.mSet.mapAt j (hvj_j.symm ▸ spineMap 2 ⟨0, by omega⟩) cd = c := by
    have h0 : X.mSet.mapAt j (hvj_j.symm ▸ spineMap 2 ⟨0, by omega⟩) cd = hvj1.symm ▸ c := congrArg Prod.fst hcd_s
    rw [h0, eqRec_cancel_symm]
  have hcd1 : hvj1 ▸ X.mSet.mapAt j (hvj_j.symm ▸ spineMap 2 ⟨1, by omega⟩) cd = d := by
    have h1 : X.mSet.mapAt j (hvj_j.symm ▸ spineMap 2 ⟨1, by omega⟩) cd = hvj1.symm ▸ d := congrArg Prod.snd hcd_s
    rw [h1, eqRec_cancel_symm]
  -- Helper: identifying a vi-element from its two spine projections in v1
  have hvi_uniq : ∀ (u : X.mSet.obj vi) (x₀ x₁ : X.mSet.obj (allOnes (p + q))),
      hvi1 ▸ X.mSet.mapAt i (hvi_i.symm ▸ spineMap 2 ⟨0, by omega⟩) u = x₀ →
      hvi1 ▸ X.mSet.mapAt i (hvi_i.symm ▸ spineMap 2 ⟨1, by omega⟩) u = x₁ →
      u = X.segal2Inv vi i hvi_i (hvi1.symm ▸ x₀, hvi1.symm ▸ x₁) := by
    intro u x₀ x₁ h0 h1
    rw [← X.segal2_left_inv vi i hvi_i u]
    congr 1; apply Prod.ext
    · change X.mSet.mapAt i (hvi_i.symm ▸ spineMap 2 ⟨0, by omega⟩) u = hvi1.symm ▸ x₀
      rw [← h0, eqRec_symm_cancel]
    · change X.mSet.mapAt i (hvi_i.symm ▸ spineMap 2 ⟨1, by omega⟩) u = hvi1.symm ▸ x₁
      rw [← h1, eqRec_symm_cancel]
  have hvj_uniq : ∀ (u : X.mSet.obj vj) (x₀ x₁ : X.mSet.obj (allOnes (p + q))),
      hvj1 ▸ X.mSet.mapAt j (hvj_j.symm ▸ spineMap 2 ⟨0, by omega⟩) u = x₀ →
      hvj1 ▸ X.mSet.mapAt j (hvj_j.symm ▸ spineMap 2 ⟨1, by omega⟩) u = x₁ →
      u = X.segal2Inv vj j hvj_j (hvj1.symm ▸ x₀, hvj1.symm ▸ x₁) := by
    intro u x₀ x₁ h0 h1
    rw [← X.segal2_left_inv vj j hvj_j u]
    congr 1; apply Prod.ext
    · change X.mSet.mapAt j (hvj_j.symm ▸ spineMap 2 ⟨0, by omega⟩) u = hvj1.symm ▸ x₀
      rw [← h0, eqRec_symm_cancel]
    · change X.mSet.mapAt j (hvj_j.symm ▸ spineMap 2 ⟨1, by omega⟩) u = hvj1.symm ▸ x₁
      rw [← h1, eqRec_symm_cancel]
  have hzj : hvij_j1 ▸ X.mSet.mapAt j (hvij_j.symm ▸ compFaceMap) z =
      X.segal2Inv vi i hvi_i (hvi1.symm ▸ mixedMul X j a b, hvi1.symm ▸ mixedMul X j c d) := by
    apply hvi_uniq
    · rw [hcomm_to_v1, hz_i0]; rfl
    · rw [hcomm_to_v1, hz_i1]; rfl
  have hz_j0 : hvij_j1 ▸ X.mSet.mapAt j (hvij_j.symm ▸ spineMap 2 ⟨0, by omega⟩) z =
      X.segal2Inv vi i hvi_i (hvi1.symm ▸ a, hvi1.symm ▸ c) := by
    apply hvi_uniq
    · rw [hcomm_to_v1, hz_i0, hab0]
    · rw [hcomm_to_v1, hz_i1, hcd0]
  have hz_j1 : hvij_j1 ▸ X.mSet.mapAt j (hvij_j.symm ▸ spineMap 2 ⟨1, by omega⟩) z =
      X.segal2Inv vi i hvi_i (hvi1.symm ▸ b, hvi1.symm ▸ d) := by
    apply hvi_uniq
    · rw [hcomm_to_v1, hz_i0, hab1]
    · rw [hcomm_to_v1, hz_i1, hcd1]
  have hzi : hvij_i1 ▸ X.mSet.mapAt i (hvij_i.symm ▸ compFaceMap) z =
      X.segal2Inv vj j hvj_j (hvj1.symm ▸ mixedMul X i a c, hvj1.symm ▸ mixedMul X i b d) := by
    apply hvj_uniq
    · rw [← hcomm_to_v1, hz_j0]; rfl
    · rw [← hcomm_to_v1, hz_j1]; rfl
  change hvi1 ▸ X.mSet.mapAt i (hvi_i.symm ▸ compFaceMap)
      (X.segal2Inv vi i hvi_i (hvi1.symm ▸ mixedMul X j a b, hvi1.symm ▸ mixedMul X j c d)) =
    hvj1 ▸ X.mSet.mapAt j (hvj_j.symm ▸ compFaceMap)
      (X.segal2Inv vj j hvj_j (hvj1.symm ▸ mixedMul X i a c, hvj1.symm ▸ mixedMul X i b d))
  rw [← hzj, ← hzi]
  exact hcomm_to_v1 compFaceMap compFaceMap z

private theorem part2A_eckmann_hilton (p q : Nat) (hpq : 2 ≤ p + q) (X : MixedSegalSpace p q) :
    (∀ i j : Fin (p + q), mixedUnit X i = mixedUnit X j) ∧
    (∀ (i j : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
      mixedMul X i a b = mixedMul X j a b) ∧
    (∀ (i : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
      mixedMul X i a b = mixedMul X i b a) ∧
    (∀ (i : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
      X.mSet.tau (mixedMul X i a b) = mixedMul X i (X.mSet.tau a) (X.mSet.tau b)) := by
  have hunit : ∀ i j : Fin (p + q), mixedUnit X i = mixedUnit X j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · calc mixedUnit X i
          = mixedMul X i (mixedUnit X i) (mixedUnit X i) := (mixedMul_unit_left X i _).symm
        _ = mixedMul X i (mixedMul X j (mixedUnit X j) (mixedUnit X i))
              (mixedMul X j (mixedUnit X i) (mixedUnit X j)) := by
            rw [mixedMul_unit_left X j, mixedMul_unit_right X j]
        _ = mixedMul X j (mixedMul X i (mixedUnit X j) (mixedUnit X i))
              (mixedMul X i (mixedUnit X i) (mixedUnit X j)) := mixedMul_interchange X hij _ _ _ _
        _ = mixedMul X j (mixedUnit X j) (mixedUnit X j) := by
            rw [mixedMul_unit_right X i, mixedMul_unit_left X i]
        _ = mixedUnit X j := mixedMul_unit_left X j _
  have hmul : ∀ (i j : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
      mixedMul X i a b = mixedMul X j a b := by
    intro i j a b
    by_cases hij : i = j
    · subst hij; rfl
    · calc mixedMul X i a b
          = mixedMul X i (mixedMul X j a (mixedUnit X j)) (mixedMul X j (mixedUnit X j) b) := by
            rw [mixedMul_unit_right X j, mixedMul_unit_left X j]
        _ = mixedMul X j (mixedMul X i a (mixedUnit X j)) (mixedMul X i (mixedUnit X j) b) :=
            mixedMul_interchange X hij _ _ _ _
        _ = mixedMul X j a b := by
            rw [← hunit i j, mixedMul_unit_right X i, mixedMul_unit_left X i]
  have hcomm : ∀ (i : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
      mixedMul X i a b = mixedMul X i b a := by
    intro i a b
    let j : Fin (p + q) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := by
      intro heq
      have hv := congrArg Fin.val heq
      by_cases hi0 : i.val = 0 <;> simp only [j, hi0, ↓reduceIte] at hv <;> omega
    calc mixedMul X i a b
        = mixedMul X i (mixedMul X j (mixedUnit X j) a) (mixedMul X j b (mixedUnit X j)) := by
          rw [mixedMul_unit_left X j, mixedMul_unit_right X j]
      _ = mixedMul X j (mixedMul X i (mixedUnit X j) b) (mixedMul X i a (mixedUnit X j)) :=
          mixedMul_interchange X hij _ _ _ _
      _ = mixedMul X j b a := by
          rw [← hunit i j, mixedMul_unit_left X i, mixedMul_unit_right X i]
      _ = mixedMul X i b a := (hmul i j b a).symm
  refine ⟨hunit, hmul, hcomm, fun i a b => ?_⟩
  by_cases hi : i.val < p
  · exact mixedMul_tau_triv X i hi a b
  · have hge : p ≤ i.val := by omega
    rw [mixedMul_tau_sign X i hge a b, hcomm i]

private inductive S3Elem where
  | id | t12 | t23 | t13 | c123 | c132

private def s3Mul : S3Elem → S3Elem → S3Elem
  | .id, x => x
  | x, .id => x
  | .t12, .t12 => .id
  | .t12, .t23 => .c123
  | .t12, .t13 => .c132
  | .t12, .c123 => .t23
  | .t12, .c132 => .t13
  | .t23, .t12 => .c132
  | .t23, .t23 => .id
  | .t23, .t13 => .c123
  | .t23, .c123 => .t13
  | .t23, .c132 => .t12
  | .t13, .t12 => .c123
  | .t13, .t23 => .c132
  | .t13, .t13 => .id
  | .t13, .c123 => .t12
  | .t13, .c132 => .t23
  | .c123, .t12 => .t13
  | .c123, .t23 => .t12
  | .c123, .t13 => .t23
  | .c123, .c123 => .c132
  | .c123, .c132 => .id
  | .c132, .t12 => .t23
  | .c132, .t23 => .t13
  | .c132, .t13 => .t12
  | .c132, .c123 => .id
  | .c132, .c132 => .c123

private def s3Inv : S3Elem → S3Elem
  | .id => .id
  | .t12 => .t12
  | .t23 => .t23
  | .t13 => .t13
  | .c123 => .c132
  | .c132 => .c123

private def s3AntiInvGroup : AntiInvGroup where
  Carrier := S3Elem
  mul := s3Mul
  one := .id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  tau := s3Inv
  tau_invol := fun a => by cases a <;> rfl
  tau_one := rfl
  tau_mul := fun a b => by cases a <;> cases b <;> rfl
  inv := s3Inv
  mul_left_inv := fun a => by cases a <;> rfl
  mul_right_inv := fun a => by cases a <;> rfl

/-! ### Section 4: Part 3 — Equivariant Segal–Shimakawa `Γ_G`-Space Recognition -/

private theorem PointedGMap.ext {G : FinGroup} {S T : FinPointedGSet G}
    {f g : PointedGMap S T} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  congr 1; funext x; exact h x

private def threePointedGSet (G : FinGroup) : FinPointedGSet G where
  card := 3
  act := fun _ x => x
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl

private def charProjTriv (G : FinGroup) (n : Nat) (k : Fin n) :
    PointedGMap { card := n, act := fun _ x => x, act_one := fun _ => rfl, act_mul := fun _ _ _ => rfl }
      (unitPointedGSet G) where
  toFun := fun x => match x with
    | none => none
    | some y => if y = k then some ⟨0, Nat.zero_lt_one⟩ else none
  map_none := rfl
  map_act := fun _ _ => by simp only [unitPointedGSet]; split <;> rfl

private theorem part3_extract {G : FinGroup} (F : SpecialGammaGSpace G) :
    (∀ a b c, gammaAdd F (gammaAdd F a b) c = gammaAdd F a (gammaAdd F b c)) ∧
    (∀ a, gammaAdd F (gammaZero F) a = a) ∧
    (∀ a, gammaAdd F a (gammaZero F) = a) ∧
    (∀ a b, gammaAdd F a b = gammaAdd F b a) ∧
    (∀ g, (F.obj (unitPointedGSet G)).act g (gammaZero F) = gammaZero F) ∧
    (∀ g a b, (F.obj (unitPointedGSet G)).act g (gammaAdd F a b) =
      gammaAdd F ((F.obj (unitPointedGSet G)).act g a) ((F.obj (unitPointedGSet G)).act g b)) := by
  let p2_0 : PointedGMap (twoPointedGSet G) (unitPointedGSet G) := charProjTriv G 2 ⟨0, by decide⟩
  let p2_1 : PointedGMap (twoPointedGSet G) (unitPointedGSet G) := charProjTriv G 2 ⟨1, by decide⟩
  let p3_0 : PointedGMap (threePointedGSet G) (unitPointedGSet G) := charProjTriv G 3 ⟨0, by decide⟩
  let p3_1 : PointedGMap (threePointedGSet G) (unitPointedGSet G) := charProjTriv G 3 ⟨1, by decide⟩
  let p3_2 : PointedGMap (threePointedGSet G) (unitPointedGSet G) := charProjTriv G 3 ⟨2, by decide⟩
  have hp2_0 : ∀ x, F.segal (twoPointedGSet G) x ⟨0, Nat.zero_lt_succ 1⟩ = F.map p2_0 x :=
    F.segal_char (twoPointedGSet G) ⟨0, Nat.zero_lt_succ 1⟩ p2_0 (fun _ => rfl)
  have hp2_1 : ∀ x, F.segal (twoPointedGSet G) x ⟨1, Nat.lt_succ_self 1⟩ = F.map p2_1 x :=
    F.segal_char (twoPointedGSet G) ⟨1, Nat.lt_succ_self 1⟩ p2_1 (fun _ => rfl)
  have hp3_0 : ∀ x, F.segal (threePointedGSet G) x ⟨0, Nat.zero_lt_succ 2⟩ = F.map p3_0 x :=
    F.segal_char (threePointedGSet G) ⟨0, Nat.zero_lt_succ 2⟩ p3_0 (fun _ => rfl)
  have hp3_1 : ∀ x, F.segal (threePointedGSet G) x ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ = F.map p3_1 x :=
    F.segal_char (threePointedGSet G) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ p3_1 (fun _ => rfl)
  have hp3_2 : ∀ x, F.segal (threePointedGSet G) x ⟨2, Nat.lt_succ_self 2⟩ = F.map p3_2 x :=
    F.segal_char (threePointedGSet G) ⟨2, Nat.lt_succ_self 2⟩ p3_2 (fun _ => rfl)
  have hpt0 : ∀ y : (F.obj (zeroPointedGSet G)).Carrier,
      y = F.segalInv (zeroPointedGSet G) Fin.elim0 := by
    intro y
    rw [← F.segal_left_inv (zeroPointedGSet G) y]
    congr 1; funext k; exact Fin.elim0 k
  -- Commutativity
  have hcomm : ∀ a b, gammaAdd F a b = gammaAdd F b a := by
    intro a b
    let swap2 : PointedGMap (twoPointedGSet G) (twoPointedGSet G) :=
      { toFun := fun x => match x with
          | none => none
          | some ⟨0, _⟩ => some ⟨1, Nat.lt_succ_self 1⟩
          | some ⟨1, _⟩ => some ⟨0, Nat.zero_lt_succ 1⟩
        map_none := rfl
        map_act := fun _ ⟨k, hk⟩ => by match k, hk with | 0, _ => rfl | 1, _ => rfl }
    let z := F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then a else b)
    have hsw : F.map swap2 z = F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then b else a) := by
      rw [← F.segal_left_inv (twoPointedGSet G) (F.map swap2 z)]
      congr 1; funext ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        rw [hp2_0, ← F.map_comp]
        have heq : PointedGMap.comp p2_0 swap2 = p2_1 := by
          apply PointedGMap.ext; intro x
          match x with | none => rfl | some ⟨0, _⟩ => rfl | some ⟨1, _⟩ => rfl
        rw [heq, ← hp2_1, F.segal_right_inv]; rfl
      | 1, _ =>
        rw [hp2_1, ← F.map_comp]
        have heq : PointedGMap.comp p2_1 swap2 = p2_0 := by
          apply PointedGMap.ext; intro x
          match x with | none => rfl | some ⟨0, _⟩ => rfl | some ⟨1, _⟩ => rfl
        rw [heq, ← hp2_0, F.segal_right_inv]; rfl
    simp only [gammaAdd, ← hsw, ← F.map_comp]
    congr 1; apply PointedGMap.ext; intro x
    match x with | none => rfl | some ⟨0, _⟩ => rfl | some ⟨1, _⟩ => rfl
  -- Right unit
  have hadd_zero : ∀ a, gammaAdd F a (gammaZero F) = a := by
    intro a
    let incl0 : PointedGMap (unitPointedGSet G) (twoPointedGSet G) :=
      { toFun := fun x => match x with | none => none | some _ => some ⟨0, Nat.zero_lt_succ 1⟩
        map_none := rfl
        map_act := fun _ _ => rfl }
    let toZero : PointedGMap (unitPointedGSet G) (zeroPointedGSet G) :=
      { toFun := fun _ => none
        map_none := rfl
        map_act := fun _ _ => rfl }
    have hi : F.map incl0 a = F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then a else gammaZero F) := by
      rw [← F.segal_left_inv (twoPointedGSet G) (F.map incl0 a)]
      congr 1; funext ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        rw [hp2_0, ← F.map_comp]
        have heq : PointedGMap.comp p2_0 incl0 = PointedGMap.id (unitPointedGSet G) := by
          apply PointedGMap.ext; intro x
          match x with | none => rfl | some ⟨0, _⟩ => rfl
        rw [heq, F.map_id]; rfl
      | 1, _ =>
        rw [hp2_1, ← F.map_comp]
        have heq : PointedGMap.comp p2_1 incl0 = PointedGMap.comp (zeroToOneMap G) toZero := by
          apply PointedGMap.ext; intro x; cases x <;> rfl
        rw [heq, F.map_comp, hpt0 (F.map toZero a)]
        rfl
    simp only [gammaAdd, ← hi, ← F.map_comp]
    have heq : PointedGMap.comp (fold2Map G) incl0 = PointedGMap.id (unitPointedGSet G) := by
      apply PointedGMap.ext; intro x
      match x with | none => rfl | some ⟨0, _⟩ => rfl
    rw [heq, F.map_id]
  -- Left unit
  have hzero_add : ∀ a, gammaAdd F (gammaZero F) a = a := fun a =>
    (hcomm (gammaZero F) a).trans (hadd_zero a)
  -- Associativity
  have hassoc : ∀ a b c, gammaAdd F (gammaAdd F a b) c = gammaAdd F a (gammaAdd F b c) := by
    intro a b c
    let v3 : Fin 3 → (F.obj (unitPointedGSet G)).Carrier :=
      fun k => if k.val = 0 then a else if k.val = 1 then b else c
    let z := F.segalInv (threePointedGSet G) v3
    let leftFold : PointedGMap (threePointedGSet G) (twoPointedGSet G) :=
      { toFun := fun x => match x with
          | none => none
          | some ⟨0, _⟩ => some ⟨0, Nat.zero_lt_succ 1⟩
          | some ⟨1, _⟩ => some ⟨0, Nat.zero_lt_succ 1⟩
          | some ⟨2, _⟩ => some ⟨1, Nat.lt_succ_self 1⟩
        map_none := rfl
        map_act := fun _ ⟨k, hk⟩ => by match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl }
    let rightFold : PointedGMap (threePointedGSet G) (twoPointedGSet G) :=
      { toFun := fun x => match x with
          | none => none
          | some ⟨0, _⟩ => some ⟨0, Nat.zero_lt_succ 1⟩
          | some ⟨1, _⟩ => some ⟨1, Nat.lt_succ_self 1⟩
          | some ⟨2, _⟩ => some ⟨1, Nat.lt_succ_self 1⟩
        map_none := rfl
        map_act := fun _ ⟨k, hk⟩ => by match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl }
    let drop2 : PointedGMap (threePointedGSet G) (twoPointedGSet G) :=
      { toFun := fun x => match x with
          | none => none
          | some ⟨0, _⟩ => some ⟨0, Nat.zero_lt_succ 1⟩
          | some ⟨1, _⟩ => some ⟨1, Nat.lt_succ_self 1⟩
          | some ⟨2, _⟩ => none
        map_none := rfl
        map_act := fun _ ⟨k, hk⟩ => by match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl }
    let drop0 : PointedGMap (threePointedGSet G) (twoPointedGSet G) :=
      { toFun := fun x => match x with
          | none => none
          | some ⟨0, _⟩ => none
          | some ⟨1, _⟩ => some ⟨0, Nat.zero_lt_succ 1⟩
          | some ⟨2, _⟩ => some ⟨1, Nat.lt_succ_self 1⟩
        map_none := rfl
        map_act := fun _ ⟨k, hk⟩ => by match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl }
    have hdrop2 : F.map drop2 z = F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then a else b) := by
      rw [← F.segal_left_inv (twoPointedGSet G) (F.map drop2 z)]
      congr 1; funext ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        rw [hp2_0, ← F.map_comp]
        have heq : PointedGMap.comp p2_0 drop2 = p3_0 := by
          apply PointedGMap.ext; intro x
          match x with | none => rfl | some ⟨0, _⟩ => rfl | some ⟨1, _⟩ => rfl | some ⟨2, _⟩ => rfl
        rw [heq, ← hp3_0]; exact congrFun (F.segal_right_inv (threePointedGSet G) v3) ⟨0, Nat.zero_lt_succ 2⟩
      | 1, _ =>
        rw [hp2_1, ← F.map_comp]
        have heq : PointedGMap.comp p2_1 drop2 = p3_1 := by
          apply PointedGMap.ext; intro x
          match x with | none => rfl | some ⟨0, _⟩ => rfl | some ⟨1, _⟩ => rfl | some ⟨2, _⟩ => rfl
        rw [heq, ← hp3_1]; exact congrFun (F.segal_right_inv (threePointedGSet G) v3) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
    have hdrop0 : F.map drop0 z = F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then b else c) := by
      rw [← F.segal_left_inv (twoPointedGSet G) (F.map drop0 z)]
      congr 1; funext ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        rw [hp2_0, ← F.map_comp]
        have heq : PointedGMap.comp p2_0 drop0 = p3_1 := by
          apply PointedGMap.ext; intro x
          match x with | none => rfl | some ⟨0, _⟩ => rfl | some ⟨1, _⟩ => rfl | some ⟨2, _⟩ => rfl
        rw [heq, ← hp3_1]; exact congrFun (F.segal_right_inv (threePointedGSet G) v3) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
      | 1, _ =>
        rw [hp2_1, ← F.map_comp]
        have heq : PointedGMap.comp p2_1 drop0 = p3_2 := by
          apply PointedGMap.ext; intro x
          match x with | none => rfl | some ⟨0, _⟩ => rfl | some ⟨1, _⟩ => rfl | some ⟨2, _⟩ => rfl
        rw [heq, ← hp3_2]; exact congrFun (F.segal_right_inv (threePointedGSet G) v3) ⟨2, Nat.lt_succ_self 2⟩
    have hL : F.map leftFold z =
        F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then gammaAdd F a b else c) := by
      rw [← F.segal_left_inv (twoPointedGSet G) (F.map leftFold z)]
      congr 1; funext ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        rw [hp2_0, ← F.map_comp]
        simp only [gammaAdd, ← hdrop2, ← F.map_comp]
        congr 1; apply PointedGMap.ext; intro x
        match x with | none => rfl | some ⟨0, _⟩ => rfl | some ⟨1, _⟩ => rfl | some ⟨2, _⟩ => rfl
      | 1, _ =>
        rw [hp2_1, ← F.map_comp]
        have heq : PointedGMap.comp p2_1 leftFold = p3_2 := by
          apply PointedGMap.ext; intro x
          match x with | none => rfl | some ⟨0, _⟩ => rfl | some ⟨1, _⟩ => rfl | some ⟨2, _⟩ => rfl
        rw [heq, ← hp3_2]; exact congrFun (F.segal_right_inv (threePointedGSet G) v3) ⟨2, Nat.lt_succ_self 2⟩
    have hR : F.map rightFold z =
        F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then a else gammaAdd F b c) := by
      rw [← F.segal_left_inv (twoPointedGSet G) (F.map rightFold z)]
      congr 1; funext ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        rw [hp2_0, ← F.map_comp]
        have heq : PointedGMap.comp p2_0 rightFold = p3_0 := by
          apply PointedGMap.ext; intro x
          match x with | none => rfl | some ⟨0, _⟩ => rfl | some ⟨1, _⟩ => rfl | some ⟨2, _⟩ => rfl
        rw [heq, ← hp3_0]; exact congrFun (F.segal_right_inv (threePointedGSet G) v3) ⟨0, Nat.zero_lt_succ 2⟩
      | 1, _ =>
        rw [hp2_1, ← F.map_comp]
        simp only [gammaAdd, ← hdrop0, ← F.map_comp]
        congr 1; apply PointedGMap.ext; intro x
        match x with | none => rfl | some ⟨0, _⟩ => rfl | some ⟨1, _⟩ => rfl | some ⟨2, _⟩ => rfl
    change F.map (fold2Map G) (F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then gammaAdd F a b else c)) =
      F.map (fold2Map G) (F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then a else gammaAdd F b c))
    rw [← hL, ← hR, ← F.map_comp, ← F.map_comp]
    congr 1; apply PointedGMap.ext; intro x
    match x with | none => rfl | some ⟨0, _⟩ => rfl | some ⟨1, _⟩ => rfl | some ⟨2, _⟩ => rfl
  -- G-equivariance of zero and add
  have hact_zero : ∀ g, (F.obj (unitPointedGSet G)).act g (gammaZero F) = gammaZero F := by
    intro g
    simp only [gammaZero]
    rw [← F.map_act, hpt0 ((F.obj (zeroPointedGSet G)).act g _)]
  have hact_add : ∀ g a b, (F.obj (unitPointedGSet G)).act g (gammaAdd F a b) =
      gammaAdd F ((F.obj (unitPointedGSet G)).act g a) ((F.obj (unitPointedGSet G)).act g b) := by
    intro g a b
    let z := F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then a else b)
    have hact_z : (F.obj (twoPointedGSet G)).act g z =
        F.segalInv (twoPointedGSet G) (fun k =>
          if k.val = 0 then (F.obj (unitPointedGSet G)).act g a
          else (F.obj (unitPointedGSet G)).act g b) := by
      rw [← F.segal_left_inv (twoPointedGSet G) ((F.obj (twoPointedGSet G)).act g z)]
      congr 1; funext ⟨k, hk⟩
      rw [F.segal_act]
      change (F.obj (unitPointedGSet G)).act g (F.segal (twoPointedGSet G) z ⟨k, hk⟩) = _
      rw [F.segal_right_inv]
      match k, hk with | 0, _ => rfl | 1, _ => rfl
    simp only [gammaAdd]
    rw [← F.map_act, hact_z]
  exact ⟨hassoc, hzero_add, hadd_zero, hcomm, hact_zero, hact_add⟩

/-! ### Section 5: Part 3 Converse — Constructing `SpecialGammaGSpace G` from `CommGMonoid G` -/

private def finSum {G : FinGroup} (M : CommGMonoid G) : (n : Nat) → (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | n + 1, f => M.add (finSum M n (fun i => f ⟨i.val, by omega⟩)) (f ⟨n, by omega⟩)

private theorem finSum_zero {G : FinGroup} (M : CommGMonoid G) (n : Nat)
    (f : Fin n → M.Carrier) (hf : ∀ i, f i = M.zero) : finSum M n f = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum, ih (fun i => f ⟨i.val, by omega⟩) (fun i => hf _), hf, M.zero_add]

private theorem finSum_add {G : FinGroup} (M : CommGMonoid G) (n : Nat)
    (f h : Fin n → M.Carrier) :
    finSum M n (fun i => M.add (f i) (h i)) = M.add (finSum M n f) (finSum M n h) := by
  induction n with
  | zero => exact (M.zero_add M.zero).symm
  | succ n ih =>
    simp only [finSum, ih]
    let h' : Fin n → M.Carrier := fun i => h ⟨i.val, by omega⟩
    rw [M.add_assoc, M.add_assoc, ← M.add_assoc (finSum M n h'),
        M.add_comm (finSum M n h') (f ⟨n, by omega⟩), M.add_assoc (f ⟨n, by omega⟩),
        ← M.add_assoc]

private theorem finSum_act {G : FinGroup} (M : CommGMonoid G) (n : Nat) (g : G.Carrier)
    (f : Fin n → M.Carrier) :
    M.act g (finSum M n f) = finSum M n (fun i => M.act g (f i)) := by
  induction n with
  | zero => exact M.act_zero g
  | succ n ih =>
    simp only [finSum, M.act_add, ih]

private theorem finSum_single {G : FinGroup} (M : CommGMonoid G) {n : Nat}
    (k : Fin n) (f : Fin n → M.Carrier) (hf : ∀ i : Fin n, i ≠ k → f i = M.zero) :
    finSum M n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    by_cases hk : k.val = n
    · have hke : k = ⟨n, by omega⟩ := Fin.ext hk
      have hpre : finSum M n (fun i => f ⟨i.val, by omega⟩) = M.zero :=
        finSum_zero M n _ (fun i => hf ⟨i.val, by omega⟩ (fun heq => by
          have hv : i.val = k.val := congrArg Fin.val heq
          omega))
      rw [finSum, hpre, M.zero_add, hke]
    · have hklt : k.val < n := by omega
      have hlast : f ⟨n, by omega⟩ = M.zero :=
        hf ⟨n, by omega⟩ (fun heq => hk (congrArg Fin.val heq).symm)
      simp only [finSum, hlast, M.add_zero]
      exact ih ⟨k.val, hklt⟩ (fun i => f ⟨i.val, by omega⟩) (fun i hi =>
        hf ⟨i.val, by omega⟩ (fun heq => hi (Fin.ext (congrArg (Fin.val (n := n + 1)) heq))))

private theorem finSum_comm {G : FinGroup} (M : CommGMonoid G) (m n : Nat)
    (f : Fin m → Fin n → M.Carrier) :
    finSum M m (fun i => finSum M n (fun j => f i j)) =
    finSum M n (fun j => finSum M m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero M n _ (fun _ => rfl)).symm
  | succ m ih =>
    simp only [finSum, ih, ← finSum_add]

private theorem finSum_bij {G : FinGroup} (M : CommGMonoid G) {n : Nat}
    (σ τ : Fin n → Fin n) (hL : ∀ i, τ (σ i) = i) (hR : ∀ j, σ (τ j) = j)
    (f : Fin n → M.Carrier) :
    finSum M n (fun i => f (σ i)) = finSum M n f := by
  calc finSum M n (fun i => f (σ i))
      = finSum M n (fun i => finSum M n (fun j => if σ i = j then f j else M.zero)) := by
        congr 1; funext i
        symm
        have hs := finSum_single M (σ i) (fun j => if σ i = j then f j else M.zero) (fun j hj => by
          have hne : σ i ≠ j := fun h => hj h.symm
          simp only [hne, ↓reduceIte])
        simp only [↓reduceIte] at hs
        exact hs
    _ = finSum M n (fun j => finSum M n (fun i => if σ i = j then f j else M.zero)) :=
        finSum_comm M n n _
    _ = finSum M n f := by
        congr 1; funext j
        have hs := finSum_single M (τ j) (fun i => if σ i = j then f j else M.zero) (fun i hi => by
          have hne : σ i ≠ j := fun h => hi (by rw [← hL i, h])
          simp only [hne, ↓reduceIte])
        simp only [hR j, ↓reduceIte] at hs
        exact hs

private def gammaOfCommGMonoid {G : FinGroup} (M : CommGMonoid G) : SpecialGammaGSpace G where
  obj := fun T =>
    { Carrier := Fin T.card → M.Carrier
      act := fun g φ k => M.act g (φ (T.act (G.inv g) k))
      act_one := fun φ => by
        funext k
        have h1 : G.inv G.one = G.one := by
          calc G.inv G.one = G.mul (G.inv G.one) G.one := (G.mul_one _).symm
            _ = G.one := G.mul_left_inv G.one
        rw [h1, T.act_one, M.act_one]
      act_mul := fun g h φ => by
        funext k
        have hinv : G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
          have h1 : G.mul (G.mul (G.inv h) (G.inv g)) (G.mul g h) = G.one := by
            rw [G.mul_assoc, ← G.mul_assoc (G.inv g) g h, G.mul_left_inv, G.one_mul, G.mul_left_inv]
          calc G.inv (G.mul g h)
              = G.mul G.one (G.inv (G.mul g h)) := (G.one_mul _).symm
            _ = G.mul (G.mul (G.mul (G.inv h) (G.inv g)) (G.mul g h)) (G.inv (G.mul g h)) := by rw [h1]
            _ = G.mul (G.mul (G.inv h) (G.inv g)) (G.mul (G.mul g h) (G.inv (G.mul g h))) := G.mul_assoc _ _ _
            _ = G.mul (G.mul (G.inv h) (G.inv g)) G.one := by rw [G.mul_right_inv]
            _ = G.mul (G.inv h) (G.inv g) := G.mul_one _
        rw [hinv, T.act_mul, M.act_mul] }
  map := fun {S T} f φ j =>
    finSum M S.card (fun i => if f.toFun (some i) = some j then φ i else M.zero)
  map_id := fun {S} φ => by
    funext j
    have hs := finSum_single M j (fun i => if (some i : Option (Fin S.card)) = some j then φ i else M.zero)
      (fun i hi => by
        have hne : (some i : Option (Fin S.card)) ≠ some j := fun h => hi (Option.some.inj h)
        simp only [hne, ↓reduceIte])
    simp only [↓reduceIte] at hs
    exact hs
  map_comp := fun {R S T} f e φ => by
    funext l
    change finSum M R.card (fun i => if f.toFun (e.toFun (some i)) = some l then φ i else M.zero) =
      finSum M S.card (fun k => if f.toFun (some k) = some l then
        finSum M R.card (fun i => if e.toFun (some i) = some k then φ i else M.zero) else M.zero)
    have hinner : ∀ k : Fin S.card,
        (if f.toFun (some k) = some l then
          finSum M R.card (fun i => if e.toFun (some i) = some k then φ i else M.zero) else M.zero) =
        finSum M R.card (fun i =>
          if f.toFun (some k) = some l then (if e.toFun (some i) = some k then φ i else M.zero) else M.zero) := by
      intro k
      by_cases hk : f.toFun (some k) = some l
      · simp only [hk, ↓reduceIte]
      · simp only [hk, ↓reduceIte]
        exact (finSum_zero M R.card _ (fun _ => rfl)).symm
    simp only [hinner]
    rw [finSum_comm]
    congr 1; funext i
    cases he : e.toFun (some i) with
    | none =>
      rw [f.map_none]
      symm
      exact finSum_zero M S.card _ (fun k => by
        by_cases hk : f.toFun (some k) = some l <;> simp only [hk, ↓reduceIte, reduceCtorEq])
    | some k0 =>
      symm
      have hs := finSum_single M k0
        (fun k => if f.toFun (some k) = some l then
          (if (some k0 : Option (Fin S.card)) = some k then φ i else M.zero) else M.zero)
        (fun k hk => by
          have hne : (some k0 : Option (Fin S.card)) ≠ some k := fun h => hk (Option.some.inj h).symm
          by_cases hf : f.toFun (some k) = some l <;> simp only [hf, hne, ↓reduceIte])
      simp only [↓reduceIte] at hs
      exact hs
  map_act := fun {S T} f g φ => by
    funext j
    change finSum M S.card (fun i => if f.toFun (some i) = some j then M.act g (φ (S.act (G.inv g) i)) else M.zero) =
      M.act g (finSum M S.card (fun i => if f.toFun (some i) = some (T.act (G.inv g) j) then φ i else M.zero))
    rw [finSum_act]
    have hact_eq : ∀ i : Fin S.card,
        (f.toFun (some (S.act g i)) = some j ↔ f.toFun (some i) = some (T.act (G.inv g) j)) := by
      intro i
      rw [f.map_act]
      cases hfi : f.toFun (some i) with
      | none =>
        simp only [Option.map_none]
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      | some y =>
        simp only [Option.map_some]
        constructor
        · intro h
          have hy := Option.some.inj h
          rw [← hy, ← T.act_mul, G.mul_left_inv, T.act_one]
        · intro h
          have hy := Option.some.inj h
          rw [hy, ← T.act_mul, G.mul_right_inv, T.act_one]
    have hbij := finSum_bij M (S.act g) (S.act (G.inv g))
      (fun i => by rw [← S.act_mul, G.mul_left_inv, S.act_one])
      (fun i => by rw [← S.act_mul, G.mul_right_inv, S.act_one])
      (fun i => if f.toFun (some i) = some j then M.act g (φ (S.act (G.inv g) i)) else M.zero)
    rw [← hbij]
    congr 1; funext i
    have hinv_cancel : S.act (G.inv g) (S.act g i) = i := by
      rw [← S.act_mul, G.mul_left_inv, S.act_one]
    rw [hinv_cancel]
    by_cases h1 : f.toFun (some (S.act g i)) = some j
    · have h2 := (hact_eq i).mp h1
      simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ f.toFun (some i) = some (T.act (G.inv g) j) := fun h => h1 ((hact_eq i).mpr h)
      simp only [h1, h2, ↓reduceIte, M.act_zero]
  segal := fun T φ k _ => φ k
  segalInv := fun T v k => v k ⟨0, Nat.zero_lt_one⟩
  segal_left_inv := fun _ _ => rfl
  segal_right_inv := fun _ v => by
    funext k ⟨j, hj⟩
    match j, hj with | 0, _ => rfl
  segal_act := fun _ _ _ _ => rfl
  segal_char := fun T k p hp φ => by
    funext ⟨j, hj⟩
    match j, hj with
    | 0, _ =>
      symm
      have hs := finSum_single M k
        (fun i => if p.toFun (some i) = some ⟨0, Nat.zero_lt_one⟩ then φ i else M.zero)
        (fun i hi => by
          rw [hp i]
          simp only [hi, ↓reduceIte, reduceCtorEq])
      rw [hp k] at hs
      simp only [↓reduceIte] at hs
      exact hs

/-! ### Section 6: Final Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_369984.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1A
    intro X
    exact ⟨segalMap_tau X.sSet, segal_mul_assoc X, segal_one_mul X, segal_mul_one X,
           segal_tau_unit X, segal_tau_mul X⟩
  · -- Part 1B
    intro M
    refine ⟨realNerveSegal M, ?_, ?_⟩
    · refine ⟨fun a _ => a, fun v => v ⟨0, by omega⟩, fun _ => rfl, fun v => ?_, ?_, ?_, ?_⟩
      · funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
      · funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
      · intro a b; funext ⟨k, hk⟩
        match k, hk with
        | 0, _ =>
          change M.mul a b = M.mul (M.mul M.one a) b
          rw [M.one_mul]
      · intro a; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
    · intro Y ⟨toG, invG, hL, hR, h1, hm, ht⟩
      exact realNerve_unique M Y toG invG hL hR h1 hm ht
  · -- Part 1C
    exact part1C_sigma_loop
  · -- Part 2A
    exact part2A_eckmann_hilton
  · -- Part 2B
    refine ⟨fun X a b => mixedMul_tau_triv X ⟨0, by omega⟩ (by omega) a b,
            fun X a b => mixedMul_tau_sign X ⟨0, by omega⟩ (by omega) a b, ?_⟩
    refine ⟨s3AntiInvGroup, ⟨.t12, .t23, by intro h; cases h⟩, realNerveSegal s3AntiInvGroup.toAntiInvMonoid,
      fun a _ => a, fun v => v ⟨0, by omega⟩, fun _ => rfl, fun v => ?_, ?_, ?_, ?_⟩
    · funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
    · funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
    · intro a b; funext ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        change s3Mul a b = s3Mul (s3Mul .id a) b
        cases a <;> rfl
    · intro a; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
  · -- Part 3
    intro G
    refine ⟨fun F => part3_extract F, fun M => ?_⟩
    refine ⟨gammaOfCommGMonoid M, fun a _ => a, fun v => v ⟨0, Nat.zero_lt_one⟩,
      fun _ => rfl, fun v => ?_, ?_, ?_, ?_⟩
    · funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
    · funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
    · intro a b; funext ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        change M.add a b = M.add (M.add M.zero a) b
        rw [M.zero_add]
    · intro g a; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
