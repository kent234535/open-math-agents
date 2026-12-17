import OMAStatements.S_mo_101104

namespace OMA

open OMA.S_mo_101104

/-!
# Proof of `mo-101104`

Complete first-principles proof of:
1. Crystallographic group extension laws (`Γ = Λ ×_ω G`, normal lattice `Λ ◁ Γ`, conjugation).
2. Contragredient dual action on `Λ̂` and Mackey projective 2-cocycle on `G_χ`.
3. Induced `|G| × |G|` matrix representation `Ind_Λ^Γ(χ)`, Fourier convolution theorem,
   and orbit trace formula.
4. Non-splitting and nontrivial Mackey multiplier on the plane crystallographic group `pg`.
-/

section AlgHelpers

private theorem lat_add_zero (L : Lattice) (a : L.Carrier) : L.add a L.zero = a := by
  rw [L.add_comm, L.zero_add]

private theorem lat_neg_add (L : Lattice) (a : L.Carrier) : L.add (L.neg a) a = L.zero := by
  rw [L.add_comm, L.add_neg]

private theorem lat_add_left_cancel (L : Lattice) {a b c : L.Carrier}
    (h : L.add a b = L.add a c) : b = c := by
  have h1 := congrArg (fun x => L.add (L.neg a) x) h
  rw [← L.add_assoc, ← L.add_assoc, lat_neg_add, L.zero_add, L.zero_add] at h1
  exact h1

private theorem cryst_act_neg (D : CrystData) (g : D.G.Carrier) (u : D.L.Carrier) :
    D.act g (D.L.neg u) = D.L.neg (D.act g u) := by
  apply lat_add_left_cancel D.L (a := D.act g u)
  rw [← D.act_add, D.L.add_neg, D.act_zero, D.L.add_neg]

private theorem fg_mul_left_cancel (G : FinGroup) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (fun x => G.mul (G.inv a) x) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem fg_mul_right_cancel (G : FinGroup) {a b c : G.Carrier}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

private theorem fg_inv_one (G : FinGroup) : G.inv G.one = G.one := by
  have h := G.mul_inv G.one
  rw [G.one_mul] at h
  exact h

private theorem fg_inv_inv (G : FinGroup) (a : G.Carrier) : G.inv (G.inv a) = a := by
  apply fg_mul_left_cancel G (a := G.inv a)
  rw [G.mul_inv, G.inv_mul]

private theorem fg_inv_mul_rev (G : FinGroup) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply fg_mul_left_cancel G (a := G.mul a b)
  rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b (G.inv b), G.mul_inv, G.one_mul, G.mul_inv]

private theorem cr_add_zero (R : CommRing1) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem cr_add_left_cancel (R : CommRing1) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (fun x => R.add (R.neg a) x) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_comm (R.neg a) a, R.add_neg,
      R.zero_add, R.zero_add] at h1
  exact h1

private theorem cr_mul_zero (R : CommRing1) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply cr_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, cr_add_zero]

private theorem cr_zero_mul (R : CommRing1) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, cr_mul_zero]

private theorem sumList_foldl_shift (R : CommRing1) {α : Type} (l : List α)
    (f : α → R.Carrier) (init : R.Carrier) :
    l.foldl (fun acc x => R.add acc (f x)) init = R.add init (sumList R l f) := by
  induction l generalizing init with
  | nil => exact (cr_add_zero R init).symm
  | cons a rest ih =>
    unfold sumList
    simp only [List.foldl_cons]
    rw [ih (R.add init (f a)), ih (R.add R.zero (f a)), R.zero_add, R.add_assoc]

private theorem sumList_cons (R : CommRing1) {α : Type} (a : α) (l : List α)
    (f : α → R.Carrier) :
    sumList R (a :: l) f = R.add (f a) (sumList R l f) := by
  unfold sumList
  simp only [List.foldl_cons, R.zero_add]
  exact sumList_foldl_shift R l f (f a)

private theorem sumList_append (R : CommRing1) {α : Type} (l₁ l₂ : List α)
    (f : α → R.Carrier) :
    sumList R (l₁ ++ l₂) f = R.add (sumList R l₁ f) (sumList R l₂ f) := by
  unfold sumList
  rw [List.foldl_append]
  exact sumList_foldl_shift R l₂ f _

private theorem sumList_map (R : CommRing1) {α β : Type} (l : List α)
    (g : α → β) (f : β → R.Carrier) :
    sumList R (l.map g) f = sumList R l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, sumList_cons, ih]

private theorem sumList_flatMap (R : CommRing1) {α β : Type} (l : List α)
    (g : α → List β) (f : β → R.Carrier) :
    sumList R (l.flatMap g) f = sumList R l (fun x => sumList R (g x) f) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, sumList_append, sumList_cons, ih]

private theorem sumList_congr (R : CommRing1) {α : Type} (l : List α)
    (f g : α → R.Carrier) (h : ∀ x, x ∈ l → f x = g x) :
    sumList R l f = sumList R l g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [sumList_cons, sumList_cons, h a (List.Mem.head _)]
    rw [ih (fun x hx => h x (List.Mem.tail _ hx))]

private theorem sumList_zero (R : CommRing1) {α : Type} (l : List α)
    (f : α → R.Carrier) (h : ∀ x, x ∈ l → f x = R.zero) :
    sumList R l f = R.zero := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [sumList_cons, h a (List.Mem.head _), R.zero_add]
    exact ih (fun x hx => h x (List.Mem.tail _ hx))

private theorem sumList_mul_left (R : CommRing1) {α : Type} (l : List α)
    (c : R.Carrier) (f : α → R.Carrier) :
    R.mul c (sumList R l f) = sumList R l (fun x => R.mul c (f x)) := by
  induction l with
  | nil => exact cr_mul_zero R c
  | cons a rest ih =>
    rw [sumList_cons, sumList_cons, R.left_distrib, ih]

private theorem sumList_mul_right (R : CommRing1) {α : Type} (l : List α)
    (c : R.Carrier) (f : α → R.Carrier) :
    R.mul (sumList R l f) c = sumList R l (fun x => R.mul (f x) c) := by
  rw [R.mul_comm, sumList_mul_left]
  exact sumList_congr R l _ _ (fun x _ => R.mul_comm c (f x))

private theorem sumList_add (R : CommRing1) {α : Type} (l : List α)
    (f g : α → R.Carrier) :
    sumList R l (fun x => R.add (f x) (g x)) = R.add (sumList R l f) (sumList R l g) := by
  induction l with
  | nil => exact (R.zero_add R.zero).symm
  | cons a rest ih =>
    rw [sumList_cons, sumList_cons, sumList_cons, ih]
    calc R.add (R.add (f a) (g a)) (R.add (sumList R rest f) (sumList R rest g))
        = R.add (f a) (R.add (g a) (R.add (sumList R rest f) (sumList R rest g))) :=
          R.add_assoc _ _ _
      _ = R.add (f a) (R.add (R.add (g a) (sumList R rest f)) (sumList R rest g)) := by
          rw [← R.add_assoc (g a)]
      _ = R.add (f a) (R.add (R.add (sumList R rest f) (g a)) (sumList R rest g)) := by
          rw [R.add_comm (g a)]
      _ = R.add (f a) (R.add (sumList R rest f) (R.add (g a) (sumList R rest g))) := by
          rw [R.add_assoc (sumList R rest f)]
      _ = R.add (R.add (f a) (sumList R rest f)) (R.add (g a) (sumList R rest g)) :=
          (R.add_assoc _ _ _).symm

private theorem sumList_swap (R : CommRing1) {α β : Type} (l₁ : List α) (l₂ : List β)
    (f : α → β → R.Carrier) :
    sumList R l₁ (fun x => sumList R l₂ (fun y => f x y)) =
    sumList R l₂ (fun y => sumList R l₁ (fun x => f x y)) := by
  induction l₁ with
  | nil =>
    exact (sumList_zero R l₂ _ (fun _ _ => rfl)).symm
  | cons a rest ih =>
    rw [sumList_cons, ih, ← sumList_add]
    exact sumList_congr R l₂ _ _ (fun y _ => (sumList_cons R a rest (fun x => f x y)).symm)

private theorem sumList_single (R : CommRing1) {α : Type} (l : List α)
    (hnodup : l.Nodup) (a : α) (hmem : a ∈ l) (f : α → R.Carrier)
    (hzero : ∀ x, x ∈ l → x ≠ a → f x = R.zero) :
    sumList R l f = f a := by
  induction l with
  | nil => cases hmem
  | cons b rest ih =>
    rw [List.nodup_cons] at hnodup
    cases hmem with
    | head =>
      rw [sumList_cons]
      have hrest : sumList R rest f = R.zero :=
        sumList_zero R rest f (fun x hx => hzero x (List.Mem.tail _ hx)
          (fun hxa => hnodup.1 (hxa ▸ hx)))
      rw [hrest, cr_add_zero]
    | tail _ hmem' =>
      have hba : b ≠ a := fun h => hnodup.1 (h ▸ hmem')
      rw [sumList_cons, hzero b (List.Mem.head _) hba, R.zero_add]
      exact ih hnodup.2 hmem' (fun x hx hxa => hzero x (List.Mem.tail _ hx) hxa)

end AlgHelpers

/-! ## Part 1: Crystallographic Group Extension Structure -/

section CrystExtension

private theorem crystMul_assoc (D : CrystData) (x y z : CrystElem D) :
    crystMul D (crystMul D x y) z = crystMul D x (crystMul D y z) := by
  cases x with | mk v₁ g₁ =>
  cases y with | mk v₂ g₂ =>
  cases z with | mk v₃ g₃ =>
  unfold crystMul
  refine Prod.ext ?_ (D.G.mul_assoc g₁ g₂ g₃)
  simp only [D.act_add, D.act_mul]
  let a := v₁
  let b := D.act g₁ v₂
  let c := D.act g₁ (D.act g₂ v₃)
  let w12 := D.cocycle g₁ g₂
  let w23 := D.act g₁ (D.cocycle g₂ g₃)
  let w1_23 := D.cocycle g₁ (D.G.mul g₂ g₃)
  let w12_3 := D.cocycle (D.G.mul g₁ g₂) g₃
  have hcoc : D.L.add w23 w1_23 = D.L.add w12_3 w12 := D.cocycle_id g₁ g₂ g₃
  calc D.L.add (D.L.add (D.L.add (D.L.add a b) w12) c) w12_3
      = D.L.add (D.L.add a b) (D.L.add (D.L.add w12 c) w12_3) := by
        rw [D.L.add_assoc (D.L.add a b), D.L.add_assoc (D.L.add a b)]
    _ = D.L.add (D.L.add a b) (D.L.add (D.L.add c w12) w12_3) := by
        rw [D.L.add_comm w12 c]
    _ = D.L.add (D.L.add a b) (D.L.add c (D.L.add w12 w12_3)) := by
        rw [D.L.add_assoc c w12 w12_3]
    _ = D.L.add (D.L.add a b) (D.L.add c (D.L.add w12_3 w12)) := by
        rw [D.L.add_comm w12 w12_3]
    _ = D.L.add (D.L.add a b) (D.L.add c (D.L.add w23 w1_23)) := by
        rw [← hcoc]
    _ = D.L.add (D.L.add a (D.L.add (D.L.add b c) w23)) w1_23 := by
        rw [D.L.add_assoc a b, ← D.L.add_assoc c w23, ← D.L.add_assoc b (D.L.add c w23),
            ← D.L.add_assoc b c w23, ← D.L.add_assoc a]

private theorem crystMul_one (D : CrystData) (x : CrystElem D) :
    crystMul D (crystOne D) x = x ∧ crystMul D x (crystOne D) = x := by
  cases x with | mk v g =>
  constructor
  · unfold crystMul crystOne
    refine Prod.ext ?_ (D.G.one_mul g)
    simp only [D.act_one, D.cocycle_one_left, D.L.zero_add, lat_add_zero]
  · unfold crystMul crystOne
    refine Prod.ext ?_ (D.G.mul_one g)
    simp only [D.act_zero, D.cocycle_one_right, lat_add_zero]

private theorem cocycle_act_inv (D : CrystData) (g : D.G.Carrier) :
    D.act g (D.cocycle (D.G.inv g) g) = D.cocycle g (D.G.inv g) := by
  have h := D.cocycle_id g (D.G.inv g) g
  rw [D.G.inv_mul, D.G.mul_inv, D.cocycle_one_right, D.cocycle_one_left,
      lat_add_zero, D.L.zero_add] at h
  exact h

private theorem crystMul_inv (D : CrystData) (x : CrystElem D) :
    crystMul D (crystInv D x) x = crystOne D ∧ crystMul D x (crystInv D x) = crystOne D := by
  cases x with | mk v g =>
  constructor
  · unfold crystMul crystInv crystOne
    refine Prod.ext ?_ (D.G.inv_mul g)
    simp only
    let a := D.act (D.G.inv g) v
    let w := D.cocycle (D.G.inv g) g
    change D.L.add (D.L.add (D.L.add (D.L.neg a) (D.L.neg w)) a) w = D.L.zero
    calc D.L.add (D.L.add (D.L.add (D.L.neg a) (D.L.neg w)) a) w
        = D.L.add (D.L.add (D.L.neg a) (D.L.add (D.L.neg w) a)) w := by rw [D.L.add_assoc (D.L.neg a)]
      _ = D.L.add (D.L.add (D.L.neg a) (D.L.add a (D.L.neg w))) w := by rw [D.L.add_comm (D.L.neg w) a]
      _ = D.L.add (D.L.add (D.L.add (D.L.neg a) a) (D.L.neg w)) w := by rw [← D.L.add_assoc]
      _ = D.L.add (D.L.add D.L.zero (D.L.neg w)) w := by rw [lat_neg_add]
      _ = D.L.add (D.L.neg w) w := by rw [D.L.zero_add]
      _ = D.L.zero := lat_neg_add D.L w
  · unfold crystMul crystInv crystOne
    refine Prod.ext ?_ (D.G.mul_inv g)
    simp only [D.act_add, cryst_act_neg, ← D.act_mul, D.G.mul_inv, D.act_one, cocycle_act_inv]
    let w := D.cocycle g (D.G.inv g)
    change D.L.add (D.L.add v (D.L.add (D.L.neg v) (D.L.neg w))) w = D.L.zero
    rw [← D.L.add_assoc v (D.L.neg v), D.L.add_neg, D.L.zero_add, lat_neg_add]

private theorem crystEmbed_mul (D : CrystData) (u v : D.L.Carrier) :
    crystEmbed D (D.L.add u v) = crystMul D (crystEmbed D u) (crystEmbed D v) := by
  unfold crystEmbed crystMul
  refine Prod.ext ?_ (D.G.one_mul D.G.one).symm
  simp only [D.act_one, D.cocycle_one_left, lat_add_zero]

private theorem crystConj (D : CrystData) (x : CrystElem D) (u : D.L.Carrier) :
    crystMul D (crystMul D x (crystEmbed D u)) (crystInv D x) = crystEmbed D (D.act x.2 u) := by
  cases x with | mk v g =>
  unfold crystMul crystEmbed crystInv
  refine Prod.ext ?_ (by simp only [D.G.mul_one, D.G.mul_inv])
  simp only [D.G.mul_one, D.cocycle_one_right, lat_add_zero,
             D.act_add, cryst_act_neg, ← D.act_mul, D.G.mul_inv, D.act_one, cocycle_act_inv]
  let a := D.act g u
  let w := D.cocycle g (D.G.inv g)
  change D.L.add (D.L.add (D.L.add v a) (D.L.add (D.L.neg v) (D.L.neg w))) w = a
  calc D.L.add (D.L.add (D.L.add v a) (D.L.add (D.L.neg v) (D.L.neg w))) w
      = D.L.add (D.L.add (D.L.add a v) (D.L.add (D.L.neg v) (D.L.neg w))) w := by
        rw [D.L.add_comm v a]
    _ = D.L.add (D.L.add a (D.L.add v (D.L.add (D.L.neg v) (D.L.neg w)))) w := by
        rw [D.L.add_assoc a v]
    _ = D.L.add (D.L.add a (D.L.add (D.L.add v (D.L.neg v)) (D.L.neg w))) w := by
        rw [← D.L.add_assoc v (D.L.neg v)]
    _ = D.L.add (D.L.add a (D.L.neg w)) w := by
        rw [D.L.add_neg, D.L.zero_add]
    _ = D.L.add a (D.L.add (D.L.neg w) w) := D.L.add_assoc _ _ _
    _ = a := by rw [lat_neg_add, lat_add_zero]

private theorem crystProj_ker (D : CrystData) (x : CrystElem D) :
    crystProj D x = D.G.one ↔ ∃ u, x = crystEmbed D u := by
  cases x with | mk v g =>
  constructor
  · intro h
    exact ⟨v, Prod.ext rfl h⟩
  · rintro ⟨u, hu⟩
    exact congrArg Prod.snd hu

end CrystExtension

/-! ## Part 2: Contragredient Dual Action & Mackey Little-Group Cocycle -/

section MackeyDual

private theorem charActVal_add (D : CrystData) (R : CommRing1) (χ : LatChar D.L R)
    (g : D.G.Carrier) (u v : D.L.Carrier) :
    charActVal D R g χ (D.L.add u v) =
    R.mul (charActVal D R g χ u) (charActVal D R g χ v) := by
  unfold charActVal
  rw [D.act_add, χ.val_add]

private theorem charActVal_mul (D : CrystData) (R : CommRing1) (χ : LatChar D.L R)
    (g₁ g₂ : D.G.Carrier) (v : D.L.Carrier) :
    charActVal D R (D.G.mul g₁ g₂) χ v =
    charActVal D R g₂ χ (D.act (D.G.inv g₁) v) := by
  unfold charActVal
  rw [fg_inv_mul_rev, D.act_mul]

private theorem charActVal_one (D : CrystData) (R : CommRing1) (χ : LatChar D.L R)
    (v : D.L.Carrier) :
    charActVal D R D.G.one χ v = χ.val v := by
  unfold charActVal
  rw [fg_inv_one, D.act_one]

private theorem mackeyCocycle_one (D : CrystData) (R : CommRing1) (χ : LatChar D.L R)
    (g : D.G.Carrier) :
    mackeyCocycle D R χ D.G.one g = R.one ∧ mackeyCocycle D R χ g D.G.one = R.one := by
  unfold mackeyCocycle
  rw [D.cocycle_one_left, D.cocycle_one_right, χ.val_zero]
  exact ⟨rfl, rfl⟩

private theorem mackeyCocycle_id (D : CrystData) (R : CommRing1) (χ : LatChar D.L R)
    (g₁ g₂ g₃ : D.G.Carrier)
    (hstab : ∀ v, charActVal D R (D.G.inv g₁) χ v = χ.val v) :
    R.mul (mackeyCocycle D R χ g₂ g₃) (mackeyCocycle D R χ g₁ (D.G.mul g₂ g₃)) =
    R.mul (mackeyCocycle D R χ (D.G.mul g₁ g₂) g₃) (mackeyCocycle D R χ g₁ g₂) := by
  unfold mackeyCocycle
  have hact : χ.val (D.act g₁ (D.cocycle g₂ g₃)) = χ.val (D.cocycle g₂ g₃) := by
    have h := hstab (D.cocycle g₂ g₃)
    unfold charActVal at h
    rw [fg_inv_inv] at h
    exact h
  rw [← hact, ← χ.val_add, D.cocycle_id g₁ g₂ g₃, χ.val_add]

end MackeyDual

/-! ## Part 3: Induced Representation, Fourier Convolution & Trace Formula -/

section InducedFourier

private theorem inducedMat_one (D : CrystData) (R : CommRing1) (χ : LatChar D.L R)
    (g₁ g₂ : D.G.Carrier) :
    inducedMat D R χ (crystOne D) g₁ g₂ = matId D R g₁ g₂ := by
  unfold inducedMat matId crystOne
  let _ : DecidableEq D.G.Carrier := D.G.decEq
  simp only [D.G.one_mul, D.cocycle_one_left, D.L.zero_add, D.act_zero, χ.val_zero]

private theorem inducedMat_mul (D : CrystData) (R : CommRing1) (χ : LatChar D.L R)
    (γ₁ γ₂ : CrystElem D) (g₁ g₃ : D.G.Carrier) :
    inducedMat D R χ (crystMul D γ₁ γ₂) g₁ g₃ =
    matMul D R (inducedMat D R χ γ₁) (inducedMat D R χ γ₂) g₁ g₃ := by
  cases γ₁ with | mk v₁ h₁ =>
  cases γ₂ with | mk v₂ h₂ =>
  unfold matMul
  let _ : DecidableEq D.G.Carrier := D.G.decEq
  have hsingle := sumList_single R D.G.elems D.G.nodup (D.G.mul h₂ g₃) (D.G.complete _)
    (fun g₂ => R.mul (inducedMat D R χ (v₁, h₁) g₁ g₂) (inducedMat D R χ (v₂, h₂) g₂ g₃))
    (fun g₂ _ hne => by
      unfold inducedMat
      simp only [if_neg hne, cr_mul_zero])
  rw [hsingle]
  unfold inducedMat crystMul
  by_cases h : g₁ = D.G.mul (D.G.mul h₁ h₂) g₃
  · have h' : g₁ = D.G.mul h₁ (D.G.mul h₂ g₃) := by rw [← D.G.mul_assoc]; exact h
    rw [if_pos h, if_pos h', if_pos rfl]
    have hinv' : D.G.inv (D.G.mul h₂ g₃) = D.G.mul (D.G.inv g₁) h₁ := by
      have h1 : D.G.mul (D.G.inv g₁) h₁ = D.G.inv (D.G.mul h₂ g₃) := by
        apply fg_mul_right_cancel D.G (c := D.G.mul h₂ g₃)
        rw [D.G.mul_assoc, ← h', D.G.inv_mul, D.G.inv_mul]
      exact h1.symm
    rw [hinv', D.act_mul, ← χ.val_add, ← D.act_add]
    congr 2
    rw [D.act_add]
    let a := v₁
    let b := D.act h₁ v₂
    let w12 := D.cocycle h₁ h₂
    let w12_3 := D.cocycle (D.G.mul h₁ h₂) g₃
    let w1_23 := D.cocycle h₁ (D.G.mul h₂ g₃)
    let w23 := D.act h₁ (D.cocycle h₂ g₃)
    have hcoc : D.L.add w23 w1_23 = D.L.add w12_3 w12 := D.cocycle_id h₁ h₂ g₃
    change D.L.add (D.L.add (D.L.add a b) w12) w12_3 =
           D.L.add (D.L.add a w1_23) (D.L.add b w23)
    calc D.L.add (D.L.add (D.L.add a b) w12) w12_3
        = D.L.add (D.L.add a b) (D.L.add w12 w12_3) := D.L.add_assoc _ _ _
      _ = D.L.add (D.L.add a b) (D.L.add w12_3 w12) := by rw [D.L.add_comm w12 w12_3]
      _ = D.L.add (D.L.add a b) (D.L.add w23 w1_23) := by rw [← hcoc]
      _ = D.L.add a (D.L.add b (D.L.add w23 w1_23)) := D.L.add_assoc _ _ _
      _ = D.L.add a (D.L.add (D.L.add b w23) w1_23) := by rw [← D.L.add_assoc b w23]
      _ = D.L.add a (D.L.add w1_23 (D.L.add b w23)) := by rw [D.L.add_comm (D.L.add b w23) w1_23]
      _ = D.L.add (D.L.add a w1_23) (D.L.add b w23) := (D.L.add_assoc _ _ _).symm
  · have h' : g₁ ≠ D.G.mul h₁ (D.G.mul h₂ g₃) := fun heq =>
      h (by rw [D.G.mul_assoc]; exact heq)
    rw [if_neg h, if_neg h', cr_zero_mul]

private theorem fourierTransform_conv (D : CrystData) (R : CommRing1) (χ : LatChar D.L R)
    (f₁ f₂ : GroupAlg D R) (g₁ g₃ : D.G.Carrier) :
    fourierTransform D R χ (convAlg D R f₁ f₂) g₁ g₃ =
    matMul D R (fourierTransform D R χ f₁) (fourierTransform D R χ f₂) g₁ g₃ := by
  unfold fourierTransform convAlg matMul
  rw [sumList_flatMap]
  calc sumList R f₁ (fun t₁ =>
          sumList R (f₂.map (fun t₂ => (R.mul t₁.1 t₂.1, crystMul D t₁.2 t₂.2)))
            (fun t => R.mul t.1 (inducedMat D R χ t.2 g₁ g₃)))
      = sumList R f₁ (fun t₁ =>
          sumList R f₂ (fun t₂ =>
            R.mul (R.mul t₁.1 t₂.1)
              (sumList R D.G.elems (fun g₂ =>
                R.mul (inducedMat D R χ t₁.2 g₁ g₂) (inducedMat D R χ t₂.2 g₂ g₃))))) := by
        refine sumList_congr R f₁ _ _ (fun t₁ _ => ?_)
        rw [sumList_map]
        refine sumList_congr R f₂ _ _ (fun t₂ _ => ?_)
        rw [inducedMat_mul]
        rfl
    _ = sumList R f₁ (fun t₁ =>
          sumList R f₂ (fun t₂ =>
            sumList R D.G.elems (fun g₂ =>
              R.mul (R.mul t₁.1 (inducedMat D R χ t₁.2 g₁ g₂))
                    (R.mul t₂.1 (inducedMat D R χ t₂.2 g₂ g₃))))) := by
        refine sumList_congr R f₁ _ _ (fun t₁ _ => ?_)
        refine sumList_congr R f₂ _ _ (fun t₂ _ => ?_)
        rw [sumList_mul_left]
        refine sumList_congr R D.G.elems _ _ (fun g₂ _ => ?_)
        calc R.mul (R.mul t₁.1 t₂.1)
                (R.mul (inducedMat D R χ t₁.2 g₁ g₂) (inducedMat D R χ t₂.2 g₂ g₃))
            = R.mul t₁.1 (R.mul t₂.1
                (R.mul (inducedMat D R χ t₁.2 g₁ g₂) (inducedMat D R χ t₂.2 g₂ g₃))) :=
              R.mul_assoc _ _ _
          _ = R.mul t₁.1 (R.mul (R.mul t₂.1 (inducedMat D R χ t₁.2 g₁ g₂))
                (inducedMat D R χ t₂.2 g₂ g₃)) := by rw [← R.mul_assoc t₂.1]
          _ = R.mul t₁.1 (R.mul (R.mul (inducedMat D R χ t₁.2 g₁ g₂) t₂.1)
                (inducedMat D R χ t₂.2 g₂ g₃)) := by rw [R.mul_comm t₂.1]
          _ = R.mul t₁.1 (R.mul (inducedMat D R χ t₁.2 g₁ g₂)
                (R.mul t₂.1 (inducedMat D R χ t₂.2 g₂ g₃))) := by rw [R.mul_assoc]
          _ = R.mul (R.mul t₁.1 (inducedMat D R χ t₁.2 g₁ g₂))
                (R.mul t₂.1 (inducedMat D R χ t₂.2 g₂ g₃)) := (R.mul_assoc _ _ _).symm
    _ = sumList R f₁ (fun t₁ =>
          sumList R D.G.elems (fun g₂ =>
            sumList R f₂ (fun t₂ =>
              R.mul (R.mul t₁.1 (inducedMat D R χ t₁.2 g₁ g₂))
                    (R.mul t₂.1 (inducedMat D R χ t₂.2 g₂ g₃))))) := by
        refine sumList_congr R f₁ _ _ (fun t₁ _ => sumList_swap R f₂ D.G.elems _)
    _ = sumList R D.G.elems (fun g₂ =>
          sumList R f₁ (fun t₁ =>
            sumList R f₂ (fun t₂ =>
              R.mul (R.mul t₁.1 (inducedMat D R χ t₁.2 g₁ g₂))
                    (R.mul t₂.1 (inducedMat D R χ t₂.2 g₂ g₃))))) :=
        sumList_swap R f₁ D.G.elems _
    _ = sumList R D.G.elems (fun g₂ =>
          R.mul (sumList R f₁ (fun t₁ => R.mul t₁.1 (inducedMat D R χ t₁.2 g₁ g₂)))
                (sumList R f₂ (fun t₂ => R.mul t₂.1 (inducedMat D R χ t₂.2 g₂ g₃)))) := by
        refine sumList_congr R D.G.elems _ _ (fun g₂ _ => ?_)
        rw [sumList_mul_right]
        refine sumList_congr R f₁ _ _ (fun t₁ _ => ?_)
        rw [sumList_mul_left]

private theorem matTrace_fourierTransform (D : CrystData) (R : CommRing1) (χ : LatChar D.L R)
    (f : GroupAlg D R) :
    matTrace D R (fourierTransform D R χ f) =
    sumList R D.G.elems (fun g =>
      sumList R f (fun t =>
        letI : DecidableEq D.G.Carrier := D.G.decEq
        if t.2.2 = D.G.one then R.mul t.1 (charActVal D R g χ t.2.1) else R.zero)) := by
  unfold matTrace fourierTransform
  refine sumList_congr R D.G.elems _ _ (fun g _ => ?_)
  refine sumList_congr R f _ _ (fun t _ => ?_)
  unfold inducedMat charActVal
  let _ : DecidableEq D.G.Carrier := D.G.decEq
  by_cases h : t.2.2 = D.G.one
  · have hg : g = D.G.mul t.2.2 g := by rw [h, D.G.one_mul]
    rw [if_pos h, if_pos hg, h, D.cocycle_one_left, lat_add_zero]
  · have hg : g ≠ D.G.mul t.2.2 g := fun heq => by
      apply h
      apply fg_mul_right_cancel D.G (c := g)
      rw [D.G.one_mul]
      exact heq.symm
    rw [if_neg h, if_neg hg, cr_mul_zero]

end InducedFourier

/-! ## Part 4: Non-Symmorphic Plane Crystallographic Group `pg` -/

section PlaneGroupPG

private theorem pg_non_split :
    ¬ ∃ s : Bool → CrystElem crystPG,
      (∀ g, crystProj crystPG (s g) = g) ∧
      (∀ g₁ g₂, s (grpZ2.mul g₁ g₂) = crystMul crystPG (s g₁) (s g₂)) := by
  rintro ⟨s, hproj, hmul⟩
  have h1 : (s true).2 = true := hproj true
  have h0 : (s false).2 = false := hproj false
  have h00 := hmul false false
  have h11 := hmul true true
  change s false = _ at h00 h11
  rcases hsf : s false with ⟨⟨x0, y0⟩, gf⟩
  rcases hst : s true with ⟨⟨x1, y1⟩, gt⟩
  rw [hsf] at h0 h00 h11
  rw [hst] at h1 h11
  dsimp only [crystProj] at h0 h1
  subst h0 h1
  have hx0 : x0 = x0 + x0 + 0 := congrArg (fun p => p.1.1) h00
  have hx1 : x0 = x1 + x1 + 1 := congrArg (fun p => p.1.1) h11
  omega

private theorem pg_char_invariant (g : Bool) (v : Int × Int) :
    charActVal crystPG ringInt g charPG v = charPG.val v := by
  cases g <;> cases v <;> rfl

private theorem pg_mackey_nontrivial :
    mackeyCocycle crystPG ringInt charPG true true = (-1 : Int) := rfl

end PlaneGroupPG

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_101104.main :=
  ⟨fun D =>
    ⟨OMA.crystMul_assoc D,
     OMA.crystMul_one D,
     OMA.crystMul_inv D,
     OMA.crystEmbed_mul D,
     OMA.crystConj D,
     OMA.crystProj_ker D⟩,
   fun D R χ =>
    ⟨OMA.charActVal_add D R χ,
     OMA.charActVal_mul D R χ,
     OMA.charActVal_one D R χ,
     OMA.mackeyCocycle_one D R χ,
     OMA.mackeyCocycle_id D R χ⟩,
   fun D R χ =>
    ⟨OMA.inducedMat_one D R χ,
     OMA.inducedMat_mul D R χ,
     OMA.fourierTransform_conv D R χ,
     OMA.matTrace_fourierTransform D R χ⟩,
   ⟨OMA.pg_non_split,
    OMA.pg_char_invariant,
    OMA.pg_mackey_nontrivial⟩⟩
