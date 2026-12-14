import OMAStatements.S_mo_128145

open OMA.S_mo_128145

namespace OMA.P_mo_128145

/-!
## 1. Elementary `sign`, `listSum`, and `Path` lemmas
-/

private lemma sign_eq_one_or_neg_one (t : ℤ) : sign t = 1 ∨ sign t = -1 := by
  unfold sign
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sign_mul_self (t : ℤ) : sign t * sign t = 1 := by
  rcases sign_eq_one_or_neg_one t with h | h <;> simp [h]

private lemma sign_add (a b : ℤ) : sign (a + b) = sign a * sign b := by
  unfold sign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega
  · simp [ha, hb, hab]
  · simp [ha, hb, hab]
  · simp [ha, hb, hab]
  · simp [ha, hb, hab]

private lemma sign_add_one (t : ℤ) : sign (t + 1) = -sign t := by
  have h := sign_add t 1
  have h1 : sign 1 = -1 := by decide
  rw [h, h1]
  omega

private lemma listSum_cons {M : Type} [AddCommGroup M] (a : M) (l : List M) :
    listSum (a :: l) = a + listSum l := rfl

private lemma listSum_append {M : Type} [AddCommGroup M] (l₁ l₂ : List M) :
    listSum (l₁ ++ l₂) = listSum l₁ + listSum l₂ := by
  induction l₁ with
  | nil => simp [listSum]
  | cons a l ih => simp [listSum, ih, add_assoc]

private lemma listSum_map_zero {α M : Type} [AddCommGroup M] (l : List α) :
    listSum (l.map fun _ => (0 : M)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp [listSum, ih]

private lemma listSum_map_add {α M : Type} [AddCommGroup M]
    (l : List α) (f g : α → M) :
    listSum (l.map fun a => f a + g a) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    simp only [List.map_cons, listSum_cons, ih]
    rw [add_assoc, ← add_assoc (g a), add_comm (g a), add_assoc, add_assoc]

private lemma listSum_map_zsmul {α M : Type} [AddCommGroup M]
    (l : List α) (n : ℤ) (f : α → M) :
    listSum (l.map fun a => n • f a) = n • listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    simp only [List.map_cons, listSum_cons, ih, zsmul_add]

private lemma listSum_map_neg {α M : Type} [AddCommGroup M]
    (l : List α) (f : α → M) :
    listSum (l.map fun a => -f a) = -listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    simp only [List.map_cons, listSum_cons, ih, neg_add_rev, add_comm]

private lemma listSum_map_congr {α M : Type} [AddCommGroup M]
    {l : List α} {f g : α → M} (h : ∀ a ∈ l, f a = g a) :
    listSum (l.map f) = listSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, listSum_cons]
    rw [h a (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb))]

private lemma listSum_eq_zero_of_forall {α M : Type} [AddCommGroup M]
    {l : List α} {f : α → M} (h : ∀ a ∈ l, f a = 0) :
    listSum (l.map f) = 0 := by
  rw [listSum_map_congr h, listSum_map_zero]

private lemma Path.append_nil_left {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    {x y : Obj} {t : ℤ} (p : Path Obj Hom x y t) :
    (Path.nil x).append p = p.cast (by omega) := rfl

private lemma Path.cons_append {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    {x y z w : Obj} {d t₁ t₂ : ℤ} (f : Hom x y d)
    (p : Path Obj Hom y z t₁) (q : Path Obj Hom z w t₂) :
    (Path.cons f p).append q = (Path.cons f (p.append q)).cast (by omega) := rfl

private lemma Path.cast_cons {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    {x y z : Obj} {d t₁ t₂ : ℤ} (h : t₁ = t₂) (f : Hom x y d) (p : Path Obj Hom y z t₁) :
    Path.cons f (p.cast h) = (Path.cons f p).cast (by omega) := by
  subst h; rfl

/-!
## 2. Multilinear functionals and the bar differential identity $b^2 = 0$
-/

/-- A $K$-multilinear functional on all paths of a fixed $A_\infty$-category `A`. -/
private structure PathLin {K : Type} [Field K] (A : AInfCat K) where
  eval : ∀ {x y : A.Obj} {t : ℤ}, Path A.Obj A.Hom x y t → K
  eval_add : ∀ {x y z w : A.Obj} {t₁ d t₂ : ℤ}
      (p₁ : Path A.Obj A.Hom x y t₁) (f g : A.Hom y z d) (p₂ : Path A.Obj A.Hom z w t₂),
      eval (p₁.append (.cons (f + g) p₂)) =
        eval (p₁.append (.cons f p₂)) + eval (p₁.append (.cons g p₂))
  eval_smul : ∀ {x y z w : A.Obj} {t₁ d t₂ : ℤ}
      (p₁ : Path A.Obj A.Hom x y t₁) (c : K) (f : A.Hom y z d) (p₂ : Path A.Obj A.Hom z w t₂),
      eval (p₁.append (.cons (c • f) p₂)) = c * eval (p₁.append (.cons f p₂))

private lemma PathLin.eval_cast {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y : A.Obj} {t₁ t₂ : ℤ} (h : t₁ = t₂) (p : Path A.Obj A.Hom x y t₁) :
    α.eval (p.cast h) = α.eval p := by
  subst h; rfl

private lemma PathLin.eval_zero_slot {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y z w : A.Obj} {t₁ d t₂ : ℤ}
    (p₁ : Path A.Obj A.Hom x y t₁) (p₂ : Path A.Obj A.Hom z w t₂) :
    α.eval (p₁.append (.cons (0 : A.Hom y z d) p₂)) = 0 := by
  have h := α.eval_smul p₁ 0 (0 : A.Hom y z d) p₂
  simpa using h

private lemma PathLin.eval_neg_slot {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y z w : A.Obj} {t₁ d t₂ : ℤ}
    (p₁ : Path A.Obj A.Hom x y t₁) (f : A.Hom y z d) (p₂ : Path A.Obj A.Hom z w t₂) :
    α.eval (p₁.append (.cons (-f) p₂)) = -α.eval (p₁.append (.cons f p₂)) := by
  have h := α.eval_smul p₁ (-1 : K) f p₂
  simpa using h

private lemma PathLin.eval_nsmul_slot {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y z w : A.Obj} {t₁ d t₂ : ℤ}
    (p₁ : Path A.Obj A.Hom x y t₁) (n : ℕ) (f : A.Hom y z d) (p₂ : Path A.Obj A.Hom z w t₂) :
    α.eval (p₁.append (.cons (n • f) p₂)) = n • α.eval (p₁.append (.cons f p₂)) := by
  induction n with
  | zero =>
    simp only [zero_nsmul]
    exact α.eval_zero_slot p₁ p₂
  | succ n ih =>
    rw [succ_nsmul, α.eval_add, ih, succ_nsmul]

private lemma PathLin.eval_zsmul_slot {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y z w : A.Obj} {t₁ d t₂ : ℤ}
    (p₁ : Path A.Obj A.Hom x y t₁) (ε : ℤ) (f : A.Hom y z d) (p₂ : Path A.Obj A.Hom z w t₂) :
    α.eval (p₁.append (.cons (ε • f) p₂)) = ε • α.eval (p₁.append (.cons f p₂)) := by
  cases ε with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, natCast_zsmul]
    exact α.eval_nsmul_slot p₁ n f p₂
  | negSucc n =>
    simp only [negSucc_zsmul]
    rw [α.eval_neg_slot, α.eval_nsmul_slot]

private lemma PathLin.eval_listSum_slot {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y z w : A.Obj} {t₁ d t₂ : ℤ}
    (p₁ : Path A.Obj A.Hom x y t₁) (l : List (A.Hom y z d)) (p₂ : Path A.Obj A.Hom z w t₂) :
    α.eval (p₁.append (.cons (listSum l) p₂)) =
      listSum (l.map fun f => α.eval (p₁.append (.cons f p₂))) := by
  induction l with
  | nil => exact α.eval_zero_slot p₁ p₂
  | cons f l ih =>
    simp only [listSum_cons, List.map_cons]
    rw [α.eval_add, ih]

private lemma PathLin.eval_cons_zero {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y z : A.Obj} {d t : ℤ} (p : Path A.Obj A.Hom y z t) :
    α.eval (Path.cons (0 : A.Hom x y d) p) = 0 := by
  have h := α.eval_zero_slot (Path.nil x) (d := d) p
  rwa [Path.append_nil_left, α.eval_cast] at h

private lemma PathLin.eval_cons_zsmul {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y z : A.Obj} {d t : ℤ} (ε : ℤ) (f : A.Hom x y d) (p : Path A.Obj A.Hom y z t) :
    α.eval (Path.cons (ε • f) p) = ε • α.eval (Path.cons f p) := by
  have h := α.eval_zsmul_slot (Path.nil x) ε f p
  simpa [Path.append_nil_left, α.eval_cast] using h

private lemma PathLin.eval_cons_listSum {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y z : A.Obj} {d t : ℤ} (l : List (A.Hom x y d)) (p : Path A.Obj A.Hom y z t) :
    α.eval (Path.cons (listSum l) p) = listSum (l.map fun f => α.eval (Path.cons f p)) := by
  have h := α.eval_listSum_slot (Path.nil x) l p
  simpa [Path.append_nil_left, α.eval_cast] using h

/-- Fix a leading morphism `f` in a multilinear functional `α`. -/
private noncomputable def PathLin.prepend {K : Type} [Field K] {A : AInfCat K}
    (α : PathLin A) {x₀ x₁ : A.Obj} {d₀ : ℤ} (f : A.Hom x₀ x₁ d₀) :
    PathLin A where
  eval := fun {x y t} p =>
    @dite K (x = x₁) (Classical.propDecidable _)
      (fun h => α.eval (Path.cons f (h ▸ p))) (fun _ => 0)
  eval_add := by
    intro x y z w t₁ d t₂ p₁ g₁ g₂ p₂
    by_cases h : x = x₁
    · subst h
      simp only [dite_true]
      have h1 := α.eval_add (Path.cons f p₁) g₁ g₂ p₂
      simpa [Path.cons_append, α.eval_cast] using h1
    · simp [h]
  eval_smul := by
    intro x y z w t₁ d t₂ p₁ c g p₂
    by_cases h : x = x₁
    · subst h
      simp only [dite_true]
      have h1 := α.eval_smul (Path.cons f p₁) c g p₂
      simpa [Path.cons_append, α.eval_cast] using h1
    · simp [h]

private lemma PathLin.prepend_eval {K : Type} [Field K] {A : AInfCat K}
    (α : PathLin A) {x₀ x₁ y : A.Obj} {d₀ t : ℤ}
    (f : A.Hom x₀ x₁ d₀) (p : Path A.Obj A.Hom x₁ y t) :
    (α.prepend f).eval p = α.eval (Path.cons f p) := by
  simp [PathLin.prepend]

/-- Sum a function over all `nonemptySplits` of a path `p`. -/
private def splitSum {K : Type} [Field K] {A : AInfCat K} {x y : A.Obj} {t : ℤ}
    (p : Path A.Obj A.Hom x y t)
    (f : ∀ {u : A.Obj} {tq tr : ℤ}, Path A.Obj A.Hom x u tq → Path A.Obj A.Hom u y tr → K) : K :=
  listSum ((nonemptySplits p).map fun s => f s.2.2.2.2.1 s.2.2.2.2.2.1)

private lemma splitSum_nil {K : Type} [Field K] {A : AInfCat K} {x : A.Obj}
    (f : ∀ {u : A.Obj} {tq tr : ℤ}, Path A.Obj A.Hom x u tq → Path A.Obj A.Hom u x tr → K) :
    splitSum (Path.nil x) f = 0 := rfl

private lemma splitSum_cons {K : Type} [Field K] {A : AInfCat K}
    {x y z : A.Obj} {d t : ℤ} (a : A.Hom x y d) (r : Path A.Obj A.Hom y z t)
    (f : ∀ {u : A.Obj} {tq tr : ℤ}, Path A.Obj A.Hom x u tq → Path A.Obj A.Hom u z tr → K)
    (hf : ∀ {u : A.Obj} {tq tq' tr : ℤ} (h : tq = tq')
      (q : Path A.Obj A.Hom x u tq) (s : Path A.Obj A.Hom u z tr), f (q.cast h) s = f q s) :
    splitSum (Path.cons a r) f =
      f (Path.cons a (Path.nil y)) r + splitSum r (fun q s => f (Path.cons a q) s) := by
  unfold splitSum
  simp only [nonemptySplits, List.map_cons, listSum_cons, List.map_map]
  congr 1
  exact hf _ _ _

private lemma splitSum_cast {K : Type} [Field K] {A : AInfCat K} {x y : A.Obj} {t₁ t₂ : ℤ}
    (h : t₁ = t₂) (p : Path A.Obj A.Hom x y t₁)
    (f : ∀ {u : A.Obj} {tq tr : ℤ}, Path A.Obj A.Hom x u tq → Path A.Obj A.Hom u y tr → K) :
    splitSum (p.cast h) f = splitSum p f := by
  subst h; rfl

private lemma splitSum_add {K : Type} [Field K] {A : AInfCat K} {x y : A.Obj} {t : ℤ}
    (p : Path A.Obj A.Hom x y t)
    (f g : ∀ {u : A.Obj} {tq tr : ℤ}, Path A.Obj A.Hom x u tq → Path A.Obj A.Hom u y tr → K) :
    splitSum p (fun q r => f q r + g q r) = splitSum p f + splitSum p g :=
  listSum_map_add _ _ _

private lemma splitSum_zsmul {K : Type} [Field K] {A : AInfCat K} {x y : A.Obj} {t : ℤ}
    (p : Path A.Obj A.Hom x y t) (n : ℤ)
    (f : ∀ {u : A.Obj} {tq tr : ℤ}, Path A.Obj A.Hom x u tq → Path A.Obj A.Hom u y tr → K) :
    splitSum p (fun q r => n • f q r) = n • splitSum p f :=
  listSum_map_zsmul _ _ _

private lemma splitSum_neg {K : Type} [Field K] {A : AInfCat K} {x y : A.Obj} {t : ℤ}
    (p : Path A.Obj A.Hom x y t)
    (f : ∀ {u : A.Obj} {tq tr : ℤ}, Path A.Obj A.Hom x u tq → Path A.Obj A.Hom u y tr → K) :
    splitSum p (fun q r => -f q r) = -splitSum p f :=
  listSum_map_neg _ _

private lemma splitSum_congr {K : Type} [Field K] {A : AInfCat K} {x y : A.Obj} {t : ℤ}
    (p : Path A.Obj A.Hom x y t)
    {f g : ∀ {u : A.Obj} {tq tr : ℤ}, Path A.Obj A.Hom x u tq → Path A.Obj A.Hom u y tr → K}
    (h : ∀ {u : A.Obj} {tq tr : ℤ} (q : Path A.Obj A.Hom x u tq) (r : Path A.Obj A.Hom u y tr),
      f q r = g q r) :
    splitSum p f = splitSum p g :=
  listSum_map_congr (fun _ _ => h _ _)

/-- Sum a function over `barDiff A.m p` weighted by Koszul signs. -/
private def diffSum {K : Type} [Field K] {A : AInfCat K} {x y : A.Obj} {t : ℤ}
    (p : Path A.Obj A.Hom x y t)
    (f : ∀ {t' : ℤ}, Path A.Obj A.Hom x y t' → K) : K :=
  listSum ((barDiff A.m p).map fun (ε, p') => ε • f p')

private lemma diffSum_nil {K : Type} [Field K] {A : AInfCat K} {x : A.Obj}
    (f : ∀ {t' : ℤ}, Path A.Obj A.Hom x x t' → K) :
    diffSum (Path.nil x) f = 0 := rfl

private lemma diffSum_cast {K : Type} [Field K] {A : AInfCat K} {x y : A.Obj} {t₁ t₂ : ℤ}
    (h : t₁ = t₂) (p : Path A.Obj A.Hom x y t₁)
    (f : ∀ {t' : ℤ}, Path A.Obj A.Hom x y t' → K) :
    diffSum (p.cast h) f = diffSum p f := by
  subst h; rfl

private lemma diffSum_cons {K : Type} [Field K] {A : AInfCat K}
    {x y z : A.Obj} {d t : ℤ} (a : A.Hom x y d) (r : Path A.Obj A.Hom y z t)
    (f : ∀ {t' : ℤ}, Path A.Obj A.Hom x z t' → K)
    (hf : ∀ {t₁ t₂ : ℤ} (h : t₁ = t₂) (p : Path A.Obj A.Hom x z t₁), f (p.cast h) = f p) :
    diffSum (Path.cons a r) f =
      splitSum (Path.cons a r) (fun q s => f (Path.cons (A.m q) s)) +
      sign (d - 1) • diffSum r (fun r' => f (Path.cons a r')) := by
  unfold diffSum splitSum
  simp only [barDiff, List.map_append, listSum_append, List.map_map]
  congr 1
  · apply listSum_map_congr
    intro s _
    simp only [Function.comp_apply, one_zsmul, hf]
  · rw [← listSum_map_zsmul]
    apply listSum_map_congr
    intro ⟨ε, r'⟩ _
    simp only [Function.comp_apply, hf, mul_zsmul]

private lemma diffSum_add {K : Type} [Field K] {A : AInfCat K} {x y : A.Obj} {t : ℤ}
    (p : Path A.Obj A.Hom x y t)
    (f g : ∀ {t' : ℤ}, Path A.Obj A.Hom x y t' → K) :
    diffSum p (fun p' => f p' + g p') = diffSum p f + diffSum p g := by
  unfold diffSum
  rw [← listSum_map_add]
  apply listSum_map_congr
  intro ⟨ε, p'⟩ _
  exact zsmul_add _ _ _

private lemma diffSum_congr {K : Type} [Field K] {A : AInfCat K} {x y : A.Obj} {t : ℤ}
    (p : Path A.Obj A.Hom x y t)
    {f g : ∀ {t' : ℤ}, Path A.Obj A.Hom x y t' → K}
    (h : ∀ {t' : ℤ} (p' : Path A.Obj A.Hom x y t'), f p' = g p') :
    diffSum p f = diffSum p g :=
  listSum_map_congr (fun ⟨_, p'⟩ _ => congrArg _ (h p'))

/-- Reassociation of double `splitSum`. -/
private lemma splitSum_reassoc {K : Type} [Field K] {A : AInfCat K}
    {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t)
    (γ : ∀ {u₁ u₂ : A.Obj} {t₁ t₂ t₃ : ℤ},
      Path A.Obj A.Hom x u₁ t₁ → Path A.Obj A.Hom u₁ u₂ t₂ → Path A.Obj A.Hom u₂ y t₃ → K)
    (hγ1 : ∀ {u₁ u₂ : A.Obj} {t₁ t₁' t₂ t₃ : ℤ} (h : t₁ = t₁')
      (a : Path A.Obj A.Hom x u₁ t₁) (b : Path A.Obj A.Hom u₁ u₂ t₂) (c : Path A.Obj A.Hom u₂ y t₃),
      γ (a.cast h) b c = γ a b c) :
    splitSum p (fun {u _ _} q s => γ q (Path.nil u) s + splitSum s (fun q₂ r₂ => γ q q₂ r₂)) =
    splitSum p (fun Q r₂ => splitSum Q (fun q₁ q₂ => γ q₁ q₂ r₂)) := by
  induction p with
  | nil _ => rfl
  | @cons x y z d t f rest ih =>
    rw [splitSum_cons f rest _ (by
      intro u tq tq' tr h q s
      rw [hγ1 h]
      congr 1
      exact splitSum_congr s (fun q₂ r₂ => hγ1 h q q₂ r₂))]
    rw [splitSum_cons f rest _ (by
      intro u tq tq' tr h Q r₂
      rw [splitSum_cast h])]
    have hR0 : splitSum (Path.cons f (Path.nil y)) (fun q₁ q₂ => γ q₁ q₂ rest) =
        γ (Path.cons f (Path.nil y)) (Path.nil y) rest := by
      rw [splitSum_cons f (Path.nil y) _ (fun h a b => hγ1 h a b rest), splitSum_nil, add_zero]
    rw [hR0]
    have hRrest :
        splitSum rest (fun Q r₂ => splitSum (Path.cons f Q) (fun q₁ q₂ => γ q₁ q₂ r₂)) =
        splitSum rest (fun q r₂ => γ (Path.cons f (Path.nil y)) q r₂) +
        splitSum rest (fun Q r₂ => splitSum Q (fun q₁ q₂ => γ (Path.cons f q₁) q₂ r₂)) := by
      rw [← splitSum_add]
      apply splitSum_congr
      intro u tq tr Q r₂
      exact splitSum_cons f Q _ (fun h a b => hγ1 h a b r₂)
    rw [hRrest]
    have hIH := ih (fun a b c => γ (Path.cons f a) b c)
      (fun h a b c => by rw [Path.cast_cons]; exact hγ1 _ _ _ _)
    rw [← hIH, add_assoc]

/-- Key combinatorial splitting lemma for `diffSum` followed by `splitSum`. -/
private lemma diffSum_splitSum {K : Type} [Field K] {A : AInfCat K}
    {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t)
    (β : ∀ {u : A.Obj} {tq tr : ℤ},
      Path A.Obj A.Hom x u tq → Path A.Obj A.Hom u y tr → K)
    (hβ : ∀ {u : A.Obj} {tq tq' tr : ℤ} (h : tq = tq')
      (q : Path A.Obj A.Hom x u tq) (r : Path A.Obj A.Hom u y tr),
      β (q.cast h) r = β q r) :
    diffSum p (fun p' => splitSum p' β) =
      splitSum p (fun q r => diffSum q (fun q' => β q' r)) +
      splitSum p (fun {_ tq _} q r => sign tq • diffSum r (fun r' => β q r')) := by
  induction p with
  | nil _ => simp [diffSum_nil, splitSum_nil]
  | @cons x y z d t f rest ih =>
    rw [diffSum_cons f rest _ (fun h p' => splitSum_cast h p' β)]
    -- First part of LHS: splitSum (f :: rest) (fun q r => splitSum (m q :: r) β)
    have hH :
        splitSum (Path.cons f rest) (fun q r => splitSum (Path.cons (A.m q) r) β) =
        splitSum (Path.cons f rest) (fun Q r₂ =>
          splitSum Q (fun q₁ q₂ => β (Path.cons (A.m q₁) q₂) r₂)) := by
      have h1 :
          splitSum (Path.cons f rest) (fun q r => splitSum (Path.cons (A.m q) r) β) =
          splitSum (Path.cons f rest) (fun {u _ _} q r =>
            β (Path.cons (A.m q) (Path.nil u)) r +
            splitSum r (fun q₂ r₂ => β (Path.cons (A.m q) q₂) r₂)) :=
        splitSum_congr _ (fun q r => splitSum_cons (A.m q) r β hβ)
      rw [h1]
      exact splitSum_reassoc (Path.cons f rest)
        (fun q₁ q₂ r₂ => β (Path.cons (A.m q₁) q₂) r₂)
        (fun h a b c => by subst h; rfl)
    -- Second part of LHS: sign (d - 1) • diffSum rest (fun rest' => splitSum (f :: rest') β)
    have hT :
        sign (d - 1) • diffSum rest (fun rest' => splitSum (Path.cons f rest') β) =
        sign (d - 1) • diffSum rest (fun rest' => β (Path.cons f (Path.nil y)) rest') +
        sign (d - 1) • splitSum rest (fun q r => diffSum q (fun q' => β (Path.cons f q') r)) +
        sign (d - 1) • splitSum rest (fun {u tq _} q r =>
          sign tq • diffSum r (fun r' => β (Path.cons f q) r')) := by
      have h1 :
          diffSum rest (fun rest' => splitSum (Path.cons f rest') β) =
          diffSum rest (fun rest' => β (Path.cons f (Path.nil y)) rest') +
          diffSum rest (fun rest' => splitSum rest' (fun q' r' => β (Path.cons f q') r')) := by
        rw [← diffSum_add]
        exact diffSum_congr rest (fun rest' => splitSum_cons f rest' β hβ)
      rw [h1, ih (fun q' r' => β (Path.cons f q') r')
        (fun h q' r' => by rw [Path.cast_cons]; exact hβ _ _ _), zsmul_add, zsmul_add, add_assoc]
    -- Expand RHS1:
    have hR1 :
        splitSum (Path.cons f rest) (fun q r => diffSum q (fun q' => β q' r)) =
        splitSum (Path.cons f rest) (fun Q r₂ =>
          splitSum Q (fun q₁ q₂ => β (Path.cons (A.m q₁) q₂) r₂)) +
        sign (d - 1) • splitSum rest (fun q r => diffSum q (fun q' => β (Path.cons f q') r)) := by
      rw [splitSum_cons f rest _ (fun h q r => diffSum_cast h q _)]
      rw [splitSum_cons f rest _ (fun h Q r₂ => splitSum_cast h Q _)]
      have h0 : diffSum (Path.cons f (Path.nil y)) (fun q' => β q' rest) =
          splitSum (Path.cons f (Path.nil y)) (fun q₁ q₂ => β (Path.cons (A.m q₁) q₂) rest) := by
        rw [diffSum_cons f (Path.nil y) _ (fun h p' => hβ h p' rest), diffSum_nil, smul_zero, add_zero]
      rw [h0, add_assoc]
      congr 1
      rw [← splitSum_zsmul, ← splitSum_add]
      apply splitSum_congr
      intro u tq tr q r
      exact diffSum_cons f q _ (fun h p' => hβ h p' r)
    -- Expand RHS2:
    have hR2 :
        splitSum (Path.cons f rest) (fun {u tq _} q r => sign tq • diffSum r (fun r' => β q r')) =
        sign (d - 1) • diffSum rest (fun rest' => β (Path.cons f (Path.nil y)) rest') +
        sign (d - 1) • splitSum rest (fun {u tq _} q r =>
          sign tq • diffSum r (fun r' => β (Path.cons f q) r')) := by
      rw [splitSum_cons f rest _ (fun h q r => by subst h; rfl)]
      congr 1
      · exact congrArg (fun s => s • _) (congrArg sign (Int.add_zero _))
      · rw [← splitSum_zsmul]
        apply splitSum_congr
        intro u tq tr q r
        rw [sign_add, mul_zsmul]
    rw [hH, hT, hR1, hR2]
    let X1 := splitSum (Path.cons f rest) (fun Q r₂ =>
      splitSum Q (fun q₁ q₂ => β (Path.cons (A.m q₁) q₂) r₂))
    let X2 := sign (d - 1) • diffSum rest (fun rest' => β (Path.cons f (Path.nil y)) rest')
    let X3 := sign (d - 1) • splitSum rest (fun q r => diffSum q (fun q' => β (Path.cons f q') r))
    let X4 := sign (d - 1) • splitSum rest (fun {u tq _} q r =>
      sign tq • diffSum r (fun r' => β (Path.cons f q) r'))
    change X1 + (X2 + X3 + X4) = (X1 + X3) + (X2 + X4)
    rw [add_assoc X1 X3, ← add_assoc X3 X2 X4, add_comm X3 X2]

/-- Apply one bar differential `b` to a multilinear functional `α`. -/
private def evalDiff {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t) : K :=
  diffSum p (fun p' => α.eval p')

/-- The bar differential satisfies $b^2 = 0$ on every multilinear functional `α`. -/
private lemma evalDiff_evalDiff_eq_zero {K : Type} [Field K] {A : AInfCat K}
    (α : PathLin A) {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t) :
    diffSum p (fun p' => evalDiff α p') = 0 := by
  induction p generalizing α with
  | nil _ => rfl
  | @cons x y z d t f rest ih =>
    rw [diffSum_cons f rest _ (fun h p' => diffSum_cast h p' _)]
    -- First part: splitSum (f :: rest) (fun q r => diffSum (m q :: r) α.eval)
    have h1 :
        splitSum (Path.cons f rest) (fun q r => evalDiff α (Path.cons (A.m q) r)) =
        splitSum (Path.cons f rest) (fun Q r₂ =>
          splitSum Q (fun q₁ q₂ => α.eval (Path.cons (A.m (Path.cons (A.m q₁) q₂)) r₂))) +
        -(splitSum (Path.cons f rest) (fun {u tq _} q r =>
          sign tq • diffSum r (fun r' => α.eval (Path.cons (A.m q) r')))) := by
      rw [← splitSum_neg, ← splitSum_add]
      have h1' :
          splitSum (Path.cons f rest) (fun q r => evalDiff α (Path.cons (A.m q) r)) =
          splitSum (Path.cons f rest) (fun q r =>
            splitSum (Path.cons (A.m q) r) (fun q' r' => α.eval (Path.cons (A.m q') r'))) +
          splitSum (Path.cons f rest) (fun {u tq _} q r =>
            -(sign tq • diffSum r (fun r' => α.eval (Path.cons (A.m q) r')))) := by
        rw [← splitSum_add]
        apply splitSum_congr
        intro u tq tr q r
        unfold evalDiff
        rw [diffSum_cons (A.m q) r _ (fun h p' => α.eval_cast h p')]
        congr 1
        have hsign : sign (tq + 2 - 1) = -sign tq := by
          rw [show tq + 2 - 1 = tq + 1 by omega, sign_add_one]
        rw [hsign, neg_zsmul]
      rw [h1', splitSum_add]
      congr 1
      have hstep :
          splitSum (Path.cons f rest) (fun q r =>
            splitSum (Path.cons (A.m q) r) (fun q' r' => α.eval (Path.cons (A.m q') r'))) =
          splitSum (Path.cons f rest) (fun {u _ _} q r =>
            α.eval (Path.cons (A.m (Path.cons (A.m q) (Path.nil u))) r) +
            splitSum r (fun q₂ r₂ => α.eval (Path.cons (A.m (Path.cons (A.m q) q₂)) r₂))) :=
        splitSum_congr _ (fun q r => splitSum_cons (A.m q) r _ (fun h a b => by subst h; rfl))
      rw [hstep]
      exact splitSum_reassoc (Path.cons f rest)
        (fun q₁ q₂ r₂ => α.eval (Path.cons (A.m (Path.cons (A.m q₁) q₂)) r₂))
        (fun h a b c => by subst h; rfl)
    -- Second part: sign (d-1) • diffSum rest (fun rest' => evalDiff α (f :: rest'))
    have h2 :
        sign (d - 1) • diffSum rest (fun rest' => evalDiff α (Path.cons f rest')) =
        sign (d - 1) • diffSum rest (fun rest' =>
          splitSum (Path.cons f rest') (fun q' r' => α.eval (Path.cons (A.m q') r'))) +
        diffSum rest (fun rest' => evalDiff (α.prepend f) rest') := by
      have hstep :
          diffSum rest (fun rest' => evalDiff α (Path.cons f rest')) =
          diffSum rest (fun rest' =>
            splitSum (Path.cons f rest') (fun q' r' => α.eval (Path.cons (A.m q') r'))) +
          diffSum rest (fun rest' => sign (d - 1) • evalDiff (α.prepend f) rest') := by
        rw [← diffSum_add]
        apply diffSum_congr
        intro tr' rest'
        unfold evalDiff
        rw [diffSum_cons f rest' _ (fun h p' => α.eval_cast h p')]
        congr 1
        congr 1
        exact diffSum_congr rest' (fun r'' => (α.prepend_eval f r'').symm)
      rw [hstep, zsmul_add]
      congr 1
      unfold diffSum
      rw [← listSum_map_zsmul]
      apply listSum_map_congr
      intro ⟨ε, rest'⟩ _
      dsimp only
      rw [← mul_zsmul, ← mul_zsmul, Int.mul_right_comm, sign_mul_self, Int.one_mul]
    have h2b : diffSum rest (fun rest' => evalDiff (α.prepend f) rest') = 0 := ih (α.prepend f)
    have h2a :
        sign (d - 1) • diffSum rest (fun rest' =>
          splitSum (Path.cons f rest') (fun q' r' => α.eval (Path.cons (A.m q') r'))) =
        sign (d - 1) • diffSum rest (fun rest' =>
          α.eval (Path.cons (A.m (Path.cons f (Path.nil y))) rest')) +
        sign (d - 1) • splitSum rest (fun q r =>
          diffSum q (fun q' => α.eval (Path.cons (A.m (Path.cons f q')) r))) +
        sign (d - 1) • splitSum rest (fun {u tq _} q r =>
          sign tq • diffSum r (fun r' => α.eval (Path.cons (A.m (Path.cons f q)) r'))) := by
      have hsp :
          diffSum rest (fun rest' =>
            splitSum (Path.cons f rest') (fun q' r' => α.eval (Path.cons (A.m q') r'))) =
          diffSum rest (fun rest' =>
            α.eval (Path.cons (A.m (Path.cons f (Path.nil y))) rest')) +
          diffSum rest (fun rest' =>
            splitSum rest' (fun q' r' => α.eval (Path.cons (A.m (Path.cons f q')) r'))) := by
        rw [← diffSum_add]
        exact diffSum_congr rest (fun rest' =>
          splitSum_cons f rest' _ (fun h a b => by subst h; rfl))
      rw [hsp, diffSum_splitSum rest _ (fun h a b => by subst h; rfl),
          zsmul_add, zsmul_add, add_assoc]
    -- Stasheff cancellation:
    have hStasheff :
        splitSum (Path.cons f rest) (fun Q r₂ =>
          splitSum Q (fun q₁ q₂ => α.eval (Path.cons (A.m (Path.cons (A.m q₁) q₂)) r₂))) +
        sign (d - 1) • splitSum rest (fun q r =>
          diffSum q (fun q' => α.eval (Path.cons (A.m (Path.cons f q')) r))) = 0 := by
      have hcomb :
          splitSum (Path.cons f rest) (fun Q r₂ =>
            splitSum Q (fun q₁ q₂ => α.eval (Path.cons (A.m (Path.cons (A.m q₁) q₂)) r₂))) +
          sign (d - 1) • splitSum rest (fun q r =>
            diffSum q (fun q' => α.eval (Path.cons (A.m (Path.cons f q')) r))) =
          splitSum (Path.cons f rest) (fun Q r₂ =>
            diffSum Q (fun Q' => α.eval (Path.cons (A.m Q') r₂))) := by
        rw [splitSum_cons f rest _ (fun h Q r₂ => splitSum_cast h Q _)]
        rw [splitSum_cons f rest _ (fun h Q r₂ => diffSum_cast h Q _)]
        have h0 :
            splitSum (Path.cons f (Path.nil y))
              (fun q₁ q₂ => α.eval (Path.cons (A.m (Path.cons (A.m q₁) q₂)) rest)) =
            diffSum (Path.cons f (Path.nil y)) (fun Q' => α.eval (Path.cons (A.m Q') rest)) := by
          rw [diffSum_cons f (Path.nil y) _ (fun h p' => by subst h; rfl),
              diffSum_nil, smul_zero, add_zero]
        rw [h0, add_assoc]
        congr 1
        rw [← splitSum_zsmul, ← splitSum_add]
        apply splitSum_congr
        intro u tq tr q r
        exact (diffSum_cons f q (fun Q' => α.eval (Path.cons (A.m Q') r)) (fun h p' => by subst h; rfl)).symm
      rw [hcomb]
      apply listSum_eq_zero_of_forall
      intro s _
      rcases s with ⟨u, tq, tr, ⟨h⟩, Q, ⟨r', _⟩⟩
      dsimp only
      have hst := A.stasheff Q
      have h0 : α.eval (Path.cons (listSum ((barDiff A.m Q).map fun (ε, Q') => ε • A.m Q')) r') = 0 := by
        rw [hst]
        exact α.eval_cons_zero r'
      rw [α.eval_cons_listSum, List.map_map] at h0
      unfold diffSum
      rw [← h0]
      apply listSum_map_congr
      intro ⟨ε, Q'⟩ _
      exact (α.eval_cons_zsmul ε (A.m Q') r').symm
    -- Disjoint cancellation:
    have hDisj :
        -(splitSum (Path.cons f rest) (fun {u tq _} q r =>
          sign tq • diffSum r (fun r' => α.eval (Path.cons (A.m q) r')))) +
        (sign (d - 1) • diffSum rest (fun rest' =>
          α.eval (Path.cons (A.m (Path.cons f (Path.nil y))) rest')) +
        sign (d - 1) • splitSum rest (fun {u tq _} q r =>
          sign tq • diffSum r (fun r' => α.eval (Path.cons (A.m (Path.cons f q)) r')))) = 0 := by
      rw [neg_add_eq_zero]
      rw [splitSum_cons f rest _ (fun h q r => by subst h; rfl)]
      congr 1
      · exact congrArg (fun s => s • _) (congrArg sign (Int.add_zero _))
      · rw [← splitSum_zsmul]
        apply splitSum_congr
        intro u tq tr q r
        rw [sign_add, mul_zsmul]
    rw [h1, h2, h2b, add_zero, h2a]
    let A1 := splitSum (Path.cons f rest) (fun Q r₂ =>
      splitSum Q (fun q₁ q₂ => α.eval (Path.cons (A.m (Path.cons (A.m q₁) q₂)) r₂)))
    let D1 := -(splitSum (Path.cons f rest) (fun {u tq _} q r =>
      sign tq • diffSum r (fun r' => α.eval (Path.cons (A.m q) r'))))
    let D2 := sign (d - 1) • diffSum rest (fun rest' =>
      α.eval (Path.cons (A.m (Path.cons f (Path.nil y))) rest'))
    let A2 := sign (d - 1) • splitSum rest (fun q r =>
      diffSum q (fun q' => α.eval (Path.cons (A.m (Path.cons f q')) r)))
    let D3 := sign (d - 1) • splitSum rest (fun {u tq _} q r =>
      sign tq • diffSum r (fun r' => α.eval (Path.cons (A.m (Path.cons f q)) r')))
    have hre : (A1 + D1) + (D2 + A2 + D3) = (A1 + A2) + (D1 + (D2 + D3)) := by
      rw [add_assoc D2 A2 D3, add_comm D2 (A2 + D3), add_assoc A2 D3 D2, add_comm D3 D2,
          add_assoc A1 D1, ← add_assoc D1 A2, add_comm D1 A2,
          add_assoc A2 D1, ← add_assoc A1 A2]
    change (A1 + D1) + (D2 + A2 + D3) = 0
    rw [hre, hStasheff, hDisj, add_zero]


private lemma Path.cast_cast {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    {x y : Obj} {t₁ t₂ t₃ : ℤ} (h₁ : t₁ = t₂) (h₂ : t₂ = t₃) (p : Path Obj Hom x y t₁) :
    (p.cast h₁).cast h₂ = p.cast (h₁.trans h₂) := by
  subst h₁; subst h₂; rfl

private lemma Path.cast_append_left {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    {x y z : Obj} {t₁ t₂ t₃ : ℤ} (h : t₁ = t₂)
    (p₁ : Path Obj Hom x y t₁) (p₂ : Path Obj Hom y z t₃) :
    (p₁.cast h).append p₂ = (p₁.append p₂).cast (by omega) := by
  subst h; rfl

private lemma Path.cast_append_right {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    {x y z : Obj} {t₁ t₂ t₃ : ℤ} (h : t₂ = t₃)
    (p₁ : Path Obj Hom x y t₁) (p₂ : Path Obj Hom y z t₂) :
    p₁.append (p₂.cast h) = (p₁.append p₂).cast (by omega) := by
  subst h; rfl

private lemma Path.append_assoc {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    {x y z w : Obj} {t₁ t₂ t₃ : ℤ}
    (p₁ : Path Obj Hom x y t₁) (p₂ : Path Obj Hom y z t₂) (p₃ : Path Obj Hom z w t₃) :
    (p₁.append p₂).append p₃ = (p₁.append (p₂.append p₃)).cast (by omega) := by
  induction p₁ with
  | nil _ =>
    simp only [Path.append_nil_left, Path.cast_append_left, Path.cast_cast]
  | cons f p₁ ih =>
    simp only [Path.cons_append, Path.cast_append_left, ih, Path.cast_cons, Path.cast_cast]

private lemma nsmul_mul_left {K : Type} [Field K] (n : ℕ) (c x : K) :
    n • (c * x) = c * (n • x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, ih, mul_add]

private lemma zsmul_mul_left {K : Type} [Field K] (ε : ℤ) (c x : K) :
    ε • (c * x) = c * (ε • x) := by
  cases ε with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, natCast_zsmul]
    exact nsmul_mul_left n c x
  | negSucc n =>
    simp only [negSucc_zsmul, nsmul_mul_left, mul_neg]

private lemma evalDiff_cast {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y : A.Obj} {t₁ t₂ : ℤ} (h : t₁ = t₂) (p : Path A.Obj A.Hom x y t₁) :
    evalDiff α (p.cast h) = evalDiff α p := by
  subst h; rfl

private lemma listSum_map_mul_left {α K : Type} [Field K] (c : K) (l : List α) (f : α → K) :
    listSum (l.map fun a => c * f a) = c * listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih => simp [listSum, ih, mul_add]

private lemma splitSum_mul_left {K : Type} [Field K] {A : AInfCat K}
    {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t) (c : K)
    (F : ∀ {u : A.Obj} {tq tr : ℤ}, Path A.Obj A.Hom x u tq → Path A.Obj A.Hom u y tr → K) :
    splitSum p (fun q r => c * F q r) = c * splitSum p F :=
  listSum_map_mul_left c (nonemptySplits p) _

private lemma diffSum_mul_left {K : Type} [Field K] {A : AInfCat K}
    {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t) (c : K)
    (F : ∀ {t' : ℤ}, Path A.Obj A.Hom x y t' → K) :
    diffSum p (fun p' => c * F p') = c * diffSum p F := by
  unfold diffSum
  rw [← listSum_map_mul_left]
  apply listSum_map_congr
  intro ⟨ε, p'⟩ _
  exact zsmul_mul_left ε c (F p')

private lemma PathLin.eval_cons_add {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y z : A.Obj} {d t : ℤ} (f g : A.Hom x y d) (p : Path A.Obj A.Hom y z t) :
    α.eval (Path.cons (f + g) p) = α.eval (Path.cons f p) + α.eval (Path.cons g p) := by
  have h := α.eval_add (Path.nil x) f g p
  simpa [Path.append_nil_left, α.eval_cast] using h

private lemma PathLin.eval_cons_smul {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y z : A.Obj} {d t : ℤ} (c : K) (f : A.Hom x y d) (p : Path A.Obj A.Hom y z t) :
    α.eval (Path.cons (c • f) p) = c * α.eval (Path.cons f p) := by
  have h := α.eval_smul (Path.nil x) c f p
  simpa [Path.append_nil_left, α.eval_cast] using h

private lemma PathLin.eval_cons_m_cast {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y z : A.Obj} {t₁ t₂ tr : ℤ} (h : t₁ = t₂)
    (q : Path A.Obj A.Hom x y t₁) (r : Path A.Obj A.Hom y z tr) :
    α.eval (Path.cons (A.m (q.cast h)) r) = α.eval (Path.cons (A.m q) r) := by
  subst h; rfl

private lemma splitSum_append_add {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x₀ x y z w : A.Obj} {t₀ t₁ d t₂ : ℤ}
    (pre : Path A.Obj A.Hom x₀ x t₀) (p₁ : Path A.Obj A.Hom x y t₁)
    (f g : A.Hom y z d) (p₂ : Path A.Obj A.Hom z w t₂) :
    splitSum (p₁.append (.cons (f + g) p₂)) (fun q r => α.eval (Path.cons (A.m (pre.append q)) r)) =
      splitSum (p₁.append (.cons f p₂)) (fun q r => α.eval (Path.cons (A.m (pre.append q)) r)) +
      splitSum (p₁.append (.cons g p₂)) (fun q r => α.eval (Path.cons (A.m (pre.append q)) r)) := by
  induction p₁ generalizing x₀ t₀ with
  | nil _ =>
    simp only [Path.append_nil_left]
    rw [splitSum_cast _ _ _,
        splitSum_cast _ _ _,
        splitSum_cast _ _ _]
    rw [splitSum_cons (f + g) p₂ _ (fun h q r => by subst h; rfl),
        splitSum_cons f p₂ _ (fun h q r => by subst h; rfl),
        splitSum_cons g p₂ _ (fun h q r => by subst h; rfl)]
    have h0 : α.eval (Path.cons (A.m (pre.append (Path.cons (f + g) (Path.nil z)))) p₂) =
        α.eval (Path.cons (A.m (pre.append (Path.cons f (Path.nil z)))) p₂) +
        α.eval (Path.cons (A.m (pre.append (Path.cons g (Path.nil z)))) p₂) := by
      rw [A.m_add pre f g (Path.nil z), α.eval_cons_add]
    have htail :
        splitSum p₂ (fun q r => α.eval (Path.cons (A.m (pre.append (Path.cons (f + g) q))) r)) =
        splitSum p₂ (fun q r => α.eval (Path.cons (A.m (pre.append (Path.cons f q))) r)) +
        splitSum p₂ (fun q r => α.eval (Path.cons (A.m (pre.append (Path.cons g q))) r)) := by
      rw [← splitSum_add]
      apply splitSum_congr
      intro u tq tr q r
      rw [A.m_add pre f g q, α.eval_cons_add]
    rw [h0, htail]
    rw [add_assoc, ← add_assoc (α.eval (Path.cons (A.m (pre.append (Path.cons g (Path.nil z)))) p₂)),
        add_comm (α.eval (Path.cons (A.m (pre.append (Path.cons g (Path.nil z)))) p₂)),
        add_assoc, add_assoc]
  | @cons x₁ x₂ _ d₀ t' h₀ rest ih =>
    simp only [Path.cons_append]
    rw [splitSum_cast _ _ _,
        splitSum_cast _ _ _,
        splitSum_cast _ _ _]
    rw [splitSum_cons h₀ (rest.append (.cons (f + g) p₂)) _ (fun h q r => by subst h; rfl),
        splitSum_cons h₀ (rest.append (.cons f p₂)) _ (fun h q r => by subst h; rfl),
        splitSum_cons h₀ (rest.append (.cons g p₂)) _ (fun h q r => by subst h; rfl)]
    have h0 :
        α.eval (Path.cons (A.m (pre.append (Path.cons h₀ (Path.nil x₂)))) (rest.append (.cons (f + g) p₂))) =
        α.eval (Path.cons (A.m (pre.append (Path.cons h₀ (Path.nil x₂)))) (rest.append (.cons f p₂))) +
        α.eval (Path.cons (A.m (pre.append (Path.cons h₀ (Path.nil x₂)))) (rest.append (.cons g p₂))) := by
      have ha := α.eval_add (Path.cons (A.m (pre.append (Path.cons h₀ (Path.nil x₂)))) rest) f g p₂
      simpa [Path.cons_append, α.eval_cast] using ha
    have htail :
        splitSum (rest.append (.cons (f + g) p₂)) (fun q r => α.eval (Path.cons (A.m (pre.append (Path.cons h₀ q))) r)) =
        splitSum (rest.append (.cons f p₂)) (fun q r => α.eval (Path.cons (A.m (pre.append (Path.cons h₀ q))) r)) +
        splitSum (rest.append (.cons g p₂)) (fun q r => α.eval (Path.cons (A.m (pre.append (Path.cons h₀ q))) r)) := by
      have hpre : ∀ (u : A.Hom _ z d),
          splitSum (rest.append (.cons u p₂)) (fun q r => α.eval (Path.cons (A.m (pre.append (Path.cons h₀ q))) r)) =
          splitSum (rest.append (.cons u p₂)) (fun q r => α.eval (Path.cons (A.m ((pre.append (Path.cons h₀ (Path.nil x₂))).append q)) r)) := by
        intro u
        apply splitSum_congr
        intro v tq tr q r
        rw [Path.append_assoc, Path.cons_append, Path.append_nil_left,
            Path.cast_cons, Path.cast_cast, Path.cast_append_right, Path.cast_cast,
            α.eval_cons_m_cast]
      rw [hpre (f + g), hpre f, hpre g]
      exact ih (pre.append (Path.cons h₀ (Path.nil x₂))) f g
    rw [h0, htail]
    rw [add_assoc, ← add_assoc (α.eval (Path.cons (A.m (pre.append (Path.cons h₀ (Path.nil x₂)))) (rest.append (.cons g p₂)))),
        add_comm (α.eval (Path.cons (A.m (pre.append (Path.cons h₀ (Path.nil x₂)))) (rest.append (.cons g p₂)))),
        add_assoc, add_assoc]

private lemma splitSum_append_smul {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x₀ x y z w : A.Obj} {t₀ t₁ d t₂ : ℤ}
    (pre : Path A.Obj A.Hom x₀ x t₀) (p₁ : Path A.Obj A.Hom x y t₁)
    (c : K) (f : A.Hom y z d) (p₂ : Path A.Obj A.Hom z w t₂) :
    splitSum (p₁.append (.cons (c • f) p₂)) (fun q r => α.eval (Path.cons (A.m (pre.append q)) r)) =
      c * splitSum (p₁.append (.cons f p₂)) (fun q r => α.eval (Path.cons (A.m (pre.append q)) r)) := by
  induction p₁ generalizing x₀ t₀ with
  | nil _ =>
    simp only [Path.append_nil_left]
    rw [splitSum_cast _ _ _,
        splitSum_cast _ _ _]
    rw [splitSum_cons (c • f) p₂ _ (fun h q r => by subst h; rfl),
        splitSum_cons f p₂ _ (fun h q r => by subst h; rfl)]
    have h0 : α.eval (Path.cons (A.m (pre.append (Path.cons (c • f) (Path.nil z)))) p₂) =
        c * α.eval (Path.cons (A.m (pre.append (Path.cons f (Path.nil z)))) p₂) := by
      rw [A.m_smul pre c f (Path.nil z), α.eval_cons_smul]
    have htail :
        splitSum p₂ (fun q r => α.eval (Path.cons (A.m (pre.append (Path.cons (c • f) q))) r)) =
        c * splitSum p₂ (fun q r => α.eval (Path.cons (A.m (pre.append (Path.cons f q))) r)) := by
      rw [← splitSum_mul_left]
      apply splitSum_congr
      intro u tq tr q r
      rw [A.m_smul pre c f q, α.eval_cons_smul]
    rw [h0, htail, ← mul_add]
  | @cons x₁ x₂ _ d₀ t' h₀ rest ih =>
    simp only [Path.cons_append]
    rw [splitSum_cast _ _ _,
        splitSum_cast _ _ _]
    rw [splitSum_cons h₀ (rest.append (.cons (c • f) p₂)) _ (fun h q r => by subst h; rfl),
        splitSum_cons h₀ (rest.append (.cons f p₂)) _ (fun h q r => by subst h; rfl)]
    have h0 :
        α.eval (Path.cons (A.m (pre.append (Path.cons h₀ (Path.nil x₂)))) (rest.append (.cons (c • f) p₂))) =
        c * α.eval (Path.cons (A.m (pre.append (Path.cons h₀ (Path.nil x₂)))) (rest.append (.cons f p₂))) := by
      have ha := α.eval_smul (Path.cons (A.m (pre.append (Path.cons h₀ (Path.nil x₂)))) rest) c f p₂
      simpa [Path.cons_append, α.eval_cast] using ha
    have htail :
        splitSum (rest.append (.cons (c • f) p₂)) (fun q r => α.eval (Path.cons (A.m (pre.append (Path.cons h₀ q))) r)) =
        c * splitSum (rest.append (.cons f p₂)) (fun q r => α.eval (Path.cons (A.m (pre.append (Path.cons h₀ q))) r)) := by
      have hpre : ∀ (u : A.Hom _ z d),
          splitSum (rest.append (.cons u p₂)) (fun q r => α.eval (Path.cons (A.m (pre.append (Path.cons h₀ q))) r)) =
          splitSum (rest.append (.cons u p₂)) (fun q r => α.eval (Path.cons (A.m ((pre.append (Path.cons h₀ (Path.nil x₂))).append q)) r)) := by
        intro u
        apply splitSum_congr
        intro v tq tr q r
        rw [Path.append_assoc, Path.cons_append, Path.append_nil_left,
            Path.cast_cons, Path.cast_cast, Path.cast_append_right, Path.cast_cast,
            α.eval_cons_m_cast]
      rw [hpre (c • f), hpre f]
      exact ih (pre.append (Path.cons h₀ (Path.nil x₂))) f
    rw [h0, htail, ← mul_add]

private lemma evalDiff_add {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y z w : A.Obj} {t₁ d t₂ : ℤ}
    (p₁ : Path A.Obj A.Hom x y t₁) (f g : A.Hom y z d) (p₂ : Path A.Obj A.Hom z w t₂) :
    evalDiff α (p₁.append (.cons (f + g) p₂)) =
      evalDiff α (p₁.append (.cons f p₂)) + evalDiff α (p₁.append (.cons g p₂)) := by
  induction p₁ generalizing α with
  | @nil y' =>
    simp only [Path.append_nil_left, evalDiff_cast]
    unfold evalDiff
    rw [diffSum_cons (f + g) p₂ _ (fun h p' => α.eval_cast h p'),
        diffSum_cons f p₂ _ (fun h p' => α.eval_cast h p'),
        diffSum_cons g p₂ _ (fun h p' => α.eval_cast h p')]
    have hsp :
        splitSum (Path.cons (f + g) p₂) (fun q r => α.eval (Path.cons (A.m q) r)) =
        splitSum (Path.cons f p₂) (fun q r => α.eval (Path.cons (A.m q) r)) +
        splitSum (Path.cons g p₂) (fun q r => α.eval (Path.cons (A.m q) r)) := by
      have hs := splitSum_append_add α (Path.nil y') (Path.nil y') f g p₂
      simpa [Path.append_nil_left, splitSum_cast, α.eval_cons_m_cast] using hs
    have htl :
        diffSum p₂ (fun p' => α.eval (Path.cons (f + g) p')) =
        diffSum p₂ (fun p' => α.eval (Path.cons f p')) +
        diffSum p₂ (fun p' => α.eval (Path.cons g p')) := by
      rw [← diffSum_add]
      exact diffSum_congr p₂ (fun p' => α.eval_cons_add f g p')
    rw [hsp, htl, zsmul_add]
    rw [add_assoc, ← add_assoc (splitSum (Path.cons g p₂) _),
        add_comm (splitSum (Path.cons g p₂) _), add_assoc, add_assoc]
  | @cons x₀ x₁ y' d₀ t₀ h₀ rest ih =>
    simp only [Path.cons_append, evalDiff_cast]
    unfold evalDiff
    rw [diffSum_cons h₀ (rest.append (.cons (f + g) p₂)) _ (fun h p' => α.eval_cast h p'),
        diffSum_cons h₀ (rest.append (.cons f p₂)) _ (fun h p' => α.eval_cast h p'),
        diffSum_cons h₀ (rest.append (.cons g p₂)) _ (fun h p' => α.eval_cast h p')]
    have hsp :
        splitSum (Path.cons h₀ (rest.append (.cons (f + g) p₂))) (fun q r => α.eval (Path.cons (A.m q) r)) =
        splitSum (Path.cons h₀ (rest.append (.cons f p₂))) (fun q r => α.eval (Path.cons (A.m q) r)) +
        splitSum (Path.cons h₀ (rest.append (.cons g p₂))) (fun q r => α.eval (Path.cons (A.m q) r)) := by
      have hs := splitSum_append_add α (Path.nil x₀) (Path.cons h₀ rest) f g p₂
      simpa [Path.cons_append, Path.append_nil_left, splitSum_cast, α.eval_cons_m_cast] using hs
    have htl :
        diffSum (rest.append (.cons (f + g) p₂)) (fun p' => α.eval (Path.cons h₀ p')) =
        diffSum (rest.append (.cons f p₂)) (fun p' => α.eval (Path.cons h₀ p')) +
        diffSum (rest.append (.cons g p₂)) (fun p' => α.eval (Path.cons h₀ p')) := by
      have hi := ih (α.prepend h₀) f g
      unfold evalDiff at hi
      have hEq : ∀ (u : A.Hom y' z d),
          diffSum (rest.append (.cons u p₂)) (fun p' => α.eval (Path.cons h₀ p')) =
          diffSum (rest.append (.cons u p₂)) (fun p' => (α.prepend h₀).eval p') :=
        fun u => diffSum_congr _ (fun p' => (α.prepend_eval h₀ p').symm)
      rw [hEq (f + g), hEq f, hEq g]
      exact hi
    rw [hsp, htl, zsmul_add]
    rw [add_assoc, ← add_assoc (splitSum (Path.cons h₀ (rest.append (.cons g p₂))) _),
        add_comm (splitSum (Path.cons h₀ (rest.append (.cons g p₂))) _), add_assoc, add_assoc]

private lemma evalDiff_smul {K : Type} [Field K] {A : AInfCat K} (α : PathLin A)
    {x y z w : A.Obj} {t₁ d t₂ : ℤ}
    (p₁ : Path A.Obj A.Hom x y t₁) (c : K) (f : A.Hom y z d) (p₂ : Path A.Obj A.Hom z w t₂) :
    evalDiff α (p₁.append (.cons (c • f) p₂)) =
      c * evalDiff α (p₁.append (.cons f p₂)) := by
  induction p₁ generalizing α with
  | @nil y' =>
    simp only [Path.append_nil_left, evalDiff_cast]
    unfold evalDiff
    rw [diffSum_cons (c • f) p₂ _ (fun h p' => α.eval_cast h p'),
        diffSum_cons f p₂ _ (fun h p' => α.eval_cast h p')]
    have hsp :
        splitSum (Path.cons (c • f) p₂) (fun q r => α.eval (Path.cons (A.m q) r)) =
        c * splitSum (Path.cons f p₂) (fun q r => α.eval (Path.cons (A.m q) r)) := by
      have hs := splitSum_append_smul α (Path.nil y') (Path.nil y') c f p₂
      simpa [Path.append_nil_left, splitSum_cast, α.eval_cons_m_cast] using hs
    have htl :
        diffSum p₂ (fun p' => α.eval (Path.cons (c • f) p')) =
        c * diffSum p₂ (fun p' => α.eval (Path.cons f p')) := by
      rw [← diffSum_mul_left]
      exact diffSum_congr p₂ (fun p' => α.eval_cons_smul c f p')
    rw [hsp, htl, zsmul_mul_left, ← mul_add]
  | @cons x₀ x₁ y' d₀ t₀ h₀ rest ih =>
    simp only [Path.cons_append, evalDiff_cast]
    unfold evalDiff
    rw [diffSum_cons h₀ (rest.append (.cons (c • f) p₂)) _ (fun h p' => α.eval_cast h p'),
        diffSum_cons h₀ (rest.append (.cons f p₂)) _ (fun h p' => α.eval_cast h p')]
    have hsp :
        splitSum (Path.cons h₀ (rest.append (.cons (c • f) p₂))) (fun q r => α.eval (Path.cons (A.m q) r)) =
        c * splitSum (Path.cons h₀ (rest.append (.cons f p₂))) (fun q r => α.eval (Path.cons (A.m q) r)) := by
      have hs := splitSum_append_smul α (Path.nil x₀) (Path.cons h₀ rest) c f p₂
      simpa [Path.cons_append, Path.append_nil_left, splitSum_cast, α.eval_cons_m_cast] using hs
    have htl :
        diffSum (rest.append (.cons (c • f) p₂)) (fun p' => α.eval (Path.cons h₀ p')) =
        c * diffSum (rest.append (.cons f p₂)) (fun p' => α.eval (Path.cons h₀ p')) := by
      have hi := ih (α.prepend h₀) f
      unfold evalDiff at hi
      have hEq : ∀ (u : A.Hom y' z d),
          diffSum (rest.append (.cons u p₂)) (fun p' => α.eval (Path.cons h₀ p')) =
          diffSum (rest.append (.cons u p₂)) (fun p' => (α.prepend h₀).eval p') :=
        fun u => diffSum_congr _ (fun p' => (α.prepend_eval h₀ p').symm)
      rw [hEq (c • f), hEq f]
      exact hi
    rw [hsp, htl, zsmul_mul_left, ← mul_add]

/-!
## 3. The Ornaghi counterexample $f, g : A \rightrightarrows B$
-/

local instance unitAddCommGroup : AddCommGroup Unit where
  add _ _ := ()
  add_assoc _ _ _ := rfl
  zero := ()
  zero_add _ := rfl
  add_zero _ := rfl
  nsmul _ _ := ()
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg _ := ()
  zsmul _ _ := ()
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel _ := rfl
  add_comm _ _ := rfl

local instance unitModule (K : Type) [Field K] : Module K Unit where
  smul _ _ := ()
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

private def HomIf (K : Type) (b : Bool) : Type :=
  match b with
  | true => K
  | false => Unit

local instance homIfAddCommGroup (K : Type) [Field K] : (b : Bool) → AddCommGroup (HomIf K b)
  | true => inferInstanceAs (AddCommGroup K)
  | false => unitAddCommGroup

local instance homIfModule (K : Type) [Field K] : (b : Bool) → Module K (HomIf K b)
  | true => inferInstanceAs (Module K K)
  | false => unitModule K

/-- Build a 1-object $A_\infty$-category with zero $m$ and `Hom () () d = HomIf K (pred d)`. -/
private abbrev zeroCat (K : Type) [Field K] (pred : ℤ → Bool) : AInfCat K where
  Obj := Unit
  Hom _ _ d := HomIf K (pred d)
  instAddCommGroup _ _ d := homIfAddCommGroup K (pred d)
  instModule _ _ d := homIfModule K (pred d)
  m _ := 0
  m_nil _ := rfl
  m_add _ _ _ _ := by simp
  m_smul _ _ _ _ := by simp
  stasheff _ := listSum_eq_zero_of_forall (fun _ _ => by simp)

private abbrev catA (K : Type) [Field K] : AInfCat K :=
  zeroCat K (fun d => decide (d = 0))

private abbrev catB (K : Type) [Field K] : AInfCat K :=
  zeroCat K (fun d => decide (d = 0 ∨ d = -1))

/-- Convert a degree-0 morphism of `catA K` to a scalar in `K`. -/
private def asK0 {K : Type} [Field K] {d : ℤ} (h : d = 0) (f : (catA K).Hom () () d) : K :=
  cast (show HomIf K (decide (d = 0)) = K by simp [h, HomIf]) f

/-- Embed a scalar `c : K` into `(catB K).Hom () () d` when `d = 0 ∨ d = -1`. -/
private def ofKB {K : Type} [Field K] {d : ℤ} (h : d = 0 ∨ d = -1) (c : K) :
    (catB K).Hom () () d :=
  cast (show K = HomIf K (decide (d = 0 ∨ d = -1)) by simp [h, HomIf]) c

private lemma ofKB_add {K : Type} [Field K] {d : ℤ} (h : d = 0 ∨ d = -1) (a b : K) :
    ofKB h (a + b) = ofKB h a + ofKB h b := by
  rcases h with rfl | rfl <;> rfl

private lemma ofKB_smul {K : Type} [Field K] {d : ℤ} (h : d = 0 ∨ d = -1) (c a : K) :
    ofKB h (c * a) = c • ofKB h a := by
  rcases h with rfl | rfl <;> rfl

private lemma ofKB_zero {K : Type} [Field K] {d : ℤ} (h : d = 0 ∨ d = -1) :
    ofKB h (0 : K) = 0 := by
  rcases h with rfl | rfl <;> rfl

private lemma asK0_add {K : Type} [Field K] {d : ℤ} (h : d = 0) (f g : (catA K).Hom () () d) :
    asK0 h (f + g) = asK0 h f + asK0 h g := by
  subst h; rfl

private lemma asK0_smul {K : Type} [Field K] {d : ℤ} (h : d = 0) (c : K) (f : (catA K).Hom () () d) :
    asK0 h (c • f) = c * asK0 h f := by
  subst h; rfl

private lemma asK0_zero {K : Type} [Field K] {d : ℤ} (h : d = 0) :
    asK0 h (0 : (catA K).Hom () () d) = 0 := by
  subst h; rfl

private def funFMap {K : Type} [Field K]
    {x y : (catA K).Obj} {t : ℤ} (p : Path (catA K).Obj (catA K).Hom x y t) :
    (catB K).Hom () () (t + 1) :=
  match p with
  | .nil _ => 0
  | .cons (d := d) f rest =>
    match rest with
    | .nil _ =>
      if h : d = 0 then
        ofKB (by omega) (asK0 h f)
      else 0
    | .cons (d := d₂) f₂ rest₂ =>
      match rest₂ with
      | .nil _ =>
        if h : d = 0 ∧ d₂ = 0 then
          ofKB (by omega) (asK0 h.1 f * asK0 h.2 f₂)
        else 0
      | .cons _ _ => 0

private lemma funFMap_cast {K : Type} [Field K] {x y : (catA K).Obj} {t₁ t₂ : ℤ} (h : t₁ = t₂)
    (p : Path (catA K).Obj (catA K).Hom x y t₁) :
    funFMap (p.cast h) = (by omega : t₁ + 1 = t₂ + 1) ▸ funFMap p := by
  subst h; rfl

private lemma barDiff_zero_mem {K : Type} [Field K] {A : AInfCat K}
    (hm : ∀ {x y : A.Obj} {t : ℤ} (q : Path A.Obj A.Hom x y t), A.m q = 0)
    {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t)
    {ε : ℤ} {p' : Path A.Obj A.Hom x y (t + 1)}
    (hp' : (ε, p') ∈ barDiff A.m p) :
    ∃ (u v : A.Obj) (t₁ d t₂ : ℤ) (h : t₁ + ((d - 1) + t₂) = t + 1)
      (p₁ : Path A.Obj A.Hom x u t₁) (p₂ : Path A.Obj A.Hom v y t₂),
      p' = (p₁.append (.cons (0 : A.Hom u v d) p₂)).cast h := by
  induction p generalizing ε with
  | nil _ => cases hp'
  | @cons x' y' z' d' t' f rest ih =>
    simp only [barDiff, List.mem_append, List.mem_map] at hp'
    rcases hp' with ⟨⟨u, tq, tr, ⟨hq⟩, q, ⟨r, _⟩⟩, _, heq⟩ | ⟨⟨ε', rest'⟩, hmem, heq⟩
    · injection heq with _ hp'eq
      refine ⟨x', u, 0, tq + 2, tr, by omega, Path.nil x', r, ?_⟩
      rw [← hp'eq, Path.append_nil_left, Path.cast_cast, hm q]
    · injection heq with _ hp'eq
      rcases ih hmem with ⟨u, v, t₁, d, t₂, h, p₁, p₂, rfl⟩
      refine ⟨u, v, (d' - 1) + t₁, d, t₂, by omega, Path.cons f p₁, p₂, ?_⟩
      rw [← hp'eq, Path.cons_append, Path.cast_cons, Path.cast_cast, Path.cast_cast]

private lemma hom_cast_zero {K : Type} [Field K] {A : AInfCat K}
    {x y : A.Obj} {d₁ d₂ : ℤ} (h : d₁ = d₂) :
    h ▸ (0 : A.Hom x y d₁) = 0 := by
  subst h; rfl

private lemma Path.length_cast {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    {x y : Obj} {t₁ t₂ : ℤ} (h : t₁ = t₂) (p : Path Obj Hom x y t₁) :
    (p.cast h).length = p.length := by
  subst h; rfl

private lemma Path.length_append {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    {x y z : Obj} {t₁ t₂ : ℤ} (p : Path Obj Hom x y t₁) (q : Path Obj Hom y z t₂) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [Path.append_nil_left, Path.length_cast, Path.length]
  | cons _ _ ih => simp [Path.cons_append, Path.length_cast, Path.length, ih]; omega

private lemma funFMap_of_ge3 {K : Type} [Field K]
    {x y : (catA K).Obj} {t : ℤ} (p : Path (catA K).Obj (catA K).Hom x y t)
    (h : 3 ≤ p.length) : funFMap p = 0 := by
  cases p with
  | nil _ => simp [Path.length] at h
  | cons _ r₁ =>
    cases r₁ with
    | nil _ => simp [Path.length] at h
    | cons _ r₂ =>
      cases r₂ with
      | nil _ => simp [Path.length] at h
      | cons _ _ => rfl

private lemma funFMap_zero_slot {K : Type} [Field K]
    {x y z w : (catA K).Obj} {t₁ d t₂ : ℤ}
    (p₁ : Path (catA K).Obj (catA K).Hom x y t₁)
    (p₂ : Path (catA K).Obj (catA K).Hom z w t₂) :
    funFMap (p₁.append (.cons (0 : (catA K).Hom y z d) p₂)) = 0 := by
  cases p₁ with
  | nil _ =>
    cases p₂ with
    | nil _ =>
      rw [Path.append_nil_left, funFMap_cast]
      dsimp only [funFMap]
      split_ifs with h
      · rw [asK0_zero, ofKB_zero, hom_cast_zero]
      · exact hom_cast_zero _
    | cons f₂ p₂' =>
      cases p₂' with
      | nil _ =>
        rw [Path.append_nil_left, funFMap_cast]
        dsimp only [funFMap]
        split_ifs with h
        · rw [asK0_zero, zero_mul, ofKB_zero, hom_cast_zero]
        · exact hom_cast_zero _
      | cons _ _ =>
        rw [Path.append_nil_left, funFMap_cast]
        exact hom_cast_zero _
  | cons f₁ p₁' =>
    cases p₁' with
    | nil _ =>
      cases p₂ with
      | nil _ =>
        rw [Path.cons_append, Path.append_nil_left, Path.cast_cons, Path.cast_cast, funFMap_cast]
        dsimp only [funFMap]
        split_ifs with h
        · rw [asK0_zero, mul_zero, ofKB_zero, hom_cast_zero]
        · exact hom_cast_zero _
      | cons _ _ =>
        rw [Path.cons_append, Path.append_nil_left, Path.cast_cons, Path.cast_cast, funFMap_cast]
        exact hom_cast_zero _
    | cons _ _ =>
      exact funFMap_of_ge3 _ (by simp [Path.length_append, Path.length]; omega)

private lemma hom_cast_add {K : Type} [Field K] {A : AInfCat K}
    {x y : A.Obj} {d₁ d₂ : ℤ} (h : d₁ = d₂) (a b : A.Hom x y d₁) :
    h ▸ (a + b) = (h ▸ a) + (h ▸ b) := by
  subst h; rfl

private lemma hom_cast_smul {K : Type} [Field K] {A : AInfCat K}
    {x y : A.Obj} {d₁ d₂ : ℤ} (h : d₁ = d₂) (c : K) (a : A.Hom x y d₁) :
    h ▸ (c • a) = c • (h ▸ a) := by
  subst h; rfl

private def funF (K : Type) [Field K] : AInfFunctor (catA K) (catB K) where
  obj _ := ()
  map := funFMap
  map_nil _ := rfl
  map_add := by
    intro x y z w t₁ d t₂ p₁ f g p₂
    cases p₁ with
    | nil _ =>
      cases p₂ with
      | nil _ =>
        rw [Path.append_nil_left, Path.append_nil_left, Path.append_nil_left,
            funFMap_cast, funFMap_cast, funFMap_cast, ← hom_cast_add (A := catB K)]
        congr 1; dsimp only [funFMap]
        split_ifs with h
        · rw [asK0_add, ofKB_add]
        · simp
      | cons h₂ p₂' =>
        cases p₂' with
        | nil _ =>
          rw [Path.append_nil_left, Path.append_nil_left, Path.append_nil_left,
              funFMap_cast, funFMap_cast, funFMap_cast, ← hom_cast_add (A := catB K)]
          congr 1; dsimp only [funFMap]
          split_ifs with h
          · rw [asK0_add, add_mul, ofKB_add]
          · simp
        | cons _ _ =>
          rw [Path.append_nil_left, Path.append_nil_left, Path.append_nil_left,
              funFMap_cast, funFMap_cast, funFMap_cast, ← hom_cast_add (A := catB K)]
          congr 1; exact (add_zero (0 : (catB K).Hom () () _)).symm
    | cons h₁ p₁' =>
      cases p₁' with
      | nil _ =>
        cases p₂ with
        | nil _ =>
          rw [Path.cons_append, Path.cons_append, Path.cons_append,
              Path.append_nil_left, Path.append_nil_left, Path.append_nil_left,
              Path.cast_cons, Path.cast_cons, Path.cast_cons,
              Path.cast_cast, Path.cast_cast, Path.cast_cast,
              funFMap_cast, funFMap_cast, funFMap_cast, ← hom_cast_add (A := catB K)]
          congr 1; dsimp only [funFMap]
          split_ifs with h
          · rw [asK0_add, mul_add, ofKB_add]
          · simp
        | cons _ _ =>
          rw [Path.cons_append, Path.cons_append, Path.cons_append,
              Path.append_nil_left, Path.append_nil_left, Path.append_nil_left,
              Path.cast_cons, Path.cast_cons, Path.cast_cons,
              Path.cast_cast, Path.cast_cast, Path.cast_cast,
              funFMap_cast, funFMap_cast, funFMap_cast, ← hom_cast_add (A := catB K)]
          congr 1; exact (add_zero (0 : (catB K).Hom () () _)).symm
      | cons _ _ =>
        rw [funFMap_of_ge3 _ (by simp [Path.length_append, Path.length]; omega),
            funFMap_of_ge3 _ (by simp [Path.length_append, Path.length]; omega),
            funFMap_of_ge3 _ (by simp [Path.length_append, Path.length]; omega), add_zero]
  map_smul := by
    intro x y z w t₁ d t₂ p₁ c f p₂
    cases p₁ with
    | nil _ =>
      cases p₂ with
      | nil _ =>
        rw [Path.append_nil_left, Path.append_nil_left,
            funFMap_cast, funFMap_cast, ← hom_cast_smul (A := catB K)]
        congr 1; dsimp only [funFMap]
        split_ifs with h
        · rw [asK0_smul, ofKB_smul]
        · simp
      | cons h₂ p₂' =>
        cases p₂' with
        | nil _ =>
          rw [Path.append_nil_left, Path.append_nil_left,
              funFMap_cast, funFMap_cast, ← hom_cast_smul (A := catB K)]
          congr 1; dsimp only [funFMap]
          split_ifs with h
          · rw [asK0_smul, mul_assoc, ofKB_smul]
          · simp
        | cons _ _ =>
          rw [Path.append_nil_left, Path.append_nil_left,
              funFMap_cast, funFMap_cast, ← hom_cast_smul (A := catB K)]
          congr 1; exact (smul_zero c : c • (0 : (catB K).Hom () () _) = 0).symm
    | cons h₁ p₁' =>
      cases p₁' with
      | nil _ =>
        cases p₂ with
        | nil _ =>
          rw [Path.cons_append, Path.cons_append,
              Path.append_nil_left, Path.append_nil_left,
              Path.cast_cons, Path.cast_cons,
              Path.cast_cast, Path.cast_cast,
              funFMap_cast, funFMap_cast, ← hom_cast_smul (A := catB K)]
          congr 1; dsimp only [funFMap]
          split_ifs with h
          · rw [asK0_smul, mul_left_comm, ofKB_smul]
          · simp
        | cons _ _ =>
          rw [Path.cons_append, Path.cons_append,
              Path.append_nil_left, Path.append_nil_left,
              Path.cast_cons, Path.cast_cons,
              Path.cast_cast, Path.cast_cast,
              funFMap_cast, funFMap_cast, ← hom_cast_smul (A := catB K)]
          congr 1; exact (smul_zero c : c • (0 : (catB K).Hom () () _) = 0).symm
      | cons _ _ =>
        rw [funFMap_of_ge3 _ (by simp [Path.length_append, Path.length]; omega),
            funFMap_of_ge3 _ (by simp [Path.length_append, Path.length]; omega), smul_zero]
  functor_eq := by
    intro x y t p
    have hL : listSum ((barMap (fun _ => ()) funFMap p).map (catB K).m) = 0 :=
      listSum_eq_zero_of_forall (fun _ _ => rfl)
    have hR : listSum ((barDiff (catA K).m p).map fun (ε, p') =>
        (by omega : (t + 1) + 1 = t + 2) ▸ (ε • funFMap p')) = 0 := by
      apply listSum_eq_zero_of_forall
      intro ⟨ε, p'⟩ hp'
      rcases barDiff_zero_mem (fun _ => rfl) p hp' with ⟨u, v, t₁, d, t₂, h, p₁, p₂, rfl⟩
      have h0 : funFMap ((p₁.append (.cons (0 : (catA K).Hom u v d) p₂)).cast h) = 0 := by
        rw [funFMap_cast, funFMap_zero_slot, hom_cast_zero (A := catB K)]
      dsimp only
      rw [h0, smul_zero, hom_cast_zero (A := catB K)]
    rw [hL, hR]

private def funG (K : Type) [Field K] : AInfFunctor (catA K) (catB K) where
  obj _ := ()
  map _ := 0
  map_nil _ := rfl
  map_add _ _ _ _ := by simp
  map_smul _ _ _ _ := by simp
  functor_eq _ := by
    rw [listSum_eq_zero_of_forall (fun _ _ => rfl),
        listSum_eq_zero_of_forall (fun ⟨_, _⟩ _ => by dsimp only; rw [smul_zero, hom_cast_zero (A := catB K)])]


/-!
## 4. Test categories `catE2` and `catD`
-/

private abbrev catE2 (K : Type) [Field K] : AInfCat K where
  Obj := Bool
  Hom _ _ _ := Unit
  instAddCommGroup _ _ _ := unitAddCommGroup
  instModule _ _ _ := unitModule K
  m _ := ()
  m_nil _ := rfl
  m_add _ _ _ _ := rfl
  m_smul _ _ _ _ := rfl
  stasheff _ := listSum_eq_zero_of_forall (fun _ _ => rfl)

/-- Any coequalizer `(R, q)` of `(funF K, funG K)` has a unique object `q.obj ()`. -/
private lemma coeq_obj_unique {K : Type} [Field K] {R : AInfCat K}
    {q : AInfFunctor (catB K) R}
    (hcoeq : IsCoequalizer (funF K) (funG K) R q) (x : R.Obj) :
    x = q.obj () := by
  let hTrue : AInfFunctor (catB K) (catE2 K) :=
    { obj := fun _ => true
      map := fun _ => ()
      map_nil := fun _ => rfl
      map_add := fun _ _ _ _ => rfl
      map_smul := fun _ _ _ _ => rfl
      functor_eq := fun _ => rfl }
  have hcomp : CompEqComp hTrue (funF K) (funG K) :=
    ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  let u₁ : AInfFunctor R (catE2 K) :=
    { obj := fun _ => true
      map := fun _ => ()
      map_nil := fun _ => rfl
      map_add := fun _ _ _ _ => rfl
      map_smul := fun _ _ _ _ => rfl
      functor_eq := fun _ => rfl }
  let u₂ : AInfFunctor R (catE2 K) :=
    { obj := fun y => @decide (y = q.obj ()) (Classical.propDecidable _)
      map := fun _ => ()
      map_nil := fun _ => rfl
      map_add := fun _ _ _ _ => rfl
      map_smul := fun _ _ _ _ => rfl
      functor_eq := fun _ => rfl }
  have hu₁ : CompEq u₁ q hTrue := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  have hu₂ : CompEq u₂ q hTrue :=
    ⟨fun _ => by change @decide (q.obj () = q.obj ()) (Classical.propDecidable _) = true; simp,
     fun _ _ _ => rfl⟩
  rcases hcoeq.2 (catE2 K) hTrue hcomp with ⟨u, _, huniq⟩
  have heq : u₁ = u₂ := (huniq u₁ hu₁).trans (huniq u₂ hu₂).symm
  have hobj : u₁.obj x = u₂.obj x := congrArg (fun F => F.obj x) heq
  change true = @decide (x = q.obj ()) (Classical.propDecidable _) at hobj
  have hdec : @decide (x = q.obj ()) (Classical.propDecidable _) = true := hobj.symm
  exact @of_decide_eq_true (x = q.obj ()) (Classical.propDecidable _) hdec

/-- Degree predicate for the test category `catD K N`: supported in degrees `1 - N` and `-N`. -/
private abbrev dPred (N : ℕ) (d : ℤ) : Bool :=
  decide (d = 1 - (N : ℤ) ∨ d = -(N : ℤ))

private def ofHomIf {K : Type} {b : Bool} (hb : b = true) (c : K) : HomIf K b :=
  hb ▸ c

private def toHomIf {K : Type} {b : Bool} (hb : b = true) (x : HomIf K b) : K :=
  cast (congrArg (HomIf K) hb) x

private lemma toHomIf_ofHomIf {K : Type} {b : Bool} (hb : b = true) (c : K) :
    toHomIf hb (ofHomIf hb c) = c := by
  subst hb; rfl

private lemma ofHomIf_toHomIf {K : Type} {b : Bool} (hb : b = true) (x : HomIf K b) :
    ofHomIf hb (toHomIf hb x) = x := by
  subst hb; rfl

private lemma ofHomIf_add {K : Type} [Field K] {b : Bool} (hb : b = true) (a c : K) :
    ofHomIf hb (a + c) = ofHomIf hb a + ofHomIf hb c := by
  subst hb; rfl

private lemma ofHomIf_smul {K : Type} [Field K] {b : Bool} (hb : b = true) (c a : K) :
    ofHomIf hb (c * a) = c • ofHomIf hb a := by
  subst hb; rfl

private lemma ofHomIf_zero {K : Type} [Field K] {b : Bool} (hb : b = true) :
    ofHomIf hb (0 : K) = 0 := by
  subst hb; rfl

private lemma toHomIf_add {K : Type} [Field K] {b : Bool} (hb : b = true) (x y : HomIf K b) :
    toHomIf hb (x + y) = toHomIf hb x + toHomIf hb y := by
  subst hb; rfl

private lemma toHomIf_smul {K : Type} [Field K] {b : Bool} (hb : b = true) (c : K) (x : HomIf K b) :
    toHomIf hb (c • x) = c * toHomIf hb x := by
  subst hb; rfl

private lemma toHomIf_zero {K : Type} [Field K] {b : Bool} (hb : b = true) :
    toHomIf hb (0 : HomIf K b) = 0 := by
  subst hb; rfl

private lemma toHomIf_zsmul {K : Type} [Field K] {b : Bool} (hb : b = true) (ε : ℤ) (x : HomIf K b) :
    toHomIf hb (ε • x) = ε • toHomIf hb x := by
  subst hb; rfl

private def ofKD {K : Type} [Field K] {N : ℕ} {d : ℤ}
    (h : d = 1 - (N : ℤ) ∨ d = -(N : ℤ)) (c : K) : HomIf K (dPred N d) :=
  ofHomIf (decide_eq_true h) c

private def toKD {K : Type} [Field K] {N : ℕ} {d : ℤ}
    (h : d = 1 - (N : ℤ) ∨ d = -(N : ℤ)) (x : HomIf K (dPred N d)) : K :=
  toHomIf (decide_eq_true h) x

private lemma toKD_ofKD {K : Type} [Field K] {N : ℕ} {d : ℤ}
    (h : d = 1 - (N : ℤ) ∨ d = -(N : ℤ)) (c : K) :
    toKD h (ofKD h c) = c :=
  toHomIf_ofHomIf (decide_eq_true h) c

private lemma ofKD_toKD {K : Type} [Field K] {N : ℕ} {d : ℤ}
    (h : d = 1 - (N : ℤ) ∨ d = -(N : ℤ)) (x : HomIf K (dPred N d)) :
    ofKD h (toKD h x) = x :=
  ofHomIf_toHomIf (decide_eq_true h) x

private lemma ofKD_add {K : Type} [Field K] {N : ℕ} {d : ℤ}
    (h : d = 1 - (N : ℤ) ∨ d = -(N : ℤ)) (a b : K) :
    ofKD h (a + b) = ofKD h a + ofKD h b :=
  ofHomIf_add (decide_eq_true h) a b

private lemma ofKD_smul {K : Type} [Field K] {N : ℕ} {d : ℤ}
    (h : d = 1 - (N : ℤ) ∨ d = -(N : ℤ)) (c a : K) :
    ofKD h (c * a) = c • ofKD h a :=
  ofHomIf_smul (decide_eq_true h) c a

private lemma ofKD_zero {K : Type} [Field K] {N : ℕ} {d : ℤ}
    (h : d = 1 - (N : ℤ) ∨ d = -(N : ℤ)) :
    ofKD h (0 : K) = 0 :=
  ofHomIf_zero (decide_eq_true h)

private lemma toKD_add {K : Type} [Field K] {N : ℕ} {d : ℤ}
    (h : d = 1 - (N : ℤ) ∨ d = -(N : ℤ)) (x y : HomIf K (dPred N d)) :
    toKD h (x + y) = toKD h x + toKD h y :=
  toHomIf_add (decide_eq_true h) x y

private lemma toKD_smul {K : Type} [Field K] {N : ℕ} {d : ℤ}
    (h : d = 1 - (N : ℤ) ∨ d = -(N : ℤ)) (c : K) (x : HomIf K (dPred N d)) :
    toKD h (c • x) = c * toKD h x :=
  toHomIf_smul (decide_eq_true h) c x

private lemma toKD_zero {K : Type} [Field K] {N : ℕ} {d : ℤ}
    (h : d = 1 - (N : ℤ) ∨ d = -(N : ℤ)) :
    toKD h (0 : HomIf K (dPred N d)) = 0 :=
  toHomIf_zero (decide_eq_true h)

private lemma toKD_zsmul {K : Type} [Field K] {N : ℕ} {d : ℤ}
    (h : d = 1 - (N : ℤ) ∨ d = -(N : ℤ)) (ε : ℤ) (x : HomIf K (dPred N d)) :
    toKD h (ε • x) = ε • toKD h x :=
  toHomIf_zsmul (decide_eq_true h) ε x

private lemma toKD_cast {K : Type} [Field K] {N : ℕ} {d₁ d₂ : ℤ} (heq : d₁ = d₂)
    (h₁ : d₁ = 1 - (N : ℤ) ∨ d₁ = -(N : ℤ)) (h₂ : d₂ = 1 - (N : ℤ) ∨ d₂ = -(N : ℤ))
    (x : HomIf K (dPred N d₁)) :
    toKD h₂ (heq ▸ x) = toKD h₁ x := by
  subst heq; rfl

private lemma toKD_listSum {K : Type} [Field K] {N : ℕ} {d : ℤ}
    (h : d = 1 - (N : ℤ) ∨ d = -(N : ℤ)) (l : List (HomIf K (dPred N d))) :
    toKD h (listSum l) = listSum (l.map (toKD h)) := by
  induction l with
  | nil => exact toKD_zero h
  | cons a l ih => simp only [listSum_cons, List.map_cons, toKD_add, ih]

private lemma homIf_eq_zero_of_false {K : Type} [Field K] {b : Bool} (hb : b = false)
    (x : HomIf K b) : x = 0 := by
  subst hb; rfl

/-- The $A_\infty$-operation `m` on `catD K N`: identity from degree `-N` to degree `1 - N`,
and zero everywhere else. -/
private def catDM {K : Type} [Field K] (N : ℕ)
    {x y : Unit} {t : ℤ} (p : Path Unit (fun _ _ d => HomIf K (dPred N d)) x y t) :
    HomIf K (dPred N (t + 2)) :=
  match p with
  | .nil _ => 0
  | .cons (d := d) f rest =>
    match rest with
    | .nil _ =>
      if h : d = -(N : ℤ) then
        ofKD (by omega) (toKD (Or.inr h) f)
      else 0
    | .cons _ _ => 0

private lemma catDM_cast {K : Type} [Field K] (N : ℕ)
    {x y : Unit} {t₁ t₂ : ℤ} (h : t₁ = t₂)
    (p : Path Unit (fun _ _ d => HomIf K (dPred N d)) x y t₁) :
    catDM N (p.cast h) = (by omega : t₁ + 2 = t₂ + 2) ▸ catDM N p := by
  subst h; rfl

private lemma catDM_of_ge2 {K : Type} [Field K] (N : ℕ)
    {x y : Unit} {t : ℤ} (p : Path Unit (fun _ _ d => HomIf K (dPred N d)) x y t)
    (h : 2 ≤ p.length) : catDM N p = 0 := by
  cases p with
  | nil _ => simp [Path.length] at h
  | cons _ rest =>
    cases rest with
    | nil _ => simp [Path.length] at h
    | cons _ _ => rfl

private lemma catDM_zero_cast {K : Type} [Field K] (N : ℕ) {d₁ d₂ : ℤ} (h : d₁ = d₂) :
    h ▸ (0 : HomIf K (dPred N d₁)) = 0 := by
  subst h; rfl

private lemma catDM_add_cast {K : Type} [Field K] (N : ℕ) {d₁ d₂ : ℤ} (h : d₁ = d₂)
    (a b : HomIf K (dPred N d₁)) :
    h ▸ (a + b) = (h ▸ a) + (h ▸ b) := by
  subst h; rfl

private lemma catDM_smul_cast {K : Type} [Field K] (N : ℕ) {d₁ d₂ : ℤ} (h : d₁ = d₂)
    (c : K) (a : HomIf K (dPred N d₁)) :
    h ▸ (c • a) = c • (h ▸ a) := by
  subst h; rfl

private lemma nonemptySplits_length_sum {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    {x y : Obj} {t : ℤ} (p : Path Obj Hom x y t)
    (s : (u : Obj) × (tq : ℤ) × (tr : ℤ) × (PLift (tq + tr = t)) ×
      Path Obj Hom x u tq × { r : Path Obj Hom u y tr // r.length < p.length })
    (hs : s ∈ nonemptySplits p) :
    s.2.2.2.2.1.length + s.2.2.2.2.2.1.length = p.length := by
  induction p with
  | nil _ => cases hs
  | cons g r0 ih =>
    simp only [nonemptySplits, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨u', tq', tr', ⟨h'⟩, q', ⟨r', hr'⟩⟩, hs', rfl⟩
    · simp [Path.length_cast, Path.length]; omega
    · have hih := ih ⟨u', tq', tr', ⟨h'⟩, q', ⟨r', hr'⟩⟩ hs'
      simp only [Path.length] at hih ⊢; omega

private lemma barDiff_mem_length_ge_one {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    (m : ∀ {x y : Obj} {t : ℤ}, Path Obj Hom x y t → Hom x y (t + 2))
    {x y : Obj} {t : ℤ} (p : Path Obj Hom x y t)
    {ε : ℤ} {p' : Path Obj Hom x y (t + 1)}
    (h : (ε, p') ∈ barDiff m p) : 1 ≤ p'.length := by
  cases p with
  | nil _ => cases h
  | cons _ _ =>
    simp only [barDiff, List.mem_append, List.mem_map] at h
    rcases h with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
    · injection heq with _ hp; rw [← hp, Path.length_cast, Path.length]; omega
    · injection heq with _ hp; rw [← hp, Path.length_cast, Path.length]; omega

private abbrev catD (K : Type) [Field K] (N : ℕ) : AInfCat K where
  Obj := Unit
  Hom _ _ d := HomIf K (dPred N d)
  instAddCommGroup _ _ d := homIfAddCommGroup K (dPred N d)
  instModule _ _ d := homIfModule K (dPred N d)
  m := catDM N
  m_nil _ := rfl
  m_add := by
    intro x y z w t₁ d t₂ p₁ f g p₂
    cases p₁ with
    | nil _ =>
      cases p₂ with
      | nil _ =>
        rw [Path.append_nil_left, Path.append_nil_left, Path.append_nil_left,
            catDM_cast, catDM_cast, catDM_cast, ← catDM_add_cast]
        congr 1; dsimp only [catDM]
        split_ifs with h
        · rw [toKD_add, ofKD_add]
        · simp
      | cons _ _ =>
        rw [catDM_of_ge2 N _ (by simp [Path.length_append, Path.length]),
            catDM_of_ge2 N _ (by simp [Path.length_append, Path.length]),
            catDM_of_ge2 N _ (by simp [Path.length_append, Path.length]), add_zero]
    | cons _ _ =>
      rw [catDM_of_ge2 N _ (by simp [Path.length_append, Path.length]; omega),
          catDM_of_ge2 N _ (by simp [Path.length_append, Path.length]; omega),
          catDM_of_ge2 N _ (by simp [Path.length_append, Path.length]; omega), add_zero]
  m_smul := by
    intro x y z w t₁ d t₂ p₁ c f p₂
    cases p₁ with
    | nil _ =>
      cases p₂ with
      | nil _ =>
        rw [Path.append_nil_left, Path.append_nil_left,
            catDM_cast, catDM_cast, ← catDM_smul_cast]
        congr 1; dsimp only [catDM]
        split_ifs with h
        · rw [toKD_smul, ofKD_smul]
        · simp
      | cons _ _ =>
        rw [catDM_of_ge2 N _ (by simp [Path.length_append, Path.length]),
            catDM_of_ge2 N _ (by simp [Path.length_append, Path.length]), smul_zero]
    | cons _ _ =>
      rw [catDM_of_ge2 N _ (by simp [Path.length_append, Path.length]; omega),
          catDM_of_ge2 N _ (by simp [Path.length_append, Path.length]; omega), smul_zero]
  stasheff := by
    intro x y t p
    cases x; cases y
    cases p with
    | nil _ => rfl
    | @cons _ _ _ d _ f rest =>
      cases rest with
      | nil _ =>
        simp only [barDiff, nonemptySplits, List.map_cons, List.map_nil, List.append_nil,
          listSum, add_zero, one_zsmul]
        rw [catDM_cast]
        by_cases houter : (d - 1) + 2 = -(N : ℤ)
        · have hinner : ¬ d = -(N : ℤ) := by omega
          have hcat : catDM N (x := ()) ((Path.cons (x := ()) f (Path.nil ())).cast (by omega : d - 1 + 0 = d - 1)) = 0 := by
            rw [catDM_cast]; dsimp only [catDM]; rw [dif_neg hinner, catDM_zero_cast]
          rw [hcat]
          dsimp only [catDM]
          rw [dif_pos houter, toKD_zero, ofKD_zero, catDM_zero_cast]
        · dsimp only [catDM]
          rw [dif_neg houter, catDM_zero_cast]
      | cons f₂ rest₂ =>
        apply listSum_eq_zero_of_forall
        intro ⟨ε, p'⟩ hp'
        dsimp only
        have h0 : catDM N p' = 0 := by
          rw [barDiff, List.mem_append, List.mem_map, List.mem_map] at hp'
          rcases hp' with ⟨⟨u, tq, tr, ⟨hq⟩, q, ⟨r, hr⟩⟩, hmem, heq⟩ | ⟨⟨ε', rest'⟩, hmem, heq⟩
          · injection heq with _ hp'eq
            rw [← hp'eq, catDM_cast]
            cases r with
            | nil _ =>
              have hsum := nonemptySplits_length_sum (Path.cons f (Path.cons f₂ rest₂))
                ⟨(), tq, 0, ⟨hq⟩, q, ⟨Path.nil (), hr⟩⟩ hmem
              simp only [Path.length] at hsum
              have hqlen : 2 ≤ q.length := by omega
              rw [catDM_of_ge2 N q hqlen]
              dsimp only [catDM]
              split_ifs
              · rw [toKD_zero, ofKD_zero, catDM_zero_cast]
              · exact catDM_zero_cast N _
            | cons _ _ =>
              rw [catDM_of_ge2 N _ (by simp [Path.length]), catDM_zero_cast]
          · injection heq with _ hp'eq
            rw [← hp'eq, catDM_cast]
            have hlen := barDiff_mem_length_ge_one (catDM N) (Path.cons f₂ rest₂) hmem
            rw [catDM_of_ge2 N _ (by simp [Path.length]; omega), catDM_zero_cast]
        rw [h0, smul_zero]

/-- A $K$-multilinear functional on paths of shifted degree `target` in `A`. -/
private structure PathLinAt {K : Type} [Field K] (A : AInfCat K) (target : ℤ) where
  eval : ∀ {x y : A.Obj}, Path A.Obj A.Hom x y target → K
  eval_add : ∀ {x y z w : A.Obj} {t₁ d t₂ : ℤ} (h : t₁ + ((d - 1) + t₂) = target)
      (p₁ : Path A.Obj A.Hom x y t₁) (f g : A.Hom y z d) (p₂ : Path A.Obj A.Hom z w t₂),
      eval ((p₁.append (.cons (f + g) p₂)).cast h) =
        eval ((p₁.append (.cons f p₂)).cast h) + eval ((p₁.append (.cons g p₂)).cast h)
  eval_smul : ∀ {x y z w : A.Obj} {t₁ d t₂ : ℤ} (h : t₁ + ((d - 1) + t₂) = target)
      (p₁ : Path A.Obj A.Hom x y t₁) (c : K) (f : A.Hom y z d) (p₂ : Path A.Obj A.Hom z w t₂),
      eval ((p₁.append (.cons (c • f) p₂)).cast h) =
        c * eval ((p₁.append (.cons f p₂)).cast h)

private lemma PathLinAt.ext {K : Type} [Field K] {A : AInfCat K} {target : ℤ}
    {α β : PathLinAt A target} (h : ∀ {x y : A.Obj} (p : Path A.Obj A.Hom x y target), α.eval p = β.eval p) :
    α = β := by
  cases α; cases β
  congr
  funext x y p
  exact h p

private def PathLinAt.toPathLin {K : Type} [Field K] {A : AInfCat K} {target : ℤ}
    (α : PathLinAt A target) : PathLin A where
  eval := fun {x y t} p => if h : t = target then α.eval (p.cast h) else 0
  eval_add := by
    intro x y z w t₁ d t₂ p₁ f g p₂
    by_cases h : t₁ + ((d - 1) + t₂) = target
    · simp only [dif_pos h]; exact α.eval_add h p₁ f g p₂
    · simp [h]
  eval_smul := by
    intro x y z w t₁ d t₂ p₁ c f p₂
    by_cases h : t₁ + ((d - 1) + t₂) = target
    · simp only [dif_pos h]; exact α.eval_smul h p₁ c f p₂
    · simp [h]

private lemma barMap_mem_length_ge_one {Obj₁ Obj₂ : Type}
    {Hom₁ : Obj₁ → Obj₁ → ℤ → Type} {Hom₂ : Obj₂ → Obj₂ → ℤ → Type}
    (obj : Obj₁ → Obj₂)
    (F : ∀ {x y : Obj₁} {t : ℤ}, Path Obj₁ Hom₁ x y t → Hom₂ (obj x) (obj y) (t + 1))
    {x y : Obj₁} {t : ℤ} (p : Path Obj₁ Hom₁ x y t) (hp : 1 ≤ p.length)
    {p' : Path Obj₂ Hom₂ (obj x) (obj y) t} (hmem : p' ∈ barMap obj F p) :
    1 ≤ p'.length := by
  cases p with
  | nil _ => simp [Path.length] at hp
  | cons f rest =>
    rw [barMap] at hmem
    simp only [List.mem_flatMap, List.mem_map] at hmem
    rcases hmem with ⟨_, _, _, _, rfl⟩
    simp [Path.length_cast, Path.length]

/-- In `nonemptySplits p` for a nonempty path `p`, any function `G q r` that vanishes whenever
`1 ≤ r.length` sums to `G p (.nil y)`. -/
private lemma listSum_nonemptySplits_only_nil {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    {M : Type} [AddCommGroup M]
    {x y : Obj} {t : ℤ} (p : Path Obj Hom x y t) (hp : 1 ≤ p.length)
    (G : ∀ {u : Obj} {tq tr : ℤ}, Path Obj Hom x u tq → Path Obj Hom u y tr → M)
    (hGcast : ∀ {u : Obj} {tq₁ tq₂ tr : ℤ} (h : tq₁ = tq₂) (q : Path Obj Hom x u tq₁) (r : Path Obj Hom u y tr),
      G (q.cast h) r = G q r)
    (hGzero : ∀ {u : Obj} {tq tr : ℤ} (q : Path Obj Hom x u tq) (r : Path Obj Hom u y tr),
      1 ≤ r.length → G q r = 0) :
    listSum ((nonemptySplits p).map fun ⟨_, _, _, _, q, ⟨r, _⟩⟩ => G q r) =
      G p (Path.nil y) := by
  induction p with
  | nil _ => simp [Path.length] at hp
  | @cons x1 y1 z1 d1 t1 f rest ih =>
    simp only [nonemptySplits, List.map_cons, listSum_cons, List.map_map]
    cases rest with
    | nil _ =>
      simp only [nonemptySplits, List.map_nil, listSum, add_zero]
      exact hGcast _ _ _
    | cons f2 r2 =>
      rw [hGzero _ _ (by simp [Path.length]), zero_add]
      have hih := ih (by simp [Path.length])
        (fun q r => G (Path.cons f q) r)
        (fun h q r => by rw [Path.cast_cons, hGcast])
        (fun q r hr => hGzero (Path.cons f q) r hr)
      exact hih

private lemma listSum_flatMap {α β M : Type} [AddCommGroup M]
    (l : List α) (f : α → List β) (g : β → M) :
    listSum ((l.flatMap f).map g) = listSum (l.map fun a => listSum ((f a).map g)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, listSum_append, List.map_cons, listSum_cons, ih]

/-- For a nonempty path `p`, `listSum ((barMap obj F p).map (catD K N).m)` picks out only `F p`
when `t = -N - 1`, and vanishes otherwise. -/
private lemma listSum_barMap_catDM_eq {K : Type} [Field K] (N : ℕ)
    {Obj₁ : Type} {Hom₁ : Obj₁ → Obj₁ → ℤ → Type}
    (obj : Obj₁ → Unit)
    (F : ∀ {x y : Obj₁} {t : ℤ}, Path Obj₁ Hom₁ x y t → (catD K N).Hom (obj x) (obj y) (t + 1))
    {x y : Obj₁} {t : ℤ} (p : Path Obj₁ Hom₁ x y t) (hp : 1 ≤ p.length) :
    listSum ((barMap obj F p).map (catD K N).m) =
      if h : t = -(N : ℤ) - 1 then
        ofKD (by omega) (toKD (by omega) (F p))
      else 0 := by
  have h1 : listSum ((barMap obj F p).map (catD K N).m) =
      listSum ((nonemptySplits p).map fun ⟨_, _, _, ⟨h⟩, q, ⟨r, _⟩⟩ =>
        listSum (((barMap obj F r).map fun r' =>
          (Path.cons (F q) r').cast (by omega)).map (catDM N))) := by
    cases p with
    | nil _ => simp [Path.length] at hp
    | cons f rest =>
      rw [barMap, listSum_flatMap]
  rw [h1]
  have h2 := listSum_nonemptySplits_only_nil p hp
    (fun {u tq tr} q r =>
      if h : tq + tr = t then
        listSum (((barMap obj F r).map fun r' =>
          (Path.cons (F q) r').cast (by omega : (tq + 1 - 1) + tr = t)).map (catDM N))
      else 0)
    (by
      intro u tq₁ tq₂ tr hq q r
      subst hq; rfl)
    (by
      intro u tq tr q r hr
      split_ifs with h
      · apply listSum_eq_zero_of_forall
        intro p' hp'
        simp only [List.mem_map] at hp'
        rcases hp' with ⟨r', hr', rfl⟩
        have hr'len := barMap_mem_length_ge_one obj F r hr hr'
        exact catDM_of_ge2 N _ (by simp [Path.length_cast, Path.length]; omega)
      · rfl)
  have hmatch :
      listSum ((nonemptySplits p).map fun ⟨_, _, _, ⟨h⟩, q, ⟨r, _⟩⟩ =>
        listSum (((barMap obj F r).map fun r' =>
          (Path.cons (F q) r').cast (by omega)).map (catDM N))) =
      listSum ((nonemptySplits p).map fun ⟨_, tq, tr, _, q, ⟨r, _⟩⟩ =>
        if h : tq + tr = t then
          listSum (((barMap obj F r).map fun r' =>
            (Path.cons (F q) r').cast (by omega : (tq + 1 - 1) + tr = t)).map (catDM N))
        else 0) := by
    apply listSum_map_congr
    intro ⟨u, tq, tr, ⟨h⟩, q, ⟨r, _⟩⟩ _
    simp only [dif_pos h]
  rw [hmatch, h2, dif_pos (Int.add_zero t)]
  simp only [barMap, List.map_cons, List.map_nil, listSum, add_zero]
  rw [catDM_cast]
  dsimp only [catDM]
  split_ifs with h1 h2 h3
  · have hcast : ∀ {d₁ d₂ : ℤ} (heq : d₁ = d₂) (hd₁ : d₁ = 1 - (N : ℤ) ∨ d₁ = -(N : ℤ))
        (hd₂ : d₂ = 1 - (N : ℤ) ∨ d₂ = -(N : ℤ)) (c : K),
        heq ▸ ofKD hd₁ c = ofKD hd₂ c := by
      intro d₁ d₂ heq hd₁ hd₂ c; subst heq; rfl
    exact hcast (by omega) (by omega) (by omega) (toKD (by omega) (F p))
  · exfalso; omega
  · exfalso; omega
  · exact catDM_zero_cast N _

/-- Build an $A_\infty$-functor `R → catD K N` from a multilinear functional `α : PathLinAt R (-N)`. -/
private def mkFunD {K : Type} [Field K] {R : AInfCat K} (N : ℕ) (hN : 1 ≤ N)
    (α : PathLinAt R (-(N : ℤ))) : AInfFunctor R (catD K N) where
  obj _ := ()
  map := fun {x y t} p =>
    if h1 : t = -(N : ℤ) then
      ofKD (by omega) (α.eval (p.cast h1))
    else if h2 : t = -(N : ℤ) - 1 then
      ofKD (by omega) (evalDiff α.toPathLin p)
    else 0
  map_nil := fun x => by
    have hn1 : (0 : ℤ) ≠ -(N : ℤ) := by omega
    have hn2 : (0 : ℤ) ≠ -(N : ℤ) - 1 := by omega
    simp [hn1, hn2]
  map_add := by
    intro x y z w t₁ d t₂ p₁ f g p₂
    by_cases h1 : t₁ + ((d - 1) + t₂) = -(N : ℤ)
    · simp only [dif_pos h1, α.eval_add h1 p₁ f g p₂, ofKD_add]
    · by_cases h2 : t₁ + ((d - 1) + t₂) = -(N : ℤ) - 1
      · simp only [dif_neg h1, dif_pos h2, evalDiff_add α.toPathLin p₁ f g p₂, ofKD_add]
      · simp [h1, h2]
  map_smul := by
    intro x y z w t₁ d t₂ p₁ c f p₂
    by_cases h1 : t₁ + ((d - 1) + t₂) = -(N : ℤ)
    · simp only [dif_pos h1, α.eval_smul h1 p₁ c f p₂, ofKD_smul]
    · by_cases h2 : t₁ + ((d - 1) + t₂) = -(N : ℤ) - 1
      · simp only [dif_neg h1, dif_pos h2, evalDiff_smul α.toPathLin p₁ c f p₂, ofKD_smul]
      · simp [h1, h2]
  functor_eq := by
    intro x y t p
    cases p with
    | nil _ => simp [barMap, barDiff, catDM, listSum]
    | @cons _ _ _ d t' f rest =>
      have hL := listSum_barMap_catDM_eq N (fun _ => ())
        (fun {x y t} p =>
          if h1 : t = -(N : ℤ) then
            ofKD (by omega) (α.eval (p.cast h1))
          else if h2 : t = -(N : ℤ) - 1 then
            ofKD (by omega) (evalDiff α.toPathLin p)
          else 0)
        (Path.cons f rest) (by simp [Path.length])
      rw [hL]
      by_cases h1 : (d - 1 + t') = -(N : ℤ) - 1
      · have hne : (d - 1 + t') ≠ -(N : ℤ) := by omega
        simp only [dif_pos h1, dif_neg hne, toKD_ofKD]
        apply Eq.trans _ (ofKD_toKD (by omega : (d - 1 + t') + 2 = 1 - (N : ℤ) ∨ (d - 1 + t') + 2 = -(N : ℤ)) _)
        congr 1
        rw [toKD_listSum, List.map_map]
        unfold evalDiff diffSum
        apply listSum_map_congr
        intro ⟨ε, p'⟩ _
        dsimp only [Function.comp_apply]
        rw [toKD_cast (by omega) (by omega) (by omega), toKD_zsmul]
        have hp't : (d - 1 + t') + 1 = -(N : ℤ) := by omega
        simp only [dif_pos hp't, toKD_ofKD]
        unfold PathLinAt.toPathLin
        simp only [dif_pos hp't]
      · simp only [dif_neg h1]
        by_cases h2 : (d - 1 + t') = -(N : ℤ) - 2
        · apply Eq.trans (ofKD_zero (by omega : (d - 1 + t') + 2 = 1 - (N : ℤ) ∨ (d - 1 + t') + 2 = -(N : ℤ))).symm
          apply Eq.trans _ (ofKD_toKD (by omega : (d - 1 + t') + 2 = 1 - (N : ℤ) ∨ (d - 1 + t') + 2 = -(N : ℤ)) _)
          congr 1
          symm
          rw [toKD_listSum, List.map_map]
          have hb2 := evalDiff_evalDiff_eq_zero α.toPathLin (Path.cons f rest)
          rw [← hb2]
          unfold diffSum
          apply listSum_map_congr
          intro ⟨ε, p'⟩ _
          dsimp only [Function.comp_apply]
          rw [toKD_cast (by omega) (by omega) (by omega), toKD_zsmul]
          have hne' : (d - 1 + t') + 1 ≠ -(N : ℤ) := by omega
          have heq' : (d - 1 + t') + 1 = -(N : ℤ) - 1 := by omega
          simp only [dif_neg hne', dif_pos heq', toKD_ofKD]
        · symm
          exact homIf_eq_zero_of_false (by simp [dPred]; omega) _

/-- Extract the underlying `PathLinAt R (-N)` from a functor `H : AInfFunctor R (catD K N)`. -/
private def extractAlpha {K : Type} [Field K] {R : AInfCat K} (N : ℕ)
    (H : AInfFunctor R (catD K N)) : PathLinAt R (-(N : ℤ)) where
  eval := fun p => toKD (by omega) (H.map p)
  eval_add := by
    intro x y z w t₁ d t₂ h p₁ f g p₂
    have hm := H.map_add p₁ f g p₂
    have hcast : ∀ {u v : R.Obj} {a b : ℤ} (hab : a = b) (q : Path R.Obj R.Hom u v a),
        H.map (q.cast hab) = (by omega : a + 1 = b + 1) ▸ H.map q := by
      intro u v a b hab q; subst hab; rfl
    rw [hcast h, hcast h, hcast h, toKD_cast (by omega) (by omega) (by omega),
        toKD_cast (by omega) (by omega) (by omega),
        toKD_cast (by omega) (by omega) (by omega), hm, toKD_add]
  eval_smul := by
    intro x y z w t₁ d t₂ h p₁ c f p₂
    have hm := H.map_smul p₁ c f p₂
    have hcast : ∀ {u v : R.Obj} {a b : ℤ} (hab : a = b) (q : Path R.Obj R.Hom u v a),
        H.map (q.cast hab) = (by omega : a + 1 = b + 1) ▸ H.map q := by
      intro u v a b hab q; subst hab; rfl
    rw [hcast h, hcast h, toKD_cast (by omega) (by omega) (by omega),
        toKD_cast (by omega) (by omega) (by omega), hm, toKD_smul]

private lemma extractAlpha_mkFunD {K : Type} [Field K] {R : AInfCat K} (N : ℕ) (hN : 1 ≤ N)
    (α : PathLinAt R (-(N : ℤ))) :
    extractAlpha N (mkFunD N hN α) = α := by
  apply PathLinAt.ext
  intro x y p
  simp [extractAlpha, mkFunD, toKD_ofKD, Path.cast]

private def aGen (K : Type) [Field K] : (catA K).Hom () () 0 := (1 : K)

/-- Generators `b₁` (degree `0`, shifted degree `-1`) and `b₂` (degree `-1`, shifted degree `-2`) of `catB K`. -/
private def b1 (K : Type) [Field K] : (catB K).Hom () () 0 := ofKB (Or.inl rfl) 1
private def b2 (K : Type) [Field K] : (catB K).Hom () () (-1) := ofKB (Or.inr rfl) 1

/-- Path of `n` copies of `aGen` in `catA K`, of shifted degree `-n`. -/
private def aPath (K : Type) [Field K] : (n : ℕ) → Path (catA K).Obj (catA K).Hom () () (-(n : ℤ))
  | 0 => Path.nil ()
  | n + 1 => (Path.cons (aGen K) (aPath K n)).cast (by omega)

/-- Weight of a word in `{b₁ (false), b₂ (true)}`: `false` has weight 1, `true` has weight 2. -/
private def wordWeight : List Bool → ℕ
  | [] => 0
  | false :: w => 1 + wordWeight w
  | true :: w => 2 + wordWeight w

/-- All words in `{false, true}` of weight `n` (count = Fibonacci number $\Phi_n$). -/
private def words : ℕ → List (List Bool)
  | 0 => [[]]
  | 1 => [[false]]
  | n + 2 => (words (n + 1)).map (false :: ·) ++ (words n).map (true :: ·)

/-- Path in `catB K` corresponding to a word `w : List Bool`, of shifted degree `-(wordWeight w)`. -/
private def bWordPath (K : Type) [Field K] :
    (w : List Bool) → Path (catB K).Obj (catB K).Hom () () (-(wordWeight w : ℤ))
  | [] => Path.nil ()
  | false :: w => (Path.cons (b1 K) (bWordPath K w)).cast (by simp [wordWeight]; omega)
  | true :: w => (Path.cons (b2 K) (bWordPath K w)).cast (by simp [wordWeight]; omega)

private lemma wordWeight_mem_words {n : ℕ} {w : List Bool} (hw : w ∈ words n) :
    wordWeight w = n := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [words, List.mem_singleton] at hw
      subst hw; rfl
    | 1 =>
      simp only [words, List.mem_singleton] at hw
      subst hw; rfl
    | n + 2 =>
      simp only [words, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
      · have := ih (n + 1) (by omega) hw'
        simp [wordWeight, this]; omega
      · have := ih n (by omega) hw'
        simp [wordWeight, this]; omega

private lemma mem_words_of_wordWeight {w : List Bool} :
    w ∈ words (wordWeight w) := by
  induction w with
  | nil => simp [wordWeight, words]
  | cons b w ih =>
    cases b
    · -- false :: w
      change false :: w ∈ words (1 + wordWeight w)
      cases hw : wordWeight w with
      | zero =>
        have hnil : w = [] := by
          cases w with
          | nil => rfl
          | cons b' _ => cases b' <;> simp [wordWeight] at hw
        subst hnil; simp [words]
      | succ k =>
        have hstep : 1 + (k + 1) = k + 2 := by omega
        rw [hstep, words, List.mem_append]
        left
        rw [List.mem_map]
        exact ⟨w, hw ▸ ih, rfl⟩
    · -- true :: w
      change true :: w ∈ words (2 + wordWeight w)
      have hstep : 2 + wordWeight w = wordWeight w + 2 := by omega
      rw [hstep, words, List.mem_append]
      right
      rw [List.mem_map]
      exact ⟨w, ih, rfl⟩

private lemma nodup_words (n : ℕ) : (words n).Nodup := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [words]
    | 1 => simp [words]
    | n + 2 =>
      simp only [words, List.nodup_append]
      refine ⟨List.Pairwise.map (false :: ·) (fun _ _ h h' => h (by injection h')) (ih (n + 1) (by omega)),
              List.Pairwise.map (true :: ·) (fun _ _ h h' => h (by injection h')) (ih n (by omega)), ?_⟩
      intro a ha b hb hab
      simp only [List.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, rfl⟩
      injection hab with hbool
      cases hbool

private lemma words_ne_nil (n : ℕ) : words n ≠ [] := by
  match n with
  | 0 => simp [words]
  | 1 => simp [words]
  | n + 2 =>
    have h1 := words_ne_nil (n + 1)
    simp [words, h1]

private def aScale {K : Type} [Field K] :
    ∀ {x y : (catA K).Obj} {t : ℤ}, Path (catA K).Obj (catA K).Hom x y t → K
  | _, _, _, .nil _ => 1
  | _, _, _, .cons (d := d) f rest =>
    if h : d = 0 then asK0 h f * aScale rest else 0

private lemma aScale_cast {K : Type} [Field K] {x y : (catA K).Obj} {t₁ t₂ : ℤ} (h : t₁ = t₂)
    (p : Path (catA K).Obj (catA K).Hom x y t₁) :
    aScale (p.cast h) = aScale p := by
  subst h; rfl

private lemma aScale_aPath {K : Type} [Field K] (n : ℕ) : aScale (aPath K n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [aPath]
    rw [aScale_cast]
    dsimp only [aScale]
    rw [dif_pos rfl, ih, mul_one]
    rfl

private lemma aPath_length {K : Type} [Field K] (n : ℕ) : (aPath K n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [aPath, Path.length_cast, Path.length, ih]

private lemma nonemptySplits_q_length_ge_one {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    {x y : Obj} {t : ℤ} (p : Path Obj Hom x y t)
    (s : (u : Obj) × (tq : ℤ) × (tr : ℤ) × (PLift (tq + tr = t)) ×
      Path Obj Hom x u tq × { r : Path Obj Hom u y tr // r.length < p.length })
    (hs : s ∈ nonemptySplits p) : 1 ≤ s.2.2.2.2.1.length := by
  induction p with
  | nil _ => cases hs
  | cons _ _ _ =>
    simp only [nonemptySplits, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨_, _, rfl⟩
    · simp [Path.length_cast, Path.length]
    · simp [Path.length]

/-- Evaluating any `PathLin (catB K)` summed over `barMap _ funFMap p` equals
`aScale p` times the sum over all weight-`p.length` words in `catB K`. -/
private lemma barMap_funF_eq {K : Type} [Field K]
    (n : ℕ) :
    ∀ (α : PathLin (catB K)) {x y : (catA K).Obj} {t : ℤ}
      (p : Path (catA K).Obj (catA K).Hom x y t),
      p.length = n →
      listSum ((barMap (fun _ => ()) funFMap p).map α.eval) =
        aScale p * listSum ((words n).map (fun w => α.eval (bWordPath K w))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro α x y t p hlen
    cases p with
    | nil _ =>
      simp only [Path.length] at hlen
      subst hlen
      simp only [barMap, List.map_cons, List.map_nil, listSum, add_zero, aScale, one_mul, words, bWordPath]
      rfl
    | @cons x1 y1 z1 d1 t1 f1 rest1 =>
      cases rest1 with
      | nil _ =>
        simp only [Path.length] at hlen
        subst hlen
        rw [barMap, listSum_flatMap]
        simp only [nonemptySplits, List.map_cons, List.map_nil, barMap, listSum, add_zero,
          α.eval_cast, aScale, mul_one, words, bWordPath]
        rw [funFMap_cast]
        dsimp only [funFMap]
        by_cases h1 : d1 = 0
        · rw [dif_pos h1, dif_pos h1]
          subst h1
          have hcons : ∀ {d' : ℤ} (hd : d' = 0) (u : (catB K).Hom () () d'),
              α.eval (Path.cons u (Path.nil ())) = α.eval (Path.cons (hd ▸ u) (Path.nil ())) := by
            intro d' hd u; subst hd; rfl
          rw [hcons (by omega : (0 - 1 : ℤ) + 1 = 0)]
          have hbf : ((by omega : (0 - 1 : ℤ) + 1 = 0) ▸ ((by omega : (0 : ℤ) = (0 - 1) + 1) ▸
              ofKB (Or.inl rfl) (asK0 rfl f1))) = ofKB (Or.inl rfl) (asK0 rfl f1) := rfl
          rw [hbf]
          have hsm : ofKB (Or.inl rfl) (asK0 rfl f1) = (asK0 rfl f1) • b1 K := by
            change ofKB (Or.inl rfl) (asK0 rfl f1) = (asK0 rfl f1) • ofKB (Or.inl rfl) 1
            rw [← ofKB_smul, mul_one]
          rw [hsm, α.eval_cons_smul]
          rfl
        · rw [dif_neg h1, dif_neg h1, hom_cast_zero (A := catB K), α.eval_cons_zero, zero_mul]
      | @cons _ y2 _ d2 t2 f2 rest2 =>
        have hn : n = rest2.length + 2 := by
          simp only [Path.length] at hlen; omega
        subst hn
        rw [barMap, listSum_flatMap]
        simp only [nonemptySplits, List.map_cons, listSum_cons, List.map_map]
        have hT1 :
            listSum ((barMap (fun _ => ()) funFMap (Path.cons f2 rest2)).map
              (α.eval ∘ fun r' =>
                (Path.cons (funFMap ((Path.cons f1 (Path.nil y1)).cast (by omega))) r').cast
                  (by omega : (d1 - 1 + 1 - 1) + (d2 - 1 + t2) = d1 - 1 + (d2 - 1 + t2)))) =
            (if h1 : d1 = 0 then asK0 h1 f1 else 0) *
              (aScale (Path.cons f2 rest2) *
                listSum (((words (rest2.length + 1)).map (false :: ·)).map (fun w => α.eval (bWordPath K w)))) := by
          by_cases h1 : d1 = 0
          · rw [dif_pos h1]
            have hq : ∀ (r' : Path (catB K).Obj (catB K).Hom () () (d2 - 1 + t2)),
                α.eval ((Path.cons (funFMap ((Path.cons f1 (Path.nil y1)).cast (by omega))) r').cast
                  (by omega : (d1 - 1 + 1 - 1) + (d2 - 1 + t2) = d1 - 1 + (d2 - 1 + t2))) =
                asK0 h1 f1 * (α.prepend (b1 K)).eval r' := by
              intro r'
              rw [α.eval_cast, funFMap_cast]
              dsimp only [funFMap]
              rw [dif_pos h1]
              subst h1
              have hcons : ∀ {d' : ℤ} (hd : d' = 0) (u : (catB K).Hom () () d'),
                  α.eval (Path.cons u r') = α.eval (Path.cons (hd ▸ u) r') := by
                intro d' hd u; subst hd; rfl
              rw [hcons (by omega : (0 - 1 : ℤ) + 1 = 0)]
              have hbf : ((by omega : (0 - 1 : ℤ) + 1 = 0) ▸ ((by omega : (0 : ℤ) = (0 - 1) + 1) ▸
                  ofKB (Or.inl rfl) (asK0 rfl f1))) = ofKB (Or.inl rfl) (asK0 rfl f1) := rfl
              rw [hbf]
              have hsm : ofKB (Or.inl rfl) (asK0 rfl f1) = (asK0 rfl f1) • b1 K := by
                change ofKB (Or.inl rfl) (asK0 rfl f1) = (asK0 rfl f1) • ofKB (Or.inl rfl) 1
                rw [← ofKB_smul, mul_one]
              rw [hsm, α.eval_cons_smul, α.prepend_eval]
            have hsum : listSum ((barMap (fun _ => ()) funFMap (Path.cons f2 rest2)).map
                (α.eval ∘ fun r' =>
                  (Path.cons (funFMap ((Path.cons f1 (Path.nil y1)).cast (by omega))) r').cast
                    (by omega : (d1 - 1 + 1 - 1) + (d2 - 1 + t2) = d1 - 1 + (d2 - 1 + t2)))) =
                asK0 h1 f1 * listSum ((barMap (fun _ => ()) funFMap (Path.cons f2 rest2)).map (α.prepend (b1 K)).eval) := by
              rw [← listSum_map_mul_left]
              exact listSum_map_congr (fun r' _ => hq r')
            rw [hsum, ih (rest2.length + 1) (by omega) (α.prepend (b1 K)) (Path.cons f2 rest2) (by simp [Path.length])]
            congr 1; congr 1
            rw [List.map_map]
            apply listSum_map_congr
            intro w _
            dsimp only [Function.comp_apply, bWordPath]
            rw [α.eval_cast, α.prepend_eval]
          · rw [dif_neg h1, zero_mul]
            apply listSum_eq_zero_of_forall
            intro r' _
            dsimp only [Function.comp_apply]
            rw [α.eval_cast, funFMap_cast]
            dsimp only [funFMap]
            rw [dif_neg h1, hom_cast_zero (A := catB K), α.eval_cons_zero]
        have hT2 :
            listSum ((barMap (fun _ => ()) funFMap rest2).map
              (α.eval ∘ fun r' =>
                (Path.cons (funFMap (Path.cons f1 ((Path.cons f2 (Path.nil y2)).cast (by omega)))) r').cast
                  (by omega : ((d1 - 1 + (d2 - 1)) + 1 - 1) + t2 = d1 - 1 + (d2 - 1 + t2)))) =
            (if h1 : d1 = 0 then asK0 h1 f1 else 0) *
              ((if h2 : d2 = 0 then asK0 h2 f2 else 0) *
                (aScale rest2 *
                  listSum (((words rest2.length).map (true :: ·)).map (fun w => α.eval (bWordPath K w))))) := by
          have hqcast : Path.cons f1 ((Path.cons f2 (Path.nil y2)).cast (by omega : (d2 - 1) + 0 = d2 - 1)) =
              (Path.cons f1 (Path.cons f2 (Path.nil y2))).cast (by omega) := by
            rw [Path.cast_cons]
          by_cases h12 : d1 = 0 ∧ d2 = 0
          · rcases h12 with ⟨h1, h2⟩
            rw [dif_pos h1, dif_pos h2]
            have hq : ∀ (r' : Path (catB K).Obj (catB K).Hom () () t2),
                α.eval ((Path.cons (funFMap (Path.cons f1 ((Path.cons f2 (Path.nil y2)).cast (by omega)))) r').cast
                  (by omega : ((d1 - 1 + (d2 - 1)) + 1 - 1) + t2 = d1 - 1 + (d2 - 1 + t2))) =
                (asK0 h1 f1 * asK0 h2 f2) * (α.prepend (b2 K)).eval r' := by
              intro r'
              rw [α.eval_cast, hqcast, funFMap_cast]
              dsimp only [funFMap]
              rw [dif_pos ⟨h1, h2⟩]
              subst h1; subst h2
              have hcons : ∀ {d' : ℤ} (hd : d' = -1) (u : (catB K).Hom () () d'),
                  α.eval (Path.cons u r') = α.eval (Path.cons (hd ▸ u) r') := by
                intro d' hd u; subst hd; rfl
              rw [hcons (by omega : (0 - 1 + (0 - 1) : ℤ) + 1 = -1)]
              have hbf : ((by omega : (0 - 1 + (0 - 1) : ℤ) + 1 = -1) ▸
                  ((by omega : (-1 : ℤ) = (0 - 1 + (0 - 1)) + 1) ▸
                  ofKB (Or.inr rfl) (asK0 rfl f1 * asK0 rfl f2))) =
                  ofKB (Or.inr rfl) (asK0 rfl f1 * asK0 rfl f2) := rfl
              rw [hbf]
              have hsm : ofKB (Or.inr rfl) (asK0 rfl f1 * asK0 rfl f2) =
                  (asK0 rfl f1 * asK0 rfl f2) • b2 K := by
                change ofKB (Or.inr rfl) (asK0 rfl f1 * asK0 rfl f2) =
                  (asK0 rfl f1 * asK0 rfl f2) • ofKB (Or.inr rfl) 1
                rw [← ofKB_smul, mul_one]
              rw [hsm, α.eval_cons_smul, α.prepend_eval]
            have hsum : listSum ((barMap (fun _ => ()) funFMap rest2).map
                (α.eval ∘ fun r' =>
                  (Path.cons (funFMap (Path.cons f1 ((Path.cons f2 (Path.nil y2)).cast (by omega)))) r').cast
                    (by omega : ((d1 - 1 + (d2 - 1)) + 1 - 1) + t2 = d1 - 1 + (d2 - 1 + t2)))) =
                (asK0 h1 f1 * asK0 h2 f2) * listSum ((barMap (fun _ => ()) funFMap rest2).map (α.prepend (b2 K)).eval) := by
              rw [← listSum_map_mul_left]
              exact listSum_map_congr (fun r' _ => hq r')
            rw [hsum, ih rest2.length (by omega) (α.prepend (b2 K)) rest2 rfl, mul_assoc]
            congr 1; congr 1; congr 1
            rw [List.map_map]
            apply listSum_map_congr
            intro w _
            dsimp only [Function.comp_apply, bWordPath]
            rw [α.eval_cast, α.prepend_eval]
          · have hzero : (if h1 : d1 = 0 then asK0 h1 f1 else 0) *
                (if h2 : d2 = 0 then asK0 h2 f2 else 0) = 0 := by
              by_cases h1 : d1 = 0
              · have h2 : d2 ≠ 0 := fun h2 => h12 ⟨h1, h2⟩
                simp [h1, h2]
              · simp [h1]
            rw [← mul_assoc, hzero, zero_mul]
            apply listSum_eq_zero_of_forall
            intro r' _
            dsimp only [Function.comp_apply]
            rw [α.eval_cast, hqcast, funFMap_cast]
            dsimp only [funFMap]
            rw [dif_neg h12, hom_cast_zero (A := catB K), α.eval_cons_zero]
        rw [hT1, hT2]
        have hzero3 : ∀ (a b c : K), c = 0 → a + (b + c) = a + b := fun _ _ _ hc => by rw [hc, add_zero]
        rw [hzero3 _ _ _ (by
          apply listSum_eq_zero_of_forall
          intro s hs
          dsimp only [Function.comp_apply]
          have hqne := nonemptySplits_q_length_ge_one rest2 s hs
          apply listSum_eq_zero_of_forall
          intro r' _
          dsimp only [Function.comp_apply]
          rw [α.eval_cast, funFMap_of_ge3 _ (by simp [Path.length]; omega), α.eval_cons_zero])]
        rw [words, List.map_append, listSum_append, mul_add]
        have hsc : aScale (Path.cons f1 (Path.cons f2 rest2)) =
            (if h1 : d1 = 0 then asK0 h1 f1 else 0) *
              ((if h2 : d2 = 0 then asK0 h2 f2 else 0) * aScale rest2) := by
          dsimp only [aScale]
          by_cases h1 : d1 = 0 <;> by_cases h2 : d2 = 0 <;> simp [h1, h2]
        have hsc2 : aScale (Path.cons f2 rest2) =
            (if h2 : d2 = 0 then asK0 h2 f2 else 0) * aScale rest2 := by
          dsimp only [aScale]
          by_cases h2 : d2 = 0 <;> simp [h2]
        rw [hsc, hsc2]; simp only [mul_assoc]

private lemma evalDiff_eq_zero_of_m_zero {K : Type} [Field K] {A : AInfCat K}
    (hm : ∀ {x y : A.Obj} {t : ℤ} (q : Path A.Obj A.Hom x y t), A.m q = 0)
    (α : PathLin A) {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t) :
    evalDiff α p = 0 := by
  apply listSum_eq_zero_of_forall
  intro ⟨ε, p'⟩ hp'
  dsimp only
  rcases barDiff_zero_mem hm p hp' with ⟨u, v, t₁, d, t₂, h, p₁, p₂, rfl⟩
  rw [α.eval_cast, α.eval_zero_slot, smul_zero]

private lemma compMap_funG_eq_zero {K : Type} [Field K] {C : AInfCat K}
    (H : AInfFunctor (catB K) C) {x y : (catA K).Obj} {t : ℤ}
    (p : Path (catA K).Obj (catA K).Hom x y t) :
    compMap H (funG K) p = 0 := by
  cases p with
  | nil _ =>
    simp only [compMap, barMap, List.map_cons, List.map_nil, listSum, add_zero]
    exact H.map_nil ()
  | cons f rest =>
    unfold compMap
    apply listSum_eq_zero_of_forall
    intro p' hp'
    rw [barMap] at hp'
    simp only [List.mem_flatMap, List.mem_map] at hp'
    rcases hp' with ⟨⟨u, tq, tr, ⟨h⟩, q, ⟨r, _⟩⟩, _, r', _, rfl⟩
    have hcast : ∀ {a b : ℤ} (hab : a = b) (q : Path (catB K).Obj (catB K).Hom () () a),
        H.map (q.cast hab) = (by omega : a + 1 = b + 1) ▸ H.map q := by
      intro a b hab q; subst hab; rfl
    have h0 : H.map (Path.cons (0 : (catB K).Hom () () (tq + 1)) r') = 0 := by
      have hm := H.map_smul (Path.nil ()) (0 : K) (0 : (catB K).Hom () () (tq + 1)) r'
      rw [Path.append_nil_left, hcast, zero_smul, zero_smul] at hm
      have hcz : ∀ {a b : ℤ} (hab : a = b) (v : C.Hom (H.obj ()) (H.obj ()) a),
          (hab ▸ v : C.Hom (H.obj ()) (H.obj ()) b) = 0 → v = 0 := by
        intro a b hab v hv; subst hab; exact hv
      exact hcz (by omega) _ hm
    dsimp only [funG]
    rw [hcast, h0, hom_cast_zero]

private lemma aScale_eq_zero_of_ne_neg_length {K : Type} [Field K]
    {x y : (catA K).Obj} {t : ℤ} (p : Path (catA K).Obj (catA K).Hom x y t)
    (hne : t ≠ -(p.length : ℤ)) : aScale p = 0 := by
  induction p with
  | nil _ => simp [Path.length] at hne
  | @cons _ _ _ d t' f rest ih =>
    dsimp only [aScale]
    by_cases hd : d = 0
    · rw [dif_pos hd, ih (by simp [Path.length] at hne; omega), mul_zero]
    · rw [dif_neg hd]

/-- For `β : PathLinAt (catB K) (-N)`, `mkFunD N hN β` equalizes `(funF K, funG K)` iff
the sum of `β.toPathLin` over all weight-`N` words in `catB K` is `0`. -/
private lemma compEqComp_mkFunD_iff {K : Type} [Field K] (N : ℕ) (hN : 1 ≤ N)
    (β : PathLinAt (catB K) (-(N : ℤ))) :
    CompEqComp (mkFunD N hN β) (funF K) (funG K) ↔
      listSum ((words N).map (fun w => β.toPathLin.eval (bWordPath K w))) = 0 := by
  constructor
  · intro ⟨_, hmap⟩
    have h := hmap (aPath K N) rfl rfl
    rw [compMap_funG_eq_zero] at h
    have hto := congrArg (toKD (by omega : (-(N : ℤ)) + 1 = 1 - (N : ℤ) ∨ (-(N : ℤ)) + 1 = -(N : ℤ))) h
    rw [toKD_zero] at hto
    unfold compMap at hto
    rw [toKD_listSum, List.map_map] at hto
    change listSum ((barMap (fun _ => ()) funFMap (aPath K N)).map
        (toKD (by omega : (-(N : ℤ)) + 1 = 1 - (N : ℤ) ∨ (-(N : ℤ)) + 1 = -(N : ℤ)) ∘ (mkFunD N hN β).map)) = 0 at hto
    have hcongr : listSum ((barMap (fun _ => ()) funFMap (aPath K N)).map
        (toKD (by omega : (-(N : ℤ)) + 1 = 1 - (N : ℤ) ∨ (-(N : ℤ)) + 1 = -(N : ℤ)) ∘ (mkFunD N hN β).map)) =
        listSum ((barMap (fun _ => ()) funFMap (aPath K N)).map β.toPathLin.eval) := by
      apply listSum_map_congr
      intro p' _
      dsimp only [Function.comp_apply, mkFunD, PathLinAt.toPathLin]
      rw [dif_pos rfl, dif_pos rfl, toKD_ofKD]
    rw [hcongr, barMap_funF_eq N β.toPathLin (aPath K N) (aPath_length N), aScale_aPath, one_mul] at hto
    exact hto
  · intro hsum
    refine ⟨fun _ => rfl, fun {x y t} p _ _ => ?_⟩
    rw [compMap_funG_eq_zero]
    by_cases h1 : t = -(N : ℤ)
    · subst h1
      apply Eq.trans (ofKD_toKD (by omega : (-(N : ℤ)) + 1 = 1 - (N : ℤ) ∨ (-(N : ℤ)) + 1 = -(N : ℤ)) _).symm
      apply Eq.trans _ (ofKD_zero (by omega : (-(N : ℤ)) + 1 = 1 - (N : ℤ) ∨ (-(N : ℤ)) + 1 = -(N : ℤ)))
      congr 1
      unfold compMap
      rw [toKD_listSum, List.map_map]
      change listSum ((barMap (fun _ => ()) funFMap p).map
          (toKD (by omega : (-(N : ℤ)) + 1 = 1 - (N : ℤ) ∨ (-(N : ℤ)) + 1 = -(N : ℤ)) ∘ (mkFunD N hN β).map)) = 0
      have hcongr : listSum ((barMap (fun _ => ()) funFMap p).map
          (toKD (by omega : (-(N : ℤ)) + 1 = 1 - (N : ℤ) ∨ (-(N : ℤ)) + 1 = -(N : ℤ)) ∘ (mkFunD N hN β).map)) =
          listSum ((barMap (fun _ => ()) funFMap p).map β.toPathLin.eval) := by
        apply listSum_map_congr
        intro p' _
        dsimp only [Function.comp_apply, mkFunD, PathLinAt.toPathLin]
        rw [dif_pos rfl, dif_pos rfl, toKD_ofKD]
      rw [hcongr, barMap_funF_eq p.length β.toPathLin p rfl]
      by_cases hlen : p.length = N
      · rw [hlen, hsum, mul_zero]
      · rw [aScale_eq_zero_of_ne_neg_length p (by omega), zero_mul]
    · by_cases h2 : t = -(N : ℤ) - 1
      · unfold compMap
        apply listSum_eq_zero_of_forall
        intro p' _
        dsimp only [mkFunD]
        rw [dif_neg h1, dif_pos h2, evalDiff_eq_zero_of_m_zero (fun _ => rfl), ofKD_zero]
      · exact homIf_eq_zero_of_false (by simp [dPred]; omega) _

-- ============================================================================
-- Section 4c: Bar-map composition/differential identities and coequalizer
-- isomorphism `PathLinAt R (-N) ≃ (Fin ((words N).length - 1) → K)`
-- ============================================================================

private lemma listSum_swap {α β M : Type} [AddCommGroup M]
    (la : List α) (lb : List β) (f : α → β → M) :
    listSum (la.map fun a => listSum (lb.map fun b => f a b)) =
    listSum (lb.map fun b => listSum (la.map fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [List.map_nil, listSum]
    symm
    exact listSum_eq_zero_of_forall (fun _ _ => rfl)
  | cons a la ih =>
    simp only [List.map_cons, listSum_cons, ih, ← listSum_map_add]

private def barMapSum {K : Type} [Field K] {A B : AInfCat K}
    (obj : A.Obj → B.Obj)
    (F : ∀ {x y : A.Obj} {t : ℤ}, Path A.Obj A.Hom x y t → B.Hom (obj x) (obj y) (t + 1))
    {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t)
    (g : Path B.Obj B.Hom (obj x) (obj y) t → K) : K :=
  listSum ((barMap obj F p).map g)

private lemma barMapSum_cast_eval {K : Type} [Field K] {A B : AInfCat K}
    (obj : A.Obj → B.Obj)
    (F : ∀ {x y : A.Obj} {t : ℤ}, Path A.Obj A.Hom x y t → B.Hom (obj x) (obj y) (t + 1))
    (α : PathLin B) {x y : A.Obj} {t₁ t₂ : ℤ} (h : t₁ = t₂)
    (p : Path A.Obj A.Hom x y t₁) :
    barMapSum obj F (p.cast h) α.eval = barMapSum obj F p α.eval := by
  subst h; rfl

private lemma barMapSum_congr {K : Type} [Field K] {A B : AInfCat K}
    (obj : A.Obj → B.Obj)
    (F : ∀ {x y : A.Obj} {t : ℤ}, Path A.Obj A.Hom x y t → B.Hom (obj x) (obj y) (t + 1))
    {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t)
    {g₁ g₂ : Path B.Obj B.Hom (obj x) (obj y) t → K}
    (h : ∀ p' ∈ barMap obj F p, g₁ p' = g₂ p') :
    barMapSum obj F p g₁ = barMapSum obj F p g₂ :=
  listSum_map_congr h

private lemma barMapSum_add {K : Type} [Field K] {A B : AInfCat K}
    (obj : A.Obj → B.Obj)
    (F : ∀ {x y : A.Obj} {t : ℤ}, Path A.Obj A.Hom x y t → B.Hom (obj x) (obj y) (t + 1))
    {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t)
    (g₁ g₂ : Path B.Obj B.Hom (obj x) (obj y) t → K) :
    barMapSum obj F p (fun p' => g₁ p' + g₂ p') =
      barMapSum obj F p g₁ + barMapSum obj F p g₂ :=
  listSum_map_add _ g₁ g₂

private lemma barMapSum_cons {K : Type} [Field K] {A B : AInfCat K}
    (obj : A.Obj → B.Obj)
    (F : ∀ {x y : A.Obj} {t : ℤ}, Path A.Obj A.Hom x y t → B.Hom (obj x) (obj y) (t + 1))
    {x y z : A.Obj} {d t : ℤ} (f : A.Hom x y d) (rest : Path A.Obj A.Hom y z t)
    (g : ∀ {t' : ℤ}, Path B.Obj B.Hom (obj x) (obj z) t' → K)
    (hg : ∀ {a b : ℤ} (hab : a = b) (q : Path B.Obj B.Hom (obj x) (obj z) a), g (q.cast hab) = g q) :
    barMapSum obj F (Path.cons f rest) g =
      splitSum (Path.cons f rest) (fun q r =>
        barMapSum obj F r (fun r' => g (Path.cons (F q) r'))) := by
  unfold barMapSum splitSum
  rw [barMap, listSum_flatMap]
  apply listSum_map_congr
  intro ⟨u, tq, tr, ⟨h⟩, q, ⟨r, _⟩⟩ _
  rw [List.map_map]
  apply listSum_map_congr
  intro r' _
  exact hg _ _

private lemma barMapSum_of_length_ge_one {K : Type} [Field K] {A B : AInfCat K}
    (obj : A.Obj → B.Obj)
    (F : ∀ {x y : A.Obj} {t : ℤ}, Path A.Obj A.Hom x y t → B.Hom (obj x) (obj y) (t + 1))
    {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t) (hp : 1 ≤ p.length)
    (g : ∀ {t' : ℤ}, Path B.Obj B.Hom (obj x) (obj y) t' → K)
    (hg : ∀ {a b : ℤ} (hab : a = b) (q : Path B.Obj B.Hom (obj x) (obj y) a), g (q.cast hab) = g q) :
    barMapSum obj F p g =
      splitSum p (fun q r => barMapSum obj F r (fun r' => g (Path.cons (F q) r'))) := by
  cases p with
  | nil _ => simp [Path.length] at hp
  | cons f rest => exact barMapSum_cons obj F f rest g hg

/-- Grouping a `splitSum` inside `barMapSum` corresponds to splitting the input path first. -/
private lemma barMapSum_splitSum {K : Type} [Field K] {A B : AInfCat K}
    (obj : A.Obj → B.Obj)
    (F : ∀ {x y : A.Obj} {t : ℤ}, Path A.Obj A.Hom x y t → B.Hom (obj x) (obj y) (t + 1)) :
    ∀ (n : ℕ) {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t), p.length = n →
      ∀ (β : ∀ {u : B.Obj} {tq tr : ℤ},
          Path B.Obj B.Hom (obj x) u tq → Path B.Obj B.Hom u (obj y) tr → K),
        (∀ {u : B.Obj} {tq₁ tq₂ tr : ℤ} (h : tq₁ = tq₂)
          (q' : Path B.Obj B.Hom (obj x) u tq₁) (r' : Path B.Obj B.Hom u (obj y) tr),
          β (q'.cast h) r' = β q' r') →
        barMapSum obj F p (fun p' => splitSum p' β) =
          splitSum p (fun q r => barMapSum obj F q (fun q' => barMapSum obj F r (fun r' => β q' r'))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y t p hlen β hβ
    cases p with
    | nil _ =>
      unfold barMapSum
      simp [barMap, listSum, splitSum, nonemptySplits]
    | @cons _ y1 _ d1 t1 f rest =>
      have hlen_eq : n = rest.length + 1 := by simp [Path.length] at hlen; omega
      rw [barMapSum_cons obj F f rest (fun p' => splitSum p' β)
        (fun h q => splitSum_cast h q β)]
      have hstep :
          splitSum (Path.cons f rest) (fun q₁ r₁ =>
            barMapSum obj F r₁ (fun r₁' => splitSum (Path.cons (F q₁) r₁') β)) =
          splitSum (Path.cons f rest) (fun {u _ _} q₁ r₁ =>
            barMapSum obj F (Path.nil u) (fun q₂' =>
              barMapSum obj F r₁ (fun r₁' => β (Path.cons (F q₁) q₂') r₁')) +
            splitSum r₁ (fun q₂ r₂ =>
              barMapSum obj F q₂ (fun q₂' =>
                barMapSum obj F r₂ (fun r₂' => β (Path.cons (F q₁) q₂') r₂')))) := by
        unfold splitSum
        apply listSum_map_congr
        intro ⟨u, tq, tr, ⟨h⟩, q₁, ⟨r₁, hr₁⟩⟩ _
        dsimp only
        have hcons_eq : barMapSum obj F r₁ (fun r₁' => splitSum (Path.cons (F q₁) r₁') β) =
            barMapSum obj F r₁ (fun r₁' => β (Path.cons (F q₁) (Path.nil (obj u))) r₁') +
            barMapSum obj F r₁ (fun r₁' => splitSum r₁' (fun q₂' r₂' => β (Path.cons (F q₁) q₂') r₂')) := by
          rw [← barMapSum_add]
          apply barMapSum_congr
          intro r₁' _
          exact splitSum_cons (F q₁) r₁' β hβ
        change barMapSum obj F r₁ (fun r₁' => splitSum (Path.cons (F q₁) r₁') β) =
          barMapSum obj F (Path.nil u) (fun q₂' =>
            barMapSum obj F r₁ (fun r₁' => β (Path.cons (F q₁) q₂') r₁')) +
          splitSum r₁ (fun q₂ r₂ =>
            barMapSum obj F q₂ (fun q₂' =>
              barMapSum obj F r₂ (fun r₂' => β (Path.cons (F q₁) q₂') r₂')))
        rw [hcons_eq]
        congr 1
        · unfold barMapSum
          simp [barMap, listSum]
        · exact ih r₁.length (by omega) r₁ rfl
            (fun q₂' r₂' => β (Path.cons (F q₁) q₂') r₂')
            (fun hq q₂' r₂' => by subst hq; rfl)
      rw [hstep]
      have hγ1 : ∀ {u₁ u₂ : A.Obj} {t₁ t₁' t₂ t₃ : ℤ} (h : t₁ = t₁')
          (a : Path A.Obj A.Hom x u₁ t₁) (b : Path A.Obj A.Hom u₁ u₂ t₂)
          (c : Path A.Obj A.Hom u₂ y t₃),
          barMapSum obj F b (fun q₂' => barMapSum obj F c (fun r₂' => β (Path.cons (F (a.cast h)) q₂') r₂')) =
          barMapSum obj F b (fun q₂' => barMapSum obj F c (fun r₂' => β (Path.cons (F a) q₂') r₂')) := by
        intro u₁ u₂ t₁ t₁' t₂ t₃ h a b c
        subst h; rfl
      rw [splitSum_reassoc (Path.cons f rest)
        (fun a b c => barMapSum obj F b (fun q₂' => barMapSum obj F c (fun r₂' => β (Path.cons (F a) q₂') r₂')))
        hγ1]
      unfold splitSum
      apply listSum_map_congr
      intro ⟨u, tq, tr, ⟨h⟩, Q, ⟨r₂, _⟩⟩ hmem
      dsimp only
      have hQne := nonemptySplits_q_length_ge_one (Path.cons f rest) _ hmem
      symm
      exact barMapSum_of_length_ge_one obj F Q hQne
        (fun q' => barMapSum obj F r₂ (fun r₂' => β q' r₂'))
        (fun hq q' => barMapSum_congr obj F r₂ (fun r₂' _ => hβ hq q' r₂'))

private lemma barMap_evalDiff_eq_zero {K : Type} [Field K] {A B : AInfCat K}
    (F : AInfFunctor A B)
    (hFm : ∀ {x y : A.Obj} {t : ℤ} (q : Path A.Obj A.Hom x y t),
      listSum ((barMap F.obj F.map q).map B.m) = 0) :
    ∀ (n : ℕ) (α : PathLin B) {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t),
      p.length = n → barMapSum F.obj F.map p (evalDiff α) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α x y t p hlen
    cases p with
    | nil _ =>
      unfold barMapSum
      simp [barMap, listSum, evalDiff, diffSum, barDiff]
    | @cons _ y1 _ d1 t1 f rest =>
      have hlen_eq : n = rest.length + 1 := by simp [Path.length] at hlen; omega
      rw [barMapSum_cons F.obj F.map f rest (evalDiff α) (fun h q => diffSum_cast h q _)]
      have hsplit :
          splitSum (Path.cons f rest) (fun q₁ r₁ =>
            barMapSum F.obj F.map r₁ (fun r₁' => evalDiff α (Path.cons (F.map q₁) r₁'))) =
          splitSum (Path.cons f rest) (fun q₁ r₁ =>
            barMapSum F.obj F.map r₁ (fun r₁' =>
              splitSum (Path.cons (F.map q₁) r₁') (fun q' r' => α.eval (Path.cons (B.m q') r')))) +
          splitSum (Path.cons f rest) (fun {u tq₁ _} q₁ r₁ =>
            sign (tq₁ + 1 - 1) •
              barMapSum F.obj F.map r₁ (fun r₁' => evalDiff (α.prepend (F.map q₁)) r₁')) := by
        rw [← splitSum_add]
        apply splitSum_congr
        intro u tq₁ tr₁ q₁ r₁
        have hterm : barMapSum F.obj F.map r₁ (fun r₁' => evalDiff α (Path.cons (F.map q₁) r₁')) =
            barMapSum F.obj F.map r₁ (fun r₁' =>
              splitSum (Path.cons (F.map q₁) r₁') (fun q' r' => α.eval (Path.cons (B.m q') r'))) +
            barMapSum F.obj F.map r₁ (fun r₁' =>
              sign (tq₁ + 1 - 1) • evalDiff (α.prepend (F.map q₁)) r₁') := by
          rw [← barMapSum_add]
          apply barMapSum_congr
          intro r₁' _
          unfold evalDiff
          rw [diffSum_cons (F.map q₁) r₁' _ (fun h q => α.eval_cast h q)]
          congr 1
          congr 1
          exact diffSum_congr r₁' (fun r'' => (α.prepend_eval (F.map q₁) r'').symm)
        rw [hterm]
        congr 1
        unfold barMapSum
        rw [listSum_map_zsmul]
      rw [hsplit]
      have hpart2 : splitSum (Path.cons f rest) (fun {u tq₁ _} q₁ r₁ =>
          sign (tq₁ + 1 - 1) •
            barMapSum F.obj F.map r₁ (fun r₁' => evalDiff (α.prepend (F.map q₁)) r₁')) = 0 := by
        unfold splitSum
        apply listSum_eq_zero_of_forall
        intro ⟨u, tq₁, tr₁, ⟨h⟩, q₁, ⟨r₁, hr₁⟩⟩ _
        dsimp only
        rw [ih r₁.length (by omega) (α.prepend (F.map q₁)) r₁ rfl, smul_zero]
      rw [hpart2, add_zero]
      rw [← barMapSum_cons F.obj F.map f rest
        (fun p' => splitSum p' (fun q' r' => α.eval (Path.cons (B.m q') r')))
        (fun h q => splitSum_cast h q _)]
      rw [barMapSum_splitSum F.obj F.map (rest.length + 1) (Path.cons f rest) (by simp [Path.length])
        (fun q' r' => α.eval (Path.cons (B.m q') r'))
        (fun h q' r' => by subst h; rfl)]
      unfold splitSum
      apply listSum_eq_zero_of_forall
      intro ⟨u, tq, tr, ⟨h⟩, Q, ⟨r₂, _⟩⟩ _
      dsimp only
      unfold barMapSum
      rw [listSum_swap]
      apply listSum_eq_zero_of_forall
      intro r₂' _
      have hm := α.eval_cons_listSum ((barMap F.obj F.map Q).map B.m) r₂'
      rw [List.map_map, hFm Q, α.eval_cons_zero] at hm
      exact hm.symm

private lemma barMap_comp_eval {K : Type} [Field K] {A B C : AInfCat K}
    (G : AInfFunctor B C) (F : AInfFunctor A B) :
    ∀ (n : ℕ) (α : PathLin C) {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t),
      p.length = n →
      barMapSum F.obj F.map p (fun p' => barMapSum G.obj G.map p' α.eval) =
        barMapSum (G.obj ∘ F.obj) (compMap G F) p α.eval := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α x y t p hlen
    cases p with
    | nil _ =>
      unfold barMapSum
      simp [barMap, listSum]
    | @cons _ y1 _ d1 t1 f rest =>
      have hlen_eq : n = rest.length + 1 := by simp [Path.length] at hlen; omega
      have h1 : barMapSum F.obj F.map (Path.cons f rest) (fun p' => barMapSum G.obj G.map p' α.eval) =
          barMapSum F.obj F.map (Path.cons f rest) (fun p' =>
            splitSum p' (fun q' r' => barMapSum G.obj G.map r' (fun r'' => α.eval (Path.cons (G.map q') r'')))) := by
        apply barMapSum_congr
        intro p' hp'
        have hp'ne := barMap_mem_length_ge_one F.obj F.map (Path.cons f rest) (by simp [Path.length]) hp'
        exact barMapSum_of_length_ge_one G.obj G.map p' hp'ne α.eval (fun h q => α.eval_cast h q)
      rw [h1]
      rw [barMapSum_splitSum F.obj F.map (rest.length + 1) (Path.cons f rest) (by simp [Path.length])
        (fun q' r' => barMapSum G.obj G.map r' (fun r'' => α.eval (Path.cons (G.map q') r'')))
        (fun h q' r' => by subst h; rfl)]
      rw [barMapSum_cons (G.obj ∘ F.obj) (compMap G F) f rest α.eval (fun h q => α.eval_cast h q)]
      unfold splitSum
      apply listSum_map_congr
      intro ⟨u, tq, tr, ⟨h⟩, Q, ⟨r₂, hr₂⟩⟩ _
      dsimp only
      have hih : ∀ q' ∈ barMap F.obj F.map Q,
          barMapSum F.obj F.map r₂ (fun r₂' =>
            barMapSum G.obj G.map r₂' (fun r'' => α.eval (Path.cons (G.map q') r''))) =
          barMapSum (G.obj ∘ F.obj) (compMap G F) r₂ (fun r'' => α.eval (Path.cons (G.map q') r'')) := by
        intro q' _
        have hstep := ih r₂.length (by omega) (α.prepend (G.map q')) r₂ rfl
        have hL : barMapSum F.obj F.map r₂ (fun r₂' =>
            barMapSum G.obj G.map r₂' (fun r'' => α.eval (Path.cons (G.map q') r''))) =
            barMapSum F.obj F.map r₂ (fun r₂' =>
              barMapSum G.obj G.map r₂' (α.prepend (G.map q')).eval) :=
          barMapSum_congr F.obj F.map r₂ (fun r₂' _ =>
            barMapSum_congr G.obj G.map r₂' (fun r'' _ => (α.prepend_eval (G.map q') r'').symm))
        have hR : barMapSum (G.obj ∘ F.obj) (compMap G F) r₂ (fun r'' => α.eval (Path.cons (G.map q') r'')) =
            barMapSum (G.obj ∘ F.obj) (compMap G F) r₂ (α.prepend (G.map q')).eval :=
          barMapSum_congr (G.obj ∘ F.obj) (compMap G F) r₂ (fun r'' _ => (α.prepend_eval (G.map q') r'').symm)
        rw [hL, hR]; exact hstep
      rw [barMapSum_congr F.obj F.map Q hih]
      unfold barMapSum
      rw [listSum_swap]
      apply listSum_map_congr
      intro r'' _
      have hm := α.eval_cons_listSum ((barMap F.obj F.map Q).map G.map) r''
      rw [List.map_map] at hm
      exact hm.symm

private lemma path_append_assoc {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    {x y z w : Obj} {t₁ t₂ t₃ : ℤ}
    (p₁ : Path Obj Hom x y t₁) (p₂ : Path Obj Hom y z t₂) (p₃ : Path Obj Hom z w t₃) :
    (p₁.append p₂).append p₃ = (p₁.append (p₂.append p₃)).cast (by omega) := by
  induction p₁ with
  | nil _ =>
    dsimp only [Path.append]
    rw [Path.cast_append_left, Path.cast_cast]
  | cons f rest ih =>
    dsimp only [Path.append]
    rw [Path.cast_append_left, Path.append, ih, Path.cast_cons, Path.cast_cast, Path.cast_cast, Path.cast_cast]

private lemma splitSum_barMapSum_append_add {K : Type} [Field K] {A B : AInfCat K}
    (F : AInfFunctor A B) {y z u : A.Obj} {d t₂ : ℤ}
    (f g : A.Hom y z d) (p₂ : Path A.Obj A.Hom z u t₂) :
    ∀ {a : A.Obj} {ta : ℤ} (p₁ : Path A.Obj A.Hom a y ta)
      {x0 : A.Obj} {t0 : ℤ} (p₀ : Path A.Obj A.Hom x0 a t0) (α : PathLin B),
      splitSum (p₁.append (Path.cons (f + g) p₂))
        (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀.append q)) r'))) =
      splitSum (p₁.append (Path.cons f p₂))
        (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀.append q)) r'))) +
      splitSum (p₁.append (Path.cons g p₂))
        (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀.append q)) r'))) := by
  intro a ta p₁
  induction p₁ with
  | nil _ =>
    intro x0 t0 p₀ α
    dsimp only [Path.append]
    rw [splitSum_cast, splitSum_cast, splitSum_cast]
    rw [splitSum_cons (f + g) p₂ _ (fun h a b => by subst h; rfl),
        splitSum_cons f p₂ _ (fun h a b => by subst h; rfl),
        splitSum_cons g p₂ _ (fun h a b => by subst h; rfl)]
    have h1 : barMapSum F.obj F.map p₂ (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons (f + g) (Path.nil z)))) r')) =
        barMapSum F.obj F.map p₂ (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons f (Path.nil z)))) r')) +
        barMapSum F.obj F.map p₂ (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons g (Path.nil z)))) r')) := by
      rw [← barMapSum_add]
      apply barMapSum_congr
      intro r' _
      rw [F.map_add p₀ f g (Path.nil z), α.eval_cons_add]
    have h2 : splitSum p₂ (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons (f + g) q))) r'))) =
        splitSum p₂ (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons f q))) r'))) +
        splitSum p₂ (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons g q))) r'))) := by
      rw [← splitSum_add]
      apply splitSum_congr
      intro _ _ _ q r
      rw [← barMapSum_add]
      apply barMapSum_congr
      intro r' _
      rw [F.map_add p₀ f g q, α.eval_cons_add]
    rw [h1, h2]
    rw [add_assoc, ← add_assoc (barMapSum F.obj F.map p₂ (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons g (Path.nil z)))) r'))),
      add_comm (barMapSum F.obj F.map p₂ (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons g (Path.nil z)))) r'))),
      add_assoc, ← add_assoc]
  | @cons a1 b1 _ d1 t1 h1 r1 ih =>
    intro x0 t0 p₀ α
    dsimp only [Path.append]
    rw [splitSum_cast, splitSum_cast, splitSum_cast]
    rw [splitSum_cons h1 (r1.append (Path.cons (f + g) p₂)) _ (fun h a b => by subst h; rfl),
        splitSum_cons h1 (r1.append (Path.cons f p₂)) _ (fun h a b => by subst h; rfl),
        splitSum_cons h1 (r1.append (Path.cons g p₂)) _ (fun h a b => by subst h; rfl)]
    have hA : barMapSum F.obj F.map (r1.append (Path.cons (f + g) p₂))
          (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons h1 (Path.nil b1)))) r')) =
        barMapSum F.obj F.map (r1.append (Path.cons f p₂))
          (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons h1 (Path.nil b1)))) r')) +
        barMapSum F.obj F.map (r1.append (Path.cons g p₂))
          (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons h1 (Path.nil b1)))) r')) := by
      let α' := α.prepend (F.map (p₀.append (Path.cons h1 (Path.nil b1))))
      have hne : ∀ (h' : A.Hom _ z d), 1 ≤ (r1.append (Path.cons h' p₂)).length := by
        intro h'; cases r1 <;> simp [Path.append, Path.length_cast, Path.length]
      have hconv : ∀ (h' : A.Hom _ z d),
          barMapSum F.obj F.map (r1.append (Path.cons h' p₂))
            (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons h1 (Path.nil b1)))) r')) =
          splitSum (r1.append (Path.cons h' p₂))
            (fun q r => barMapSum F.obj F.map r (fun r' => α'.eval (Path.cons (F.map ((Path.nil b1).append q)) r'))) := by
        intro h'
        have heq1 : barMapSum F.obj F.map (r1.append (Path.cons h' p₂))
              (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons h1 (Path.nil b1)))) r')) =
            barMapSum F.obj F.map (r1.append (Path.cons h' p₂)) α'.eval :=
          barMapSum_congr F.obj F.map _ (fun r' _ => (α.prepend_eval _ r').symm)
        rw [heq1, barMapSum_of_length_ge_one F.obj F.map _ (hne h') α'.eval (fun h q => α'.eval_cast h q)]
        apply splitSum_congr
        intro _ _ _ q r
        apply barMapSum_congr
        intro r' _
        have hq : (Path.nil b1).append q = q.cast (by omega) := Path.append_nil_left q
        rw [hq]
        have hce : ∀ {s₁ s₂ : ℤ} (hs : s₁ = s₂) (qq : Path A.Obj A.Hom b1 _ s₁),
            α'.eval (Path.cons (F.map (qq.cast hs)) r') = α'.eval (Path.cons (F.map qq) r') := by
          intro s₁ s₂ hs qq; subst hs; rfl
        rw [hce]
      rw [hconv (f + g), hconv f, hconv g]
      exact ih f g (Path.nil b1) α'
    have hB : splitSum (r1.append (Path.cons (f + g) p₂))
          (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons h1 q))) r'))) =
        splitSum (r1.append (Path.cons f p₂))
          (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons h1 q))) r'))) +
        splitSum (r1.append (Path.cons g p₂))
          (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons h1 q))) r'))) := by
      let p₀' := p₀.append (Path.cons h1 (Path.nil b1))
      have hconv : ∀ (h' : A.Hom _ z d),
          splitSum (r1.append (Path.cons h' p₂))
            (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons h1 q))) r'))) =
          splitSum (r1.append (Path.cons h' p₂))
            (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀'.append q)) r'))) := by
        intro h'
        apply splitSum_congr
        intro _ _ _ q r
        apply barMapSum_congr
        intro r' _
        have hassoc : p₀'.append q = (p₀.append (Path.cons h1 q)).cast (by omega) := by
          dsimp only [p₀']
          rw [path_append_assoc]
          have hnil : (Path.cons h1 (Path.nil b1)).append q = (Path.cons h1 q).cast (by omega) := by
            dsimp only [Path.append]
            rw [Path.cast_cons, Path.cast_cast]
          rw [hnil, Path.cast_append_right, Path.cast_cast]
        rw [hassoc]
        have hce : ∀ {s₁ s₂ : ℤ} (hs : s₁ = s₂) (qq : Path A.Obj A.Hom x0 _ s₁),
            α.eval (Path.cons (F.map (qq.cast hs)) r') = α.eval (Path.cons (F.map qq) r') := by
          intro s₁ s₂ hs qq; subst hs; rfl
        rw [hce]
      rw [hconv (f + g), hconv f, hconv g]
      exact ih f g p₀' α
    rw [hA, hB]
    rw [add_assoc, ← add_assoc (barMapSum F.obj F.map (r1.append (Path.cons g p₂)) _),
      add_comm (barMapSum F.obj F.map (r1.append (Path.cons g p₂)) _),
      add_assoc, ← add_assoc]

private lemma splitSum_barMapSum_append_smul {K : Type} [Field K] {A B : AInfCat K}
    (F : AInfFunctor A B) {y z u : A.Obj} {d t₂ : ℤ}
    (c : K) (f : A.Hom y z d) (p₂ : Path A.Obj A.Hom z u t₂) :
    ∀ {a : A.Obj} {ta : ℤ} (p₁ : Path A.Obj A.Hom a y ta)
      {x0 : A.Obj} {t0 : ℤ} (p₀ : Path A.Obj A.Hom x0 a t0) (α : PathLin B),
      splitSum (p₁.append (Path.cons (c • f) p₂))
        (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀.append q)) r'))) =
      c * splitSum (p₁.append (Path.cons f p₂))
        (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀.append q)) r'))) := by
  intro a ta p₁
  induction p₁ with
  | nil _ =>
    intro x0 t0 p₀ α
    dsimp only [Path.append]
    rw [splitSum_cast, splitSum_cast]
    rw [splitSum_cons (c • f) p₂ _ (fun h a b => by subst h; rfl),
        splitSum_cons f p₂ _ (fun h a b => by subst h; rfl), mul_add]
    congr 1
    · unfold barMapSum
      rw [← listSum_map_mul_left]
      apply listSum_map_congr
      intro r' _
      rw [F.map_smul p₀ c f (Path.nil z), α.eval_cons_smul]
    · unfold splitSum
      rw [← listSum_map_mul_left]
      apply listSum_map_congr
      intro ⟨_, _, _, _, q, ⟨r, _⟩⟩ _
      dsimp only
      unfold barMapSum
      rw [← listSum_map_mul_left]
      apply listSum_map_congr
      intro r' _
      rw [F.map_smul p₀ c f q, α.eval_cons_smul]
  | @cons a1 b1 _ d1 t1 h1 r1 ih =>
    intro x0 t0 p₀ α
    dsimp only [Path.append]
    rw [splitSum_cast, splitSum_cast]
    rw [splitSum_cons h1 (r1.append (Path.cons (c • f) p₂)) _ (fun h a b => by subst h; rfl),
        splitSum_cons h1 (r1.append (Path.cons f p₂)) _ (fun h a b => by subst h; rfl), mul_add]
    congr 1
    · let α' := α.prepend (F.map (p₀.append (Path.cons h1 (Path.nil b1))))
      have hne : ∀ (h' : A.Hom _ z d), 1 ≤ (r1.append (Path.cons h' p₂)).length := by
        intro h'; cases r1 <;> simp [Path.append, Path.length_cast, Path.length]
      have hconv : ∀ (h' : A.Hom _ z d),
          barMapSum F.obj F.map (r1.append (Path.cons h' p₂))
            (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons h1 (Path.nil b1)))) r')) =
          splitSum (r1.append (Path.cons h' p₂))
            (fun q r => barMapSum F.obj F.map r (fun r' => α'.eval (Path.cons (F.map ((Path.nil b1).append q)) r'))) := by
        intro h'
        have heq1 : barMapSum F.obj F.map (r1.append (Path.cons h' p₂))
              (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons h1 (Path.nil b1)))) r')) =
            barMapSum F.obj F.map (r1.append (Path.cons h' p₂)) α'.eval :=
          barMapSum_congr F.obj F.map _ (fun r' _ => (α.prepend_eval _ r').symm)
        rw [heq1, barMapSum_of_length_ge_one F.obj F.map _ (hne h') α'.eval (fun h q => α'.eval_cast h q)]
        apply splitSum_congr
        intro _ _ _ q r
        apply barMapSum_congr
        intro r' _
        have hq : (Path.nil b1).append q = q.cast (by omega) := Path.append_nil_left q
        rw [hq]
        have hce : ∀ {s₁ s₂ : ℤ} (hs : s₁ = s₂) (qq : Path A.Obj A.Hom b1 _ s₁),
            α'.eval (Path.cons (F.map (qq.cast hs)) r') = α'.eval (Path.cons (F.map qq) r') := by
          intro s₁ s₂ hs qq; subst hs; rfl
        rw [hce]
      rw [hconv (c • f), hconv f]
      exact ih f (Path.nil b1) α'
    · let p₀' := p₀.append (Path.cons h1 (Path.nil b1))
      have hconv : ∀ (h' : A.Hom _ z d),
          splitSum (r1.append (Path.cons h' p₂))
            (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀.append (Path.cons h1 q))) r'))) =
          splitSum (r1.append (Path.cons h' p₂))
            (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map (p₀'.append q)) r'))) := by
        intro h'
        apply splitSum_congr
        intro _ _ _ q r
        apply barMapSum_congr
        intro r' _
        have hassoc : p₀'.append q = (p₀.append (Path.cons h1 q)).cast (by omega) := by
          dsimp only [p₀']
          rw [path_append_assoc]
          have hnil : (Path.cons h1 (Path.nil b1)).append q = (Path.cons h1 q).cast (by omega) := by
            dsimp only [Path.append]
            rw [Path.cast_cons, Path.cast_cast]
          rw [hnil, Path.cast_append_right, Path.cast_cast]
        rw [hassoc]
        have hce : ∀ {s₁ s₂ : ℤ} (hs : s₁ = s₂) (qq : Path A.Obj A.Hom x0 _ s₁),
            α.eval (Path.cons (F.map (qq.cast hs)) r') = α.eval (Path.cons (F.map qq) r') := by
          intro s₁ s₂ hs qq; subst hs; rfl
        rw [hce]
      rw [hconv (c • f), hconv f]
      exact ih f p₀' α

private lemma barMapSum_append_add {K : Type} [Field K] {A B : AInfCat K}
    (F : AInfFunctor A B) {x y z u : A.Obj} {t₁ d t₂ : ℤ}
    (p₁ : Path A.Obj A.Hom x y t₁) (α : PathLin B)
    (f g : A.Hom y z d) (p₂ : Path A.Obj A.Hom z u t₂) :
    barMapSum F.obj F.map (p₁.append (Path.cons (f + g) p₂)) α.eval =
      barMapSum F.obj F.map (p₁.append (Path.cons f p₂)) α.eval +
      barMapSum F.obj F.map (p₁.append (Path.cons g p₂)) α.eval := by
  have hconv : ∀ (h' : A.Hom _ z d),
      barMapSum F.obj F.map (p₁.append (Path.cons h' p₂)) α.eval =
      splitSum (p₁.append (Path.cons h' p₂))
        (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map ((Path.nil x).append q)) r'))) := by
    intro h'
    have hne : 1 ≤ (p₁.append (Path.cons h' p₂)).length := by
      cases p₁ <;> simp [Path.append, Path.length_cast, Path.length]
    rw [barMapSum_of_length_ge_one F.obj F.map _ hne α.eval (fun h q => α.eval_cast h q)]
    apply splitSum_congr
    intro _ _ _ q r
    apply barMapSum_congr
    intro r' _
    rw [Path.append_nil_left]
    have hce : ∀ {s₁ s₂ : ℤ} (hs : s₁ = s₂) (qq : Path A.Obj A.Hom x _ s₁),
        α.eval (Path.cons (F.map (qq.cast hs)) r') = α.eval (Path.cons (F.map qq) r') := by
      intro s₁ s₂ hs qq; subst hs; rfl
    rw [hce]
  rw [hconv (f + g), hconv f, hconv g]
  exact splitSum_barMapSum_append_add F f g p₂ p₁ (Path.nil x) α

private lemma barMapSum_append_smul {K : Type} [Field K] {A B : AInfCat K}
    (F : AInfFunctor A B) {x y z u : A.Obj} {t₁ d t₂ : ℤ}
    (p₁ : Path A.Obj A.Hom x y t₁) (α : PathLin B)
    (c : K) (f : A.Hom y z d) (p₂ : Path A.Obj A.Hom z u t₂) :
    barMapSum F.obj F.map (p₁.append (Path.cons (c • f) p₂)) α.eval =
      c * barMapSum F.obj F.map (p₁.append (Path.cons f p₂)) α.eval := by
  have hconv : ∀ (h' : A.Hom _ z d),
      barMapSum F.obj F.map (p₁.append (Path.cons h' p₂)) α.eval =
      splitSum (p₁.append (Path.cons h' p₂))
        (fun q r => barMapSum F.obj F.map r (fun r' => α.eval (Path.cons (F.map ((Path.nil x).append q)) r'))) := by
    intro h'
    have hne : 1 ≤ (p₁.append (Path.cons h' p₂)).length := by
      cases p₁ <;> simp [Path.append, Path.length_cast, Path.length]
    rw [barMapSum_of_length_ge_one F.obj F.map _ hne α.eval (fun h q => α.eval_cast h q)]
    apply splitSum_congr
    intro _ _ _ q r
    apply barMapSum_congr
    intro r' _
    rw [Path.append_nil_left]
    have hce : ∀ {s₁ s₂ : ℤ} (hs : s₁ = s₂) (qq : Path A.Obj A.Hom x _ s₁),
        α.eval (Path.cons (F.map (qq.cast hs)) r') = α.eval (Path.cons (F.map qq) r') := by
      intro s₁ s₂ hs qq; subst hs; rfl
    rw [hce]
  rw [hconv (c • f), hconv f]
  exact splitSum_barMapSum_append_smul F c f p₂ p₁ (Path.nil x) α

-- Vector space operations on `PathLinAt`
private def PathLinAt.add {K : Type} [Field K] {A : AInfCat K} {target : ℤ}
    (α β : PathLinAt A target) : PathLinAt A target where
  eval := fun p => α.eval p + β.eval p
  eval_add := fun h p₁ f g p₂ => by
    rw [α.eval_add h, β.eval_add h]
    rw [add_assoc, ← add_assoc (α.eval (Path.cast h (p₁.append (Path.cons g p₂)))),
      add_comm (α.eval (Path.cast h (p₁.append (Path.cons g p₂)))) (β.eval (Path.cast h (p₁.append (Path.cons f p₂)))),
      add_assoc, ← add_assoc]
  eval_smul := fun h p₁ c f p₂ => by
    rw [α.eval_smul h, β.eval_smul h, mul_add]

private def PathLinAt.smul {K : Type} [Field K] {A : AInfCat K} {target : ℤ}
    (c : K) (α : PathLinAt A target) : PathLinAt A target where
  eval := fun p => c * α.eval p
  eval_add := fun h p₁ f g p₂ => by rw [α.eval_add h, mul_add]
  eval_smul := fun h p₁ c' f p₂ => by
    rw [α.eval_smul h, ← mul_assoc, mul_comm c c', mul_assoc]

private def PathLinAt.sub {K : Type} [Field K] {A : AInfCat K} {target : ℤ}
    (α β : PathLinAt A target) : PathLinAt A target :=
  α.add (PathLinAt.smul (-1) β)

private lemma PathLinAt.sub_eval {K : Type} [Field K] {A : AInfCat K} {target : ℤ}
    (α β : PathLinAt A target) {x y : A.Obj} (p : Path A.Obj A.Hom x y target) :
    (α.sub β).eval p = α.eval p - β.eval p := by
  change α.eval p + (-1 : K) * β.eval p = α.eval p - β.eval p
  rw [neg_one_mul, sub_eq_add_neg]

private lemma PathLinAt.toPathLin_eval_eq {K : Type} [Field K] {A : AInfCat K} {target : ℤ}
    (α : PathLinAt A target) {x y : A.Obj} (p : Path A.Obj A.Hom x y target) :
    α.toPathLin.eval p = α.eval p := by
  simp only [PathLinAt.toPathLin, dite_true, Path.cast]

-- Extraction of scalar coordinates on `catB K`
private def toKB {K : Type} [Field K] {d : ℤ} (h : d = 0 ∨ d = -1)
    (v : (catB K).Hom () () d) : K :=
  toHomIf (by simp [h]) v

private lemma toKB_ofKB {K : Type} [Field K] {d : ℤ} (h : d = 0 ∨ d = -1) (c : K) :
    toKB h (ofKB h c) = c := by
  rcases h with rfl | rfl <;> rfl

private lemma ofKB_toKB {K : Type} [Field K] {d : ℤ} (h : d = 0 ∨ d = -1)
    (v : (catB K).Hom () () d) :
    ofKB h (toKB h v) = v := by
  rcases h with rfl | rfl <;> rfl

private lemma toKB_add {K : Type} [Field K] {d : ℤ} (h : d = 0 ∨ d = -1)
    (u v : (catB K).Hom () () d) :
    toKB h (u + v) = toKB h u + toKB h v := by
  unfold toKB; exact toHomIf_add (by simp [h]) u v

private lemma toKB_smul {K : Type} [Field K] {d : ℤ} (h : d = 0 ∨ d = -1)
    (c : K) (u : (catB K).Hom () () d) :
    toKB h (c • u) = c * toKB h u := by
  unfold toKB; exact toHomIf_smul (by simp [h]) c u

/-- Coordinate functional on `catB K` picking out the basis word `w : List Bool`. -/
private def evalBWordAux {K : Type} [Field K] :
    (w : List Bool) → ∀ {x y : (catB K).Obj} {t : ℤ},
      Path (catB K).Obj (catB K).Hom x y t → K
  | [], _, _, _, Path.nil _ => 1
  | [], _, _, _, Path.cons _ _ => 0
  | _ :: _, _, _, _, Path.nil _ => 0
  | false :: w', _, _, _, Path.cons (d := d) f rest =>
    if hd : d = 0 then toKB (Or.inl hd) f * evalBWordAux w' rest else 0
  | true :: w', _, _, _, Path.cons (d := d) f rest =>
    if hd : d = -1 then toKB (Or.inr hd) f * evalBWordAux w' rest else 0

private lemma evalBWordAux_cast {K : Type} [Field K] (w : List Bool)
    {x y : (catB K).Obj} {t₁ t₂ : ℤ} (h : t₁ = t₂)
    (p : Path (catB K).Obj (catB K).Hom x y t₁) :
    evalBWordAux w (p.cast h) = evalBWordAux w p := by
  subst h; rfl

private lemma evalBWordAux_add {K : Type} [Field K] :
    ∀ (w : List Bool) {x y z u : (catB K).Obj} {t₁ d t₂ : ℤ}
      (p₁ : Path (catB K).Obj (catB K).Hom x y t₁)
      (f g : (catB K).Hom y z d) (p₂ : Path (catB K).Obj (catB K).Hom z u t₂),
      evalBWordAux w (p₁.append (Path.cons (f + g) p₂)) =
        evalBWordAux w (p₁.append (Path.cons f p₂)) +
        evalBWordAux w (p₁.append (Path.cons g p₂))
  | w, _, _, _, _, _, d, _, Path.nil _, f, g, p₂ => by
    dsimp only [Path.append]
    rw [evalBWordAux_cast, evalBWordAux_cast, evalBWordAux_cast]
    cases w with
    | nil => simp [evalBWordAux]
    | cons b w' =>
      cases b <;> dsimp only [evalBWordAux]
      · by_cases hd : d = 0
        · rw [dif_pos hd, dif_pos hd, dif_pos hd, toKB_add, add_mul]
        · rw [dif_neg hd, dif_neg hd, dif_neg hd, add_zero]
      · by_cases hd : d = -1
        · rw [dif_pos hd, dif_pos hd, dif_pos hd, toKB_add, add_mul]
        · rw [dif_neg hd, dif_neg hd, dif_neg hd, add_zero]
  | w, _, _, _, _, _, _, _, Path.cons (d := d0) f0 rest, f, g, p₂ => by
    dsimp only [Path.append]
    rw [evalBWordAux_cast, evalBWordAux_cast, evalBWordAux_cast]
    cases w with
    | nil => simp [evalBWordAux]
    | cons b w' =>
      cases b <;> dsimp only [evalBWordAux]
      · by_cases hd : d0 = 0
        · rw [dif_pos hd, dif_pos hd, dif_pos hd, evalBWordAux_add w' rest f g p₂, mul_add]
        · rw [dif_neg hd, dif_neg hd, dif_neg hd, add_zero]
      · by_cases hd : d0 = -1
        · rw [dif_pos hd, dif_pos hd, dif_pos hd, evalBWordAux_add w' rest f g p₂, mul_add]
        · rw [dif_neg hd, dif_neg hd, dif_neg hd, add_zero]

private lemma evalBWordAux_smul {K : Type} [Field K] :
    ∀ (w : List Bool) {x y z u : (catB K).Obj} {t₁ d t₂ : ℤ}
      (p₁ : Path (catB K).Obj (catB K).Hom x y t₁)
      (c : K) (f : (catB K).Hom y z d) (p₂ : Path (catB K).Obj (catB K).Hom z u t₂),
      evalBWordAux w (p₁.append (Path.cons (c • f) p₂)) =
        c * evalBWordAux w (p₁.append (Path.cons f p₂))
  | w, _, _, _, _, _, d, _, Path.nil _, c, f, p₂ => by
    dsimp only [Path.append]
    rw [evalBWordAux_cast, evalBWordAux_cast]
    cases w with
    | nil => simp [evalBWordAux]
    | cons b w' =>
      cases b <;> dsimp only [evalBWordAux]
      · by_cases hd : d = 0
        · rw [dif_pos hd, dif_pos hd, toKB_smul, mul_assoc]
        · rw [dif_neg hd, dif_neg hd, mul_zero]
      · by_cases hd : d = -1
        · rw [dif_pos hd, dif_pos hd, toKB_smul, mul_assoc]
        · rw [dif_neg hd, dif_neg hd, mul_zero]
  | w, _, _, _, _, _, _, _, Path.cons (d := d0) f0 rest, c, f, p₂ => by
    dsimp only [Path.append]
    rw [evalBWordAux_cast, evalBWordAux_cast]
    cases w with
    | nil => simp [evalBWordAux]
    | cons b w' =>
      cases b <;> dsimp only [evalBWordAux]
      · by_cases hd : d0 = 0
        · rw [dif_pos hd, dif_pos hd, evalBWordAux_smul w' rest c f p₂, ← mul_assoc, mul_comm _ c, mul_assoc]
        · rw [dif_neg hd, dif_neg hd, mul_zero]
      · by_cases hd : d0 = -1
        · rw [dif_pos hd, dif_pos hd, evalBWordAux_smul w' rest c f p₂, ← mul_assoc, mul_comm _ c, mul_assoc]
        · rw [dif_neg hd, dif_neg hd, mul_zero]

private lemma evalBWordAux_bWordPath {K : Type} [Field K] :
    ∀ (w w' : List Bool), evalBWordAux w (bWordPath K w') = if w = w' then 1 else 0
  | [], [] => by simp [bWordPath, evalBWordAux]
  | [], false :: w' => by dsimp only [bWordPath]; rw [evalBWordAux_cast]; rfl
  | [], true :: w' => by dsimp only [bWordPath]; rw [evalBWordAux_cast]; rfl
  | false :: _, [] => by simp [bWordPath, evalBWordAux]
  | true :: _, [] => by simp [bWordPath, evalBWordAux]
  | false :: w, false :: w' => by
    dsimp only [bWordPath]
    rw [evalBWordAux_cast]
    dsimp only [evalBWordAux, b1]
    rw [dif_pos rfl, toKB_ofKB, one_mul, evalBWordAux_bWordPath w w']
    by_cases h : w = w' <;> simp [h]
  | false :: _, true :: _ => by
    dsimp only [bWordPath]; rw [evalBWordAux_cast]; dsimp only [evalBWordAux]; simp
  | true :: _, false :: _ => by
    dsimp only [bWordPath]; rw [evalBWordAux_cast]; dsimp only [evalBWordAux]; simp
  | true :: w, true :: w' => by
    dsimp only [bWordPath]
    rw [evalBWordAux_cast]
    dsimp only [evalBWordAux, b2]
    rw [dif_pos rfl, toKB_ofKB, one_mul, evalBWordAux_bWordPath w w']
    by_cases h : w = w' <;> simp [h]

private lemma pathLinB_eq_zero_of_words {K : Type} [Field K] (α : PathLin (catB K))
    {x y : (catB K).Obj} {t : ℤ} (p : Path (catB K).Obj (catB K).Hom x y t)
    (hwords : ∀ w : List Bool, -(wordWeight w : ℤ) = t → α.eval (bWordPath K w) = 0) :
    α.eval p = 0 := by
  induction p generalizing α with
  | nil _ => exact hwords [] rfl
  | @cons x y z d t' f rest ih =>
    by_cases h0 : d = 0
    · subst h0
      have hf : f = toKB (Or.inl rfl) f • b1 K := by
        change f = toKB (Or.inl rfl) f • ofKB (Or.inl rfl) 1
        rw [← ofKB_smul, mul_one, ofKB_toKB]
      rw [hf, α.eval_cons_smul]
      have hrest : (α.prepend (b1 K)).eval rest = 0 := by
        apply ih (α.prepend (b1 K))
        intro w' hw'
        have hfw := hwords (false :: w') (by simp [wordWeight]; omega)
        dsimp only [bWordPath] at hfw
        rw [α.eval_cast] at hfw
        rw [α.prepend_eval]
        exact hfw
      rw [α.prepend_eval] at hrest
      rw [hrest, mul_zero]
    · by_cases h1 : d = -1
      · subst h1
        have hf : f = toKB (Or.inr rfl) f • b2 K := by
          change f = toKB (Or.inr rfl) f • ofKB (Or.inr rfl) 1
          rw [← ofKB_smul, mul_one, ofKB_toKB]
        rw [hf, α.eval_cons_smul]
        have hrest : (α.prepend (b2 K)).eval rest = 0 := by
          apply ih (α.prepend (b2 K))
          intro w' hw'
          have htw := hwords (true :: w') (by simp [wordWeight]; omega)
          dsimp only [bWordPath] at htw
          rw [α.eval_cast] at htw
          rw [α.prepend_eval]
          exact htw
        rw [α.prepend_eval] at hrest
        rw [hrest, mul_zero]
      · have hf0 : f = 0 := homIf_eq_zero_of_false (by simp [h0, h1]) f
        rw [hf0, α.eval_cons_zero]

private lemma listSum_finRange_single {K : Type} [Field K] {n : ℕ}
    (j : Fin n) (f : Fin n → K) (hzero : ∀ i : Fin n, i ≠ j → f i = 0) :
    listSum ((List.finRange n).map f) = f j := by
  have haux : ∀ (l : List (Fin n)), l.Nodup → j ∈ l →
      (∀ i ∈ l, i ≠ j → f i = 0) → listSum (l.map f) = f j := by
    intro l
    induction l with
    | nil => intro _ hj; cases hj
    | cons a l ih =>
      intro hnd hj h0
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, listSum_cons]
      by_cases haj : a = j
      · subst haj
        have hl0 : listSum (l.map f) = 0 := by
          apply listSum_eq_zero_of_forall
          intro i hi
          exact h0 i (List.mem_cons_of_mem a hi) (fun h => hnd.1 (h ▸ hi))
        rw [hl0, add_zero]
      · have hfa : f a = 0 := h0 a (List.mem_cons_self) haj
        rw [hfa, zero_add]
        have hjl : j ∈ l := by
          rcases List.mem_cons.mp hj with rfl | hmem
          · exact absurd rfl haj
          · exact hmem
        exact ih hnd.2 hjl (fun i hi => h0 i (List.mem_cons_of_mem a hi))
  exact haux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j) (fun i _ => hzero i)

private lemma nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simp at hj; omega)) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simp at hi; omega)) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

private def mkPathLinB {K : Type} [Field K] (N : ℕ)
    (c : Fin (words N).length → K) : PathLinAt (catB K) (-(N : ℤ)) where
  eval := fun p =>
    listSum ((List.finRange (words N).length).map fun i =>
      c i * evalBWordAux ((words N)[i]) p)
  eval_add := fun h p₁ f g p₂ => by
    rw [← listSum_map_add]
    apply listSum_map_congr
    intro i _
    rw [evalBWordAux_cast, evalBWordAux_cast, evalBWordAux_cast,
      evalBWordAux_add, mul_add]
  eval_smul := fun h p₁ s f p₂ => by
    rw [← listSum_map_mul_left]
    apply listSum_map_congr
    intro i _
    rw [evalBWordAux_cast, evalBWordAux_cast, evalBWordAux_smul,
      ← mul_assoc, mul_comm (c i) s, mul_assoc]

private lemma mkPathLinB_eval_word {K : Type} [Field K] (N : ℕ)
    (c : Fin (words N).length → K) (j : Fin (words N).length) :
    (mkPathLinB N c).toPathLin.eval (bWordPath K ((words N)[j])) = c j := by
  have hw : wordWeight ((words N)[j]) = N := wordWeight_mem_words (List.getElem_mem j.2)
  have ht : -(wordWeight ((words N)[j]) : ℤ) = -(N : ℤ) := by rw [hw]
  dsimp only [PathLinAt.toPathLin, mkPathLinB]
  rw [dif_pos ht]
  have hsingle := listSum_finRange_single j
    (fun i => c i * evalBWordAux ((words N)[i]) ((bWordPath K ((words N)[j])).cast ht))
    (fun i hij => by
      rw [evalBWordAux_cast, evalBWordAux_bWordPath]
      have hne : (words N)[i] ≠ (words N)[j] := fun heq =>
        hij (Fin.ext (nodup_getElem_inj (nodup_words N) i.2 j.2 heq))
      rw [if_neg hne, mul_zero])
  rw [hsingle, evalBWordAux_cast, evalBWordAux_bWordPath, if_pos rfl, mul_one]

/-- Pullback of `α : PathLinAt R target` along `q : AInfFunctor (catB K) R`. -/
private def pullbackAlpha {K : Type} [Field K] {R : AInfCat K}
    (q : AInfFunctor (catB K) R) {target : ℤ} (α : PathLinAt R target) :
    PathLinAt (catB K) target where
  eval := fun p => barMapSum q.obj q.map p α.eval
  eval_add := fun {x y z w t₁ d t₂} h p₁ f g p₂ => by
    have hq_eq : ∀ (r : Path (catB K).Obj (catB K).Hom x w (t₁ + (d - 1 + t₂))),
        barMapSum q.obj q.map (r.cast h) α.eval =
        barMapSum q.obj q.map r α.toPathLin.eval := by
      intro r
      rw [← barMapSum_cast_eval q.obj q.map α.toPathLin h r]
      exact barMapSum_congr q.obj q.map (r.cast h) (fun p' _ => (α.toPathLin_eval_eq p').symm)
    rw [hq_eq, hq_eq, hq_eq]
    exact barMapSum_append_add q p₁ α.toPathLin f g p₂
  eval_smul := fun {x y z w t₁ d t₂} h p₁ c f p₂ => by
    have hq_eq : ∀ (r : Path (catB K).Obj (catB K).Hom x w (t₁ + (d - 1 + t₂))),
        barMapSum q.obj q.map (r.cast h) α.eval =
        barMapSum q.obj q.map r α.toPathLin.eval := by
      intro r
      rw [← barMapSum_cast_eval q.obj q.map α.toPathLin h r]
      exact barMapSum_congr q.obj q.map (r.cast h) (fun p' _ => (α.toPathLin_eval_eq p').symm)
    rw [hq_eq, hq_eq]
    exact barMapSum_append_smul q p₁ α.toPathLin c f p₂

private lemma listSum_words_eq_finRange {K : Type} [Field K] (N : ℕ) (f : List Bool → K) :
    listSum ((words N).map f) =
      listSum ((List.finRange (words N).length).map fun i => f ((words N)[i])) := by
  have haux : ∀ (l : List (List Bool)),
      listSum (l.map f) = listSum ((List.finRange l.length).map fun i => f (l[i])) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.length_cons, List.finRange_succ, List.map_cons, listSum_cons, List.map_map]
      congr 1
  exact haux (words N)

private lemma listSum_finRange_succ_last {K : Type} [Field K] (m : ℕ) (f : Fin (m + 1) → K) :
    listSum ((List.finRange (m + 1)).map f) =
      listSum ((List.finRange m).map fun i => f ⟨i.1, by omega⟩) + f ⟨m, by omega⟩ := by
  induction m with
  | zero => simp [List.finRange, listSum]
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, listSum_cons, List.map_map]
    have hih := ih (fun i => f i.succ)
    change f 0 + listSum ((List.finRange (m + 1)).map fun i => f i.succ) = _
    rw [hih]
    rw [List.finRange_succ, List.map_cons, listSum_cons, List.map_map, add_assoc]; rfl

private def embedCoeff {K : Type} [Field K] (N : ℕ)
    (c : Fin ((words N).length - 1) → K) : Fin (words N).length → K :=
  fun j => if hj : j.1 < (words N).length - 1 then c ⟨j.1, hj⟩
           else -(listSum ((List.finRange ((words N).length - 1)).map c))

private lemma listSum_embedCoeff {K : Type} [Field K] (N : ℕ)
    (c : Fin ((words N).length - 1) → K) :
    listSum ((List.finRange (words N).length).map (embedCoeff N c)) = 0 := by
  have hne : 0 < (words N).length := by
    cases h : words N with
    | nil => exact absurd h (words_ne_nil N)
    | cons _ _ => simp
  have haux : ∀ (L m : ℕ) (hL : L = m + 1) (f : Fin L → K),
      listSum ((List.finRange L).map f) =
        listSum ((List.finRange m).map fun i => f ⟨i.1, by omega⟩) + f ⟨m, by omega⟩ := by
    intro L m hL f; subst hL; exact listSum_finRange_succ_last m f
  rw [haux (words N).length ((words N).length - 1) (by omega)]
  have h1 : listSum ((List.finRange ((words N).length - 1)).map fun i =>
        embedCoeff N c ⟨i.1, by omega⟩) =
      listSum ((List.finRange ((words N).length - 1)).map c) := by
    apply listSum_map_congr
    intro i _
    simp only [embedCoeff, dif_pos i.2]
  have h2 : embedCoeff N c ⟨(words N).length - 1, by omega⟩ =
      -(listSum ((List.finRange ((words N).length - 1)).map c)) := by
    simp only [embedCoeff, show ¬((words N).length - 1 < (words N).length - 1) by omega, dite_false]
  rw [h1, h2, add_neg_cancel]

private lemma listSum_words_pullback_eq_zero {K : Type} [Field K] {R : AInfCat K}
    {q : AInfFunctor (catB K) R} (heq : CompEqComp q (funF K) (funG K))
    (N : ℕ) (hN : 1 ≤ N) (α : PathLinAt R (-(N : ℤ))) :
    listSum ((words N).map fun w => (pullbackAlpha q α).toPathLin.eval (bWordPath K w)) = 0 := by
  have h1 := barMap_funF_eq N (pullbackAlpha q α).toPathLin (aPath K N) (aPath_length N)
  rw [aScale_aPath, one_mul] at h1
  rw [← h1]
  have h2 : listSum ((barMap (fun _ => ()) funFMap (aPath K N)).map (pullbackAlpha q α).toPathLin.eval) =
      barMapSum (funF K).obj (funF K).map (aPath K N) (fun p' => barMapSum q.obj q.map p' α.toPathLin.eval) := by
    unfold barMapSum
    apply listSum_map_congr
    intro p' _
    dsimp only [PathLinAt.toPathLin, pullbackAlpha]
    rw [dif_pos rfl]
    exact barMapSum_congr q.obj q.map p' (fun p'' _ => (α.toPathLin_eval_eq p'').symm)
  rw [h2, barMap_comp_eval q (funF K) N α.toPathLin (aPath K N) (aPath_length N)]
  unfold barMapSum
  cases N with
  | zero => omega
  | succ N' =>
    dsimp only [aPath]
    have hcast : ∀ {a b : ℤ} (hab : a = b) (p : Path (catA K).Obj (catA K).Hom () () a),
        listSum ((barMap (q.obj ∘ (funF K).obj) (compMap q (funF K)) (p.cast hab)).map α.toPathLin.eval) =
        listSum ((barMap (q.obj ∘ (funF K).obj) (compMap q (funF K)) p).map α.toPathLin.eval) := by
      intro a b hab p; subst hab; rfl
    rw [hcast, barMap, listSum_flatMap]
    apply listSum_eq_zero_of_forall
    intro ⟨u, tq, tr, ⟨h⟩, Q, ⟨r, _⟩⟩ _
    rw [List.map_map]
    apply listSum_eq_zero_of_forall
    intro r' _
    dsimp only [Function.comp_apply]
    have hcomp : compMap q (funF K) Q = 0 := by
      have hfg := heq.2 Q (heq.1 ()) (heq.1 ())
      rw [compMap_funG_eq_zero] at hfg
      exact hfg
    rw [α.toPathLin.eval_cast, hcomp, α.toPathLin.eval_cons_zero]

private lemma listSum_barMap_q_m_eq_zero {K : Type} [Field K] {R : AInfCat K}
    (q : AInfFunctor (catB K) R) {x y : (catB K).Obj} {t : ℤ}
    (p : Path (catB K).Obj (catB K).Hom x y t) :
    listSum ((barMap q.obj q.map p).map R.m) = 0 := by
  rw [q.functor_eq p]
  apply listSum_eq_zero_of_forall
  intro ⟨ε, p'⟩ hp'
  dsimp only
  rcases barDiff_zero_mem (fun _ => rfl) p hp' with ⟨u, v, t₁, d, t₂, h, p₁, p₂, rfl⟩
  have hm0 : q.map ((p₁.append (Path.cons (0 : (catB K).Hom u v d) p₂)).cast h) = 0 := by
    have hcast : ∀ {a b : ℤ} (hab : a = b) (r : Path (catB K).Obj (catB K).Hom x y a),
        q.map (r.cast hab) = (by omega : a + 1 = b + 1) ▸ q.map r := by
      intro a b hab r; subst hab; rfl
    rw [hcast]
    have hsm := q.map_smul p₁ (0 : K) (0 : (catB K).Hom u v d) p₂
    rw [zero_smul, zero_smul] at hsm
    rw [hsm, hom_cast_zero]
  rw [hm0, smul_zero, hom_cast_zero]

/-- For a coequalizer `(R, q)` of `(funF K, funG K)` and `N ≥ 1`, a $K$-linear bijection
`PathLinAt R (-N) ≃ (Fin ((words N).length - 1) → K)`. -/
private structure CoeqFinIso {K : Type} [Field K] (R : AInfCat K) (N : ℕ) where
  toFin : PathLinAt R (-(N : ℤ)) → (Fin ((words N).length - 1) → K)
  fromFin : (Fin ((words N).length - 1) → K) → PathLinAt R (-(N : ℤ))
  toFin_add : ∀ α β i, toFin (α.add β) i = toFin α i + toFin β i
  toFin_smul : ∀ c α i, toFin (PathLinAt.smul c α) i = c * toFin α i
  toFin_fromFin : ∀ c, toFin (fromFin c) = c
  fromFin_toFin : ∀ α, fromFin (toFin α) = α

private noncomputable def coeqFinIso {K : Type} [Field K] {R : AInfCat K}
    {q : AInfFunctor (catB K) R} (hcoeq : IsCoequalizer (funF K) (funG K) R q)
    (N : ℕ) (hN : 1 ≤ N) : CoeqFinIso R N := by
  have hne : 0 < (words N).length := by
    cases h : words N with
    | nil => exact absurd h (words_ne_nil N)
    | cons _ _ => simp
  let toFin : PathLinAt R (-(N : ℤ)) → (Fin ((words N).length - 1) → K) :=
    fun α i => (pullbackAlpha q α).toPathLin.eval (bWordPath K ((words N)[i.1]'(by omega)))
  have hcomp_emb : ∀ (c : Fin ((words N).length - 1) → K),
      CompEqComp (mkFunD N hN (mkPathLinB N (embedCoeff N c))) (funF K) (funG K) := by
    intro c
    rw [compEqComp_mkFunD_iff N hN]
    rw [listSum_words_eq_finRange]
    have hcongr : listSum ((List.finRange (words N).length).map fun i =>
        (mkPathLinB N (embedCoeff N c)).toPathLin.eval (bWordPath K ((words N)[i]))) =
        listSum ((List.finRange (words N).length).map (embedCoeff N c)) :=
      listSum_map_congr (fun i _ => mkPathLinB_eval_word N (embedCoeff N c) i)
    rw [hcongr, listSum_embedCoeff]
  let liftFun : (Fin ((words N).length - 1) → K) → AInfFunctor R (catD K N) :=
    fun c => Classical.choose (hcoeq.2 (catD K N) (mkFunD N hN (mkPathLinB N (embedCoeff N c))) (hcomp_emb c))
  have hlift_spec : ∀ c, CompEq (liftFun c) q (mkFunD N hN (mkPathLinB N (embedCoeff N c))) :=
    fun c => (Classical.choose_spec (hcoeq.2 (catD K N) (mkFunD N hN (mkPathLinB N (embedCoeff N c))) (hcomp_emb c))).1
  have hlift_uniq : ∀ c (u : AInfFunctor R (catD K N)),
      CompEq u q (mkFunD N hN (mkPathLinB N (embedCoeff N c))) → u = liftFun c :=
    fun c u hu => (Classical.choose_spec (hcoeq.2 (catD K N) (mkFunD N hN (mkPathLinB N (embedCoeff N c))) (hcomp_emb c))).2 u hu
  let fromFin : (Fin ((words N).length - 1) → K) → PathLinAt R (-(N : ℤ)) :=
    fun c => extractAlpha N (liftFun c)
  refine
    { toFin := toFin
      fromFin := fromFin
      toFin_add := fun α β i => by
        dsimp only [toFin, PathLinAt.toPathLin]
        have hw : -(wordWeight ((words N)[i.1]'(by omega)) : ℤ) = -(N : ℤ) := by
          rw [wordWeight_mem_words (List.getElem_mem _)]
        rw [dif_pos hw, dif_pos hw, dif_pos hw]
        exact barMapSum_add q.obj q.map _ α.eval β.eval
      toFin_smul := fun s α i => by
        dsimp only [toFin, PathLinAt.toPathLin]
        have hw : -(wordWeight ((words N)[i.1]'(by omega)) : ℤ) = -(N : ℤ) := by
          rw [wordWeight_mem_words (List.getElem_mem _)]
        rw [dif_pos hw, dif_pos hw]
        dsimp only [pullbackAlpha, PathLinAt.smul, barMapSum]
        rw [listSum_map_mul_left]
      toFin_fromFin := fun c => by
        funext i
        dsimp only [toFin, fromFin]
        have hw : -(wordWeight ((words N)[i.1]'(by omega)) : ℤ) = -(N : ℤ) := by
          rw [wordWeight_mem_words (List.getElem_mem _)]
        have hcomp := (hlift_spec c).2 ((bWordPath K ((words N)[i.1]'(by omega))).cast hw) rfl rfl
        have hto := congrArg (toKD (by omega : (-(N : ℤ)) + 1 = 1 - (N : ℤ) ∨ (-(N : ℤ)) + 1 = -(N : ℤ))) hcomp
        dsimp only [compMap, mkFunD] at hto
        rw [dif_pos rfl, toKD_ofKD, toKD_listSum, List.map_map] at hto
        have hL : (pullbackAlpha q (extractAlpha N (liftFun c))).toPathLin.eval
            (bWordPath K ((words N)[i.1]'(by omega))) =
            listSum ((barMap q.obj q.map ((bWordPath K ((words N)[i.1]'(by omega))).cast hw)).map
              (toKD (by omega : (-(N : ℤ)) + 1 = 1 - (N : ℤ) ∨ (-(N : ℤ)) + 1 = -(N : ℤ)) ∘ (liftFun c).map)) := by
          dsimp only [PathLinAt.toPathLin, pullbackAlpha, extractAlpha, barMapSum]
          rw [dif_pos hw]
          rfl
        rw [hL, hto, Path.cast_cast]
        have hR : (mkPathLinB N (embedCoeff N c)).eval ((bWordPath K ((words N)[i.1]'(by omega))).cast hw) =
            (mkPathLinB N (embedCoeff N c)).toPathLin.eval (bWordPath K ((words N)[i.1]'(by omega))) := by
          dsimp only [PathLinAt.toPathLin]; rw [dif_pos hw]
        rw [hR]
        have hword := mkPathLinB_eval_word N (embedCoeff N c) ⟨i.1, by omega⟩
        change (mkPathLinB N (embedCoeff N c)).toPathLin.eval (bWordPath K ((words N)[(⟨i.1, by omega⟩ : Fin (words N).length)])) = _
        rw [hword]
        simp only [embedCoeff, dif_pos i.2]
      fromFin_toFin := fun α => by
        dsimp only [fromFin]
        let β' := mkPathLinB N (embedCoeff N (toFin α))
        have hce : CompEq (mkFunD N hN α) q (mkFunD N hN β') := by
          refine ⟨fun _ => rfl, fun {x y t} p _ _ => ?_⟩
          by_cases h1 : t = -(N : ℤ)
          · subst h1
            apply Eq.trans (ofKD_toKD (by omega : (-(N : ℤ)) + 1 = 1 - (N : ℤ) ∨ (-(N : ℤ)) + 1 = -(N : ℤ)) _).symm
            apply Eq.trans _ (ofKD_toKD (by omega : (-(N : ℤ)) + 1 = 1 - (N : ℤ) ∨ (-(N : ℤ)) + 1 = -(N : ℤ)) _)
            congr 1
            dsimp only [compMap, mkFunD]
            rw [dif_pos rfl, toKD_ofKD, toKD_listSum, List.map_map]
            have hL : listSum ((barMap q.obj q.map p).map
                (toKD (by omega : (-(N : ℤ)) + 1 = 1 - (N : ℤ) ∨ (-(N : ℤ)) + 1 = -(N : ℤ)) ∘
                  fun p' => if h1 : -(N : ℤ) = -(N : ℤ) then
                    ofKD (by omega : (-(N : ℤ)) + 1 = 1 - (N : ℤ) ∨ (-(N : ℤ)) + 1 = -(N : ℤ)) (α.eval (p'.cast h1))
                    else if h2 : -(N : ℤ) = -(N : ℤ) - 1 then
                    ofKD (by omega : (-(N : ℤ)) + 1 = 1 - (N : ℤ) ∨ (-(N : ℤ)) + 1 = -(N : ℤ)) (evalDiff α.toPathLin p')
                    else 0)) =
                (pullbackAlpha q α).eval p := by
              unfold pullbackAlpha barMapSum
              apply listSum_map_congr
              intro p' _
              dsimp only [Function.comp_apply]
              rw [dif_pos rfl, toKD_ofKD]
              rfl
            rw [hL]
            dsimp only [Path.cast]
            have hsub0 : ((pullbackAlpha q α).sub β').eval p = 0 := by
              rw [← PathLinAt.toPathLin_eval_eq]
              apply pathLinB_eq_zero_of_words
              intro w hw
              have hwN : wordWeight w = N := by omega
              have hmem : w ∈ words N := hwN ▸ mem_words_of_wordWeight
              rcases List.getElem_of_mem hmem with ⟨k, hk, rfl⟩
              dsimp only [PathLinAt.toPathLin]
              rw [dif_pos hw, PathLinAt.sub_eval]
              have hP : (pullbackAlpha q α).eval ((bWordPath K ((words N)[k])).cast hw) =
                  (pullbackAlpha q α).toPathLin.eval (bWordPath K ((words N)[k])) := by
                dsimp only [PathLinAt.toPathLin]; rw [dif_pos hw]
              have hB : β'.eval ((bWordPath K ((words N)[k])).cast hw) =
                  β'.toPathLin.eval (bWordPath K ((words N)[k])) := by
                dsimp only [PathLinAt.toPathLin]; rw [dif_pos hw]
              rw [hP, hB]
              have hBk : β'.toPathLin.eval (bWordPath K ((words N)[k])) = embedCoeff N (toFin α) ⟨k, hk⟩ :=
                mkPathLinB_eval_word N (embedCoeff N (toFin α)) ⟨k, hk⟩
              rw [hBk]
              by_cases hkm : k < (words N).length - 1
              · simp only [embedCoeff, dif_pos hkm, toFin, sub_self]
              · have hkeq : k = (words N).length - 1 := by omega
                simp only [embedCoeff, dif_neg hkm]
                have hsum0 := listSum_words_pullback_eq_zero hcoeq.1 N hN α
                rw [listSum_words_eq_finRange] at hsum0
                have hsplit : ∀ (L m : ℕ) (hL : L = m + 1) (f : Fin L → K),
                    listSum ((List.finRange L).map f) =
                      listSum ((List.finRange m).map fun i => f ⟨i.1, by omega⟩) + f ⟨m, by omega⟩ := by
                  intro L m hL f; subst hL; exact listSum_finRange_succ_last m f
                rw [hsplit (words N).length ((words N).length - 1) (by omega)] at hsum0
                have hlast : (pullbackAlpha q α).toPathLin.eval (bWordPath K ((words N)[k])) =
                    -(listSum ((List.finRange ((words N).length - 1)).map (toFin α))) := by
                  have hlast' : (pullbackAlpha q α).toPathLin.eval (bWordPath K ((words N)[(words N).length - 1])) =
                      -(listSum ((List.finRange ((words N).length - 1)).map (toFin α))) := by
                    exact eq_neg_of_add_eq_zero_right hsum0
                  subst hkeq; exact hlast'
                rw [hlast, sub_self]
            rw [PathLinAt.sub_eval] at hsub0
            exact sub_eq_zero.mp hsub0
          · by_cases h2 : t = -(N : ℤ) - 1
            · apply Eq.trans (ofKD_toKD (by omega : t + 1 = 1 - (N : ℤ) ∨ t + 1 = -(N : ℤ)) _).symm
              apply Eq.trans _ (ofKD_toKD (by omega : t + 1 = 1 - (N : ℤ) ∨ t + 1 = -(N : ℤ)) _)
              congr 1
              dsimp only [compMap, mkFunD]
              rw [dif_neg h1, dif_pos h2, toKD_ofKD, toKD_listSum, List.map_map]
              have hL : listSum ((barMap q.obj q.map p).map
                  (toKD (by omega : t + 1 = 1 - (N : ℤ) ∨ t + 1 = -(N : ℤ)) ∘
                    fun p' => if h1' : t = -(N : ℤ) then
                      ofKD (by omega : t + 1 = 1 - (N : ℤ) ∨ t + 1 = -(N : ℤ)) (α.eval (p'.cast h1'))
                      else if h2' : t = -(N : ℤ) - 1 then
                      ofKD (by omega : t + 1 = 1 - (N : ℤ) ∨ t + 1 = -(N : ℤ)) (evalDiff α.toPathLin p')
                      else 0)) =
                  barMapSum q.obj q.map p (evalDiff α.toPathLin) := by
                unfold barMapSum
                apply listSum_map_congr
                intro p' _
                dsimp only [Function.comp_apply]
                rw [dif_neg h1, dif_pos h2, toKD_ofKD]
              rw [hL, barMap_evalDiff_eq_zero q (fun q' => listSum_barMap_q_m_eq_zero q q') p.length α.toPathLin p rfl,
                evalDiff_eq_zero_of_m_zero (fun _ => rfl)]
            · exact (homIf_eq_zero_of_false (by simp [dPred]; omega) _).trans
                (homIf_eq_zero_of_false (by simp [dPred]; omega) _).symm
        have hu := hlift_uniq (toFin α) (mkFunD N hN α) hce
        rw [← hu]
        exact extractAlpha_mkFunD N hN α }

-- ============================================================================
-- Section 5: Elementary finite-dimensional linear algebra over `Field K`
-- ============================================================================

private lemma finRange_sum_add {K : Type} [Field K] {n : ℕ} (f g : Fin n → K) :
    listSum ((List.finRange n).map fun i => f i + g i) =
      listSum ((List.finRange n).map f) + listSum ((List.finRange n).map g) :=
  listSum_map_add _ f g

private lemma finRange_sum_mul_left {K : Type} [Field K] {n : ℕ} (c : K) (f : Fin n → K) :
    listSum ((List.finRange n).map fun i => c * f i) =
      c * listSum ((List.finRange n).map f) :=
  listSum_map_mul_left c _ f

private lemma finRange_sum_sub {K : Type} [Field K] {n : ℕ} (f g : Fin n → K) :
    listSum ((List.finRange n).map fun i => f i - g i) =
      listSum ((List.finRange n).map f) - listSum ((List.finRange n).map g) := by
  have h : (fun i => f i - g i) = (fun i => f i + (-1 : K) * g i) := by
    funext i; rw [neg_one_mul, sub_eq_add_neg]
  rw [h, finRange_sum_add, finRange_sum_mul_left, neg_one_mul, sub_eq_add_neg]

private def skipFin {m : ℕ} (j₀ : Fin (m + 1)) (j : Fin m) : Fin (m + 1) :=
  if h : j.1 < j₀.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩

private lemma skipFin_ne {m : ℕ} (j₀ : Fin (m + 1)) (j : Fin m) :
    skipFin j₀ j ≠ j₀ := by
  intro heq
  have hval := congrArg Fin.val heq
  by_cases h : j.1 < j₀.1
  · simp [skipFin, h] at hval; omega
  · simp [skipFin, h] at hval; omega

private lemma listSum_finRange_split {K : Type} [Field K] {m : ℕ}
    (j₀ : Fin (m + 1)) (f : Fin (m + 1) → K) :
    listSum ((List.finRange (m + 1)).map f) =
      f j₀ + listSum ((List.finRange m).map fun j => f (skipFin j₀ j)) := by
  induction m with
  | zero =>
    have hj : j₀ = 0 := Fin.ext (by omega)
    subst hj
    simp [List.finRange, listSum]
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, listSum_cons, List.map_map]
    by_cases h0 : j₀.1 = 0
    · have hj : j₀ = 0 := Fin.ext h0
      subst hj
      congr 1
    · let j₀' : Fin (m + 1) := ⟨j₀.1 - 1, by omega⟩
      have hj_eq : j₀ = j₀'.succ := Fin.ext (by dsimp [j₀']; omega)
      have hih := ih j₀' (fun i => f i.succ)
      change f 0 + listSum ((List.finRange (m + 1)).map fun i => f i.succ) = _
      rw [hih, ← hj_eq]
      rw [List.finRange_succ, List.map_cons, listSum_cons, List.map_map]
      have hskip0 : skipFin j₀ 0 = 0 := by
        dsimp only [skipFin]
        have hlt : (0 : Fin (m + 1)).1 < j₀.1 := by simp; omega
        rw [dif_pos hlt]; rfl
      have hskip_succ : ∀ j : Fin m, skipFin j₀ j.succ = (skipFin j₀' j).succ := by
        intro j
        apply Fin.ext
        by_cases hlt : j.1 + 1 < j₀.1
        · have h2 : j.1 < j₀'.1 := by dsimp [j₀']; omega
          simp [skipFin, hlt, h2]
        · have h2 : ¬(j.1 < j₀'.1) := by dsimp [j₀']; omega
          simp [skipFin, hlt, h2]
      have htail : listSum ((List.finRange m).map fun j => f (skipFin j₀' j).succ) =
          listSum ((List.finRange m).map ((fun j => f (skipFin j₀ j)) ∘ Fin.succ)) := by
        apply listSum_map_congr
        intro j _
        dsimp only [Function.comp_apply]
        rw [hskip_succ]
      rw [hskip0, ← htail, ← add_assoc, add_comm (f 0) (f j₀), add_assoc]

/-- Any homogeneous linear system with strictly fewer equations than unknowns has a nonzero
solution over any field `K`. -/
private lemma exists_nonzero_kernel_of_lt {K : Type} [Field K] :
    ∀ (n m : ℕ), n < m → ∀ (A : Fin n → Fin m → K),
      ∃ v : Fin m → K, (∃ j : Fin m, v j ≠ 0) ∧
        ∀ i : Fin n, listSum ((List.finRange m).map fun j => A i j * v j) = 0 := by
  intro n
  induction n with
  | zero =>
    intro m hm A
    refine ⟨fun _ => 1, ⟨⟨0, hm⟩, one_ne_zero⟩, fun i => Fin.elim0 i⟩
  | succ n' ih =>
    intro m hm A
    by_cases hall : ∀ j : Fin m, A 0 j = 0
    · rcases ih m (by omega) (fun i j => A i.succ j) with ⟨v, hv, hsol⟩
      refine ⟨v, hv, fun i => ?_⟩
      cases i using Fin.cases with
      | zero =>
        apply listSum_eq_zero_of_forall
        intro j _
        rw [hall j, zero_mul]
      | succ i' => exact hsol i'
    · have hex : ∃ j₀ : Fin m, A 0 j₀ ≠ 0 := by
        by_contra h
        exact hall (fun j => by by_contra hne; exact h ⟨j, hne⟩)
      rcases hex with ⟨j₀, hj₀⟩
      cases m with
      | zero => omega
      | succ m' =>
        let a := A 0 j₀
        let A' : Fin n' → Fin m' → K := fun i j =>
          A i.succ (skipFin j₀ j) - (A i.succ j₀ * a⁻¹) * A 0 (skipFin j₀ j)
        rcases ih m' (by omega) A' with ⟨w, ⟨k₀, hk₀⟩, hw⟩
        let S : K := listSum ((List.finRange m').map fun j => A 0 (skipFin j₀ j) * w j)
        let v : Fin (m' + 1) → K := fun k =>
          if h : k = j₀ then -(a⁻¹ * S)
          else if hlt : k.1 < j₀.1 then w ⟨k.1, by omega⟩
          else w ⟨k.1 - 1, by omega⟩
        have hv_j0 : v j₀ = -(a⁻¹ * S) := by simp [v]
        have hv_skip : ∀ j : Fin m', v (skipFin j₀ j) = w j := by
          intro j
          have hne := skipFin_ne j₀ j
          by_cases hlt : j.1 < j₀.1
          · have hval : (skipFin j₀ j).1 = j.1 := by simp [skipFin, hlt]
            have hlt' : (skipFin j₀ j).1 < j₀.1 := by omega
            simp only [v, dif_neg hne, dif_pos hlt']
            congr 1; exact Fin.ext hval
          · have hval : (skipFin j₀ j).1 = j.1 + 1 := by simp [skipFin, hlt]
            have hlt' : ¬((skipFin j₀ j).1 < j₀.1) := by omega
            simp only [v, dif_neg hne, dif_neg hlt']
            congr 1; exact Fin.ext (by dsimp; omega)
        refine ⟨v, ⟨skipFin j₀ k₀, by rw [hv_skip]; exact hk₀⟩, fun i => ?_⟩
        rw [listSum_finRange_split j₀]
        have hrest : listSum ((List.finRange m').map fun j => A i (skipFin j₀ j) * v (skipFin j₀ j)) =
            listSum ((List.finRange m').map fun j => A i (skipFin j₀ j) * w j) :=
          listSum_map_congr (fun j _ => by rw [hv_skip])
        rw [hv_j0, hrest]
        cases i using Fin.cases with
        | zero =>
          change a * -(a⁻¹ * S) + S = 0
          rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hj₀, one_mul, neg_add_cancel]
        | succ i' =>
          have hrow := hw i'
          dsimp only [A'] at hrow
          have hexp : listSum ((List.finRange m').map fun j =>
              (A i'.succ (skipFin j₀ j) - A i'.succ j₀ * a⁻¹ * A 0 (skipFin j₀ j)) * w j) =
              listSum ((List.finRange m').map fun j => A i'.succ (skipFin j₀ j) * w j) -
              (A i'.succ j₀ * a⁻¹) * S := by
            have hcongr : listSum ((List.finRange m').map fun j =>
                (A i'.succ (skipFin j₀ j) - A i'.succ j₀ * a⁻¹ * A 0 (skipFin j₀ j)) * w j) =
                listSum ((List.finRange m').map fun j =>
                  A i'.succ (skipFin j₀ j) * w j - (A i'.succ j₀ * a⁻¹) * (A 0 (skipFin j₀ j) * w j)) := by
              apply listSum_map_congr
              intro j _
              rw [sub_mul, mul_assoc]
            rw [hcongr, finRange_sum_sub, finRange_sum_mul_left]
          rw [hexp] at hrow
          rw [mul_neg, ← mul_assoc, neg_add_eq_sub, hrow]

/-- Any $K$-linear map `(Fin m → K) → (Fin n → K)` with `n < m` has a nonzero kernel. -/
private lemma no_inj_larger_fin {K : Type} [Field K] {m n : ℕ} (hnm : n < m)
    (T : (Fin m → K) → (Fin n → K))
    (hadd : ∀ v w i, T (fun j => v j + w j) i = T v i + T w i)
    (hsmul : ∀ c v i, T (fun j => c * v j) i = c * T v i) :
    ∃ v : Fin m → K, (∃ j : Fin m, v j ≠ 0) ∧ ∀ i : Fin n, T v i = 0 := by
  let e : Fin m → (Fin m → K) := fun j k => if k = j then 1 else 0
  let A : Fin n → Fin m → K := fun i j => T (e j) i
  have hT_eq : ∀ (v : Fin m → K) (i : Fin n),
      T v i = listSum ((List.finRange m).map fun j => A i j * v j) := by
    intro v i
    have hsum_v : ∀ (l : List (Fin m)),
        T (fun k => listSum (l.map fun j => v j * e j k)) i =
        listSum (l.map fun j => A i j * v j) := by
      intro l
      induction l with
      | nil =>
        simp only [List.map_nil, listSum]
        have h0 := hsmul 0 (fun _ => 0) i
        simp only [zero_mul] at h0
        exact h0
      | cons a l ih =>
        simp only [List.map_cons, listSum_cons]
        rw [hadd (fun k => v a * e a k) (fun k => listSum (l.map fun j => v j * e j k)) i,
          hsmul (v a) (e a) i, ih, mul_comm (v a) (T (e a) i)]
    have hv_eq : v = (fun k => listSum ((List.finRange m).map fun j => v j * e j k)) := by
      funext k
      rw [listSum_finRange_single k (fun j => v j * e j k) (fun j hjk => by simp [e, Ne.symm hjk])]
      simp [e]
    conv_lhs => rw [hv_eq]
    exact hsum_v (List.finRange m)
  rcases exists_nonzero_kernel_of_lt n m hnm A with ⟨v, hv, hsol⟩
  exact ⟨v, hv, fun i => by rw [hT_eq v i]; exact hsol i⟩

/-- A $K$-linear functional on a $K$-vector space `V`. -/
private structure KLin (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  fn : V → K
  map_add : ∀ u v : V, fn (u + v) = fn u + fn v
  map_smul : ∀ (c : K) (u : V), fn (c • u) = c * fn u

private lemma KLin.map_zero {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (φ : KLin K V) : φ.fn 0 = 0 := by
  have h := φ.map_smul 0 0
  rw [zero_smul, zero_mul] at h
  exact h

private lemma KLin.map_sub {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (φ : KLin K V) (u v : V) : φ.fn (u - v) = φ.fn u - φ.fn v := by
  rw [sub_eq_add_neg, φ.map_add, ← neg_one_smul K v, φ.map_smul, neg_one_mul, sub_eq_add_neg]

private lemma KLin.map_listSum {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]
    (φ : KLin K V) (l : List ι) (f : ι → V) :
    φ.fn (listSum (l.map f)) = listSum (l.map fun i => φ.fn (f i)) := by
  induction l with
  | nil => exact φ.map_zero
  | cons a l ih => simp only [List.map_cons, listSum_cons, φ.map_add, ih]

/-- Given `k` linearly independent $K$-linear functionals on `V`, there exists a dual basis
`x : Fin k → V` with `φ i (x j) = δ_{ij}`. -/
private lemma dual_basis_of_linIndep {K V : Type} [Field K] [AddCommGroup V] [Module K V] :
    ∀ (k : ℕ) (φ : Fin k → KLin K V),
      (∀ c : Fin k → K,
        (∀ v : V, listSum ((List.finRange k).map fun i => c i * (φ i).fn v) = 0) →
        ∀ i : Fin k, c i = 0) →
      ∃ x : Fin k → V, ∀ i j : Fin k, (φ i).fn (x j) = if i = j then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro φ _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k' ih =>
    intro φ hli
    have hli' : ∀ c : Fin k' → K,
        (∀ v : V, listSum ((List.finRange k').map fun i => c i * (φ i.castSucc).fn v) = 0) →
        ∀ i : Fin k', c i = 0 := by
      intro c hc i
      let c' : Fin (k' + 1) → K := fun j =>
        if hj : j.1 < k' then c ⟨j.1, hj⟩ else 0
      have hc' : ∀ v : V, listSum ((List.finRange (k' + 1)).map fun j => c' j * (φ j).fn v) = 0 := by
        intro v
        rw [listSum_finRange_succ_last]
        have hlast : c' ⟨k', by omega⟩ = 0 := by simp [c']
        rw [hlast, zero_mul, add_zero]
        have hcongr : listSum ((List.finRange k').map fun j => c' ⟨j.1, by omega⟩ * (φ ⟨j.1, by omega⟩).fn v) =
            listSum ((List.finRange k').map fun j => c j * (φ j.castSucc).fn v) :=
          listSum_map_congr (fun j _ => by simp only [c', dif_pos j.2]; rfl)
        rw [hcongr, hc v]
      have h0 := hli c' hc' i.castSucc
      have hlt : i.castSucc.1 < k' := i.2
      simp only [c', dif_pos hlt] at h0
      exact h0
    rcases ih (fun i => φ i.castSucc) hli' with ⟨x', hx'⟩
    -- Find `u : V` on which `ψ v := φ (last k') v - ∑_j φ (last k') (x' j) * φ j.castSucc v` is nonzero
    have hex_u : ∃ u : V, (φ (Fin.last k')).fn u -
        listSum ((List.finRange k').map fun j => (φ (Fin.last k')).fn (x' j) * (φ j.castSucc).fn u) ≠ 0 := by
      by_contra h
      let c : Fin (k' + 1) → K := fun j =>
        if hj : j.1 < k' then -((φ (Fin.last k')).fn (x' ⟨j.1, hj⟩)) else 1
      have hc : ∀ v : V, listSum ((List.finRange (k' + 1)).map fun j => c j * (φ j).fn v) = 0 := by
        intro v
        have hv0 : (φ (Fin.last k')).fn v -
            listSum ((List.finRange k').map fun j => (φ (Fin.last k')).fn (x' j) * (φ j.castSucc).fn v) = 0 := by
          by_contra hne; exact h ⟨v, hne⟩
        rw [listSum_finRange_succ_last]
        have hlast : c ⟨k', by omega⟩ = 1 := by simp [c]
        have hlast_eq : (⟨k', by omega⟩ : Fin (k' + 1)) = Fin.last k' := rfl
        rw [hlast, hlast_eq, one_mul]
        have hpre : listSum ((List.finRange k').map fun j => c ⟨j.1, by omega⟩ * (φ ⟨j.1, by omega⟩).fn v) =
            -(listSum ((List.finRange k').map fun j => (φ (Fin.last k')).fn (x' j) * (φ j.castSucc).fn v)) := by
          have h1 : listSum ((List.finRange k').map fun j => c ⟨j.1, by omega⟩ * (φ ⟨j.1, by omega⟩).fn v) =
              listSum ((List.finRange k').map fun j => (-1 : K) * ((φ (Fin.last k')).fn (x' j) * (φ j.castSucc).fn v)) := by
            apply listSum_map_congr
            intro j _
            simp only [c, dif_pos j.2, neg_mul, one_mul]; rfl
          rw [h1, finRange_sum_mul_left, neg_one_mul]
        rw [hpre, neg_add_eq_sub, hv0]
      have h1 := hli c hc (Fin.last k')
      have hlast : c (Fin.last k') = 1 := by simp [c, Fin.last]
      rw [hlast] at h1
      exact one_ne_zero h1
    rcases hex_u with ⟨u, hu⟩
    let s : K := (φ (Fin.last k')).fn u -
      listSum ((List.finRange k').map fun j => (φ (Fin.last k')).fn (x' j) * (φ j.castSucc).fn u)
    let y : V := u - listSum ((List.finRange k').map fun j => (φ j.castSucc).fn u • x' j)
    let x_last : V := s⁻¹ • y
    have hylast : (φ (Fin.last k')).fn y = s := by
      dsimp only [y, s]
      rw [KLin.map_sub, KLin.map_listSum]
      congr 1
      apply listSum_map_congr
      intro j _
      rw [(φ (Fin.last k')).map_smul, mul_comm]
    have hycast : ∀ i : Fin k', (φ i.castSucc).fn y = 0 := by
      intro i
      dsimp only [y]
      rw [KLin.map_sub, KLin.map_listSum]
      have hsum : listSum ((List.finRange k').map fun j => (φ i.castSucc).fn ((φ j.castSucc).fn u • x' j)) =
          (φ i.castSucc).fn u := by
        rw [listSum_finRange_single i _ (fun j hji => by
          rw [(φ i.castSucc).map_smul, hx' i j, if_neg (Ne.symm hji), mul_zero])]
        rw [(φ i.castSucc).map_smul, hx' i i, if_pos rfl, mul_one]
      rw [hsum, sub_self]
    let x : Fin (k' + 1) → V := fun j =>
      if hj : j.1 < k' then x' ⟨j.1, hj⟩ - (φ (Fin.last k')).fn (x' ⟨j.1, hj⟩) • x_last
      else x_last
    refine ⟨x, fun i j => ?_⟩
    by_cases hi : i.1 < k'
    · have hieq : i = (⟨i.1, hi⟩ : Fin k').castSucc := rfl
      by_cases hj : j.1 < k'
      · have hjeq : j = (⟨j.1, hj⟩ : Fin k').castSucc := rfl
        dsimp only [x]
        rw [dif_pos hj, hieq, KLin.map_sub, (φ _).map_smul, (φ _).map_smul, hycast, mul_zero, mul_zero, sub_zero, hx']
        by_cases heq : (⟨i.1, hi⟩ : Fin k') = ⟨j.1, hj⟩
        · rw [if_pos heq, if_pos (by rw [hjeq, heq])]
        · rw [if_neg heq]
          have hne' : (⟨i.1, hi⟩ : Fin k').castSucc ≠ j := fun h => heq (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h))
          rw [if_neg hne']
      · dsimp only [x]
        rw [dif_neg hj, hieq, (φ _).map_smul, hycast, mul_zero]
        rw [if_neg (fun h => by have := congrArg Fin.val h; omega)]
    · have hieq : i = Fin.last k' := Fin.ext (by simp [Fin.last]; omega)
      rw [hieq]
      by_cases hj : j.1 < k'
      · dsimp only [x]
        rw [dif_pos hj, KLin.map_sub, (φ _).map_smul, (φ _).map_smul, hylast, inv_mul_cancel₀ hu, mul_one, sub_self]
        rw [if_neg (fun h => by have := congrArg Fin.val h; simp [Fin.last] at this; omega)]
      · have hjeq : j = Fin.last k' := Fin.ext (by simp [Fin.last]; omega)
        dsimp only [x]
        rw [dif_neg hj, (φ _).map_smul, hylast, inv_mul_cancel₀ hu, if_pos hjeq.symm]

/-- Given a $K$-linear map `M : (Fin d → K) → (Fin r → K)` with `r + k ≤ d`, there exist `k`
linearly independent vectors in `ker M`. -/
private lemma exists_linIndep_in_ker {K : Type} [Field K] {d r : ℕ}
    (M : (Fin d → K) → (Fin r → K))
    (hadd : ∀ v w i, M (fun a => v a + w a) i = M v i + M w i)
    (hsmul : ∀ c v i, M (fun a => c * v a) i = c * M v i) :
    ∀ (k : ℕ), r + k ≤ d →
      ∃ u : Fin k → (Fin d → K),
        (∀ i : Fin k, ∀ j : Fin r, M (u i) j = 0) ∧
        (∀ c : Fin k → K,
          (∀ a : Fin d, listSum ((List.finRange k).map fun i => c i * u i a) = 0) →
          ∀ i : Fin k, c i = 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  | succ k' ih =>
    intro hle
    rcases ih (by omega) with ⟨u', hu'ker, hu'li⟩
    let : AddCommGroup (Fin d → K) :=
      { add := fun f g i => f i + g i
        add_assoc := fun _ _ _ => funext fun _ => add_assoc _ _ _
        zero := fun _ => 0
        zero_add := fun _ => funext fun _ => zero_add _
        add_zero := fun _ => funext fun _ => add_zero _
        nsmul := nsmulRec
        neg := fun f i => -f i
        sub := fun f g i => f i - g i
        sub_eq_add_neg := fun _ _ => funext fun _ => sub_eq_add_neg _ _
        zsmul := zsmulRec
        neg_add_cancel := fun _ => funext fun _ => neg_add_cancel _
        add_comm := fun _ _ => funext fun _ => add_comm _ _ }
    let : Module K (Fin d → K) :=
      { smul := fun c f i => c * f i
        one_smul := fun _ => funext fun _ => one_mul _
        mul_smul := fun _ _ _ => funext fun _ => mul_assoc _ _ _
        smul_zero := fun _ => funext fun _ => mul_zero _
        smul_add := fun _ _ _ => funext fun _ => mul_add _ _ _
        add_smul := fun _ _ _ => funext fun _ => add_mul _ _ _
        zero_smul := fun _ => funext fun _ => zero_mul _ }
    -- Build canonical pairing functionals `φ i (ξ) := ∑_a u' i a * ξ a` on `Fin d → K`
    let φ : Fin k' → KLin K (Fin d → K) := fun i =>
      { fn := fun ξ => listSum ((List.finRange d).map fun a => u' i a * ξ a)
        map_add := fun ξ₁ ξ₂ => by
          rw [← finRange_sum_add]
          apply listSum_map_congr
          intro a _; exact mul_add _ _ _
        map_smul := fun s ξ => by
          rw [← finRange_sum_mul_left]
          apply listSum_map_congr
          intro a _
          change u' i a * (s * ξ a) = s * (u' i a * ξ a)
          rw [← mul_assoc, mul_comm (u' i a) s, mul_assoc] }
    have hφli : ∀ c : Fin k' → K,
        (∀ ξ : Fin d → K, listSum ((List.finRange k').map fun i => c i * (φ i).fn ξ) = 0) →
        ∀ i : Fin k', c i = 0 := by
      intro c hc
      apply hu'li c
      intro a
      let ea : Fin d → K := fun b => if b = a then 1 else 0
      have hca := hc ea
      have hcongr : listSum ((List.finRange k').map fun i => c i * (φ i).fn ea) =
          listSum ((List.finRange k').map fun i => c i * u' i a) := by
        apply listSum_map_congr
        intro i _
        congr 1
        dsimp only [φ]
        rw [listSum_finRange_single a _ (fun b hba => by simp [ea, hba])]
        simp [ea]
      rw [hcongr] at hca
      exact hca
    rcases dual_basis_of_linIndep k' φ hφli with ⟨ξ, hξ⟩
    -- Augmented linear map `M' : (Fin d → K) → (Fin (r + k') → K)`
    let M' : (Fin d → K) → (Fin (r + k') → K) := fun w j =>
      if hj : j.1 < r then M w ⟨j.1, hj⟩
      else listSum ((List.finRange d).map fun a => w a * ξ ⟨j.1 - r, by omega⟩ a)
    have hM'add : ∀ v w j, M' (fun a => v a + w a) j = M' v j + M' w j := by
      intro v w j
      dsimp only [M']
      by_cases hj : j.1 < r
      · rw [dif_pos hj, dif_pos hj, dif_pos hj, hadd]
      · rw [dif_neg hj, dif_neg hj, dif_neg hj, ← finRange_sum_add]
        apply listSum_map_congr
        intro a _; exact add_mul _ _ _
    have hM'smul : ∀ s v j, M' (fun a => s * v a) j = s * M' v j := by
      intro s v j
      dsimp only [M']
      by_cases hj : j.1 < r
      · rw [dif_pos hj, dif_pos hj, hsmul]
      · rw [dif_neg hj, dif_neg hj, ← finRange_sum_mul_left]
        apply listSum_map_congr
        intro a _; exact mul_assoc _ _ _
    rcases no_inj_larger_fin (by omega : r + k' < d) M' hM'add hM'smul with ⟨w, ⟨a₀, ha₀⟩, hw0⟩
    have hw_ker : ∀ j : Fin r, M w j = 0 := by
      intro j
      have h := hw0 ⟨j.1, by omega⟩
      dsimp only [M'] at h
      rw [dif_pos j.2] at h
      exact h
    have hw_orth : ∀ j : Fin k', listSum ((List.finRange d).map fun a => w a * ξ j a) = 0 := by
      intro j
      have h := hw0 ⟨r + j.1, by omega⟩
      dsimp only [M'] at h
      rw [dif_neg (by omega : ¬(r + j.1 < r))] at h
      simpa only [show r + j.1 - r = j.1 by omega] using h
    let u : Fin (k' + 1) → (Fin d → K) := fun i =>
      if hi : i.1 < k' then u' ⟨i.1, hi⟩ else w
    refine ⟨u, fun i j => ?_, fun c hc i => ?_⟩
    · dsimp only [u]
      by_cases hi : i.1 < k'
      · rw [dif_pos hi]; exact hu'ker ⟨i.1, hi⟩ j
      · rw [dif_neg hi]; exact hw_ker j
    · -- First show `c j = 0` for all `j < k'` by pairing with `ξ j`
      have hcj : ∀ j : Fin k', c j.castSucc = 0 := by
        intro j
        have hpair : listSum ((List.finRange d).map fun a =>
            (listSum ((List.finRange (k' + 1)).map fun m => c m * u m a)) * ξ j a) = 0 :=
          listSum_eq_zero_of_forall (fun a _ => by rw [hc a, zero_mul])
        have hswap : listSum ((List.finRange d).map fun a =>
            (listSum ((List.finRange (k' + 1)).map fun m => c m * u m a)) * ξ j a) =
            listSum ((List.finRange (k' + 1)).map fun m =>
              c m * listSum ((List.finRange d).map fun a => u m a * ξ j a)) := by
          have h1 : listSum ((List.finRange d).map fun a =>
              (listSum ((List.finRange (k' + 1)).map fun m => c m * u m a)) * ξ j a) =
              listSum ((List.finRange d).map fun a =>
                listSum ((List.finRange (k' + 1)).map fun m => c m * (u m a * ξ j a))) := by
            apply listSum_map_congr
            intro a _
            rw [mul_comm, ← finRange_sum_mul_left]
            apply listSum_map_congr
            intro m _
            rw [mul_comm (ξ j a), mul_assoc]
          rw [h1, listSum_swap]
          apply listSum_map_congr
          intro m _
          rw [finRange_sum_mul_left]
        rw [hswap, listSum_finRange_succ_last] at hpair
        have hlast : listSum ((List.finRange d).map fun a => u ⟨k', by omega⟩ a * ξ j a) = 0 := by
          simp only [u, show ¬(k' < k') by omega, dite_false]
          exact hw_orth j
        rw [hlast, mul_zero, add_zero] at hpair
        rw [listSum_finRange_single j _ (fun m hmj => by
          have hum : listSum ((List.finRange d).map fun a => u ⟨m.1, by omega⟩ a * ξ j a) = 0 := by
            simp only [u, dif_pos m.2]
            have h := hξ m j
            rw [if_neg hmj] at h
            exact h
          rw [hum, mul_zero])] at hpair
        have huj : listSum ((List.finRange d).map fun a => u ⟨j.1, by omega⟩ a * ξ j a) = 1 := by
          simp only [u, dif_pos j.2]
          have h := hξ j j
          rw [if_pos rfl] at h
          exact h
        rw [huj, mul_one] at hpair
        exact hpair
      by_cases hi : i.1 < k'
      · exact hcj ⟨i.1, hi⟩
      · have hieq : i = Fin.last k' := Fin.ext (by simp [Fin.last]; omega)
        rw [hieq]
        have ha := hc a₀
        rw [listSum_finRange_succ_last] at ha
        have hpre0 : listSum ((List.finRange k').map fun m => c ⟨m.1, by omega⟩ * u ⟨m.1, by omega⟩ a₀) = 0 :=
          listSum_eq_zero_of_forall (fun m _ => by have hm : c ⟨m.1, by omega⟩ = 0 := hcj m; rw [hm, zero_mul])
        rw [hpre0, zero_add] at ha
        have hulast : u ⟨k', by omega⟩ a₀ = w a₀ := by simp [u]
        rw [hulast] at ha
        rcases mul_eq_zero.mp ha with hc0 | hw0'
        · exact hc0
        · exact absurd hw0' ha₀

-- ============================================================================
-- Section 6: Dimension obstruction in `R` and non-existence of coequalizers
-- ============================================================================

-- Fibonacci word counts: `|words N| - 1` at `N = 1, 2, 3, 4, 5, 7`
private lemma words_len_1 : (words 1).length - 1 = 0 := by decide
private lemma words_len_2 : (words 2).length - 1 = 1 := by decide
private lemma words_len_3 : (words 3).length - 1 = 2 := by decide
private lemma words_len_4 : (words 4).length - 1 = 4 := by decide
private lemma words_len_5 : (words 5).length - 1 = 7 := by decide
private lemma words_len_7 : (words 7).length - 1 = 20 := by decide

private def listSumInt : List ℤ → ℤ
  | [] => 0
  | a :: l => a + listSumInt l

private def castHomObj {K : Type} [Field K] {R : AInfCat K}
    {a b x0 : R.Obj} {d₁ d₂ : ℤ} (ha : a = x0) (hb : b = x0) (hd : d₁ = d₂)
    (f : R.Hom a b d₁) : R.Hom x0 x0 d₂ := by
  subst ha; subst hb; subst hd; exact f

private lemma castHomObj_add {K : Type} [Field K] {R : AInfCat K}
    {a b x0 : R.Obj} {d₁ d₂ : ℤ} (ha : a = x0) (hb : b = x0) (hd : d₁ = d₂)
    (f g : R.Hom a b d₁) :
    castHomObj ha hb hd (f + g) = castHomObj ha hb hd f + castHomObj ha hb hd g := by
  subst ha; subst hb; subst hd; rfl

private lemma castHomObj_smul {K : Type} [Field K] {R : AInfCat K}
    {a b x0 : R.Obj} {d₁ d₂ : ℤ} (ha : a = x0) (hb : b = x0) (hd : d₁ = d₂)
    (c : K) (f : R.Hom a b d₁) :
    castHomObj ha hb hd (c • f) = c • castHomObj ha hb hd f := by
  subst ha; subst hb; subst hd; rfl

/-- Evaluate a list of graded linear functionals `⟨j, φ⟩` (on `R.Hom x0 x0 (1 - j)`) on a path. -/
private def tensorEval {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    (huniq : ∀ x : R.Obj, x = x0) :
    (L : List (Σ j : ℤ, KLin K (R.Hom x0 x0 (1 - j)))) →
      ∀ {x y : R.Obj} {t : ℤ}, Path R.Obj R.Hom x y t → K
  | [], _, _, _, Path.nil _ => 1
  | [], _, _, _, Path.cons _ _ => 0
  | _ :: _, _, _, _, Path.nil _ => 0
  | ⟨j, φ⟩ :: L', _, _, _, Path.cons (x := a) (y := b) (d := d) f rest =>
    if hd : d = 1 - j then
      φ.fn (castHomObj (huniq a) (huniq b) hd f) * tensorEval huniq L' rest
    else 0

private lemma tensorEval_cast {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    (huniq : ∀ x : R.Obj, x = x0)
    (L : List (Σ j : ℤ, KLin K (R.Hom x0 x0 (1 - j))))
    {x y : R.Obj} {t₁ t₂ : ℤ} (h : t₁ = t₂) (p : Path R.Obj R.Hom x y t₁) :
    tensorEval huniq L (p.cast h) = tensorEval huniq L p := by
  subst h; rfl

private lemma tensorEval_add {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    (huniq : ∀ x : R.Obj, x = x0) :
    ∀ (L : List (Σ j : ℤ, KLin K (R.Hom x0 x0 (1 - j))))
      {x y z u : R.Obj} {t₁ d t₂ : ℤ}
      (p₁ : Path R.Obj R.Hom x y t₁) (f g : R.Hom y z d) (p₂ : Path R.Obj R.Hom z u t₂),
      tensorEval huniq L (p₁.append (Path.cons (f + g) p₂)) =
        tensorEval huniq L (p₁.append (Path.cons f p₂)) +
        tensorEval huniq L (p₁.append (Path.cons g p₂))
  | L, _, _, _, _, _, d, _, Path.nil _, f, g, p₂ => by
    dsimp only [Path.append]
    rw [tensorEval_cast, tensorEval_cast, tensorEval_cast]
    cases L with
    | nil => simp [tensorEval]
    | cons hL L' =>
      rcases hL with ⟨j, φ⟩
      dsimp only [tensorEval]
      by_cases hd : d = 1 - j
      · rw [dif_pos hd, dif_pos hd, dif_pos hd, castHomObj_add, φ.map_add, add_mul]
      · rw [dif_neg hd, dif_neg hd, dif_neg hd, add_zero]
  | L, _, _, _, _, _, _, _, Path.cons (d := d0) f0 rest, f, g, p₂ => by
    dsimp only [Path.append]
    rw [tensorEval_cast, tensorEval_cast, tensorEval_cast]
    cases L with
    | nil => simp [tensorEval]
    | cons hL L' =>
      rcases hL with ⟨j, φ⟩
      dsimp only [tensorEval]
      by_cases hd : d0 = 1 - j
      · rw [dif_pos hd, dif_pos hd, dif_pos hd, tensorEval_add huniq L' rest f g p₂, mul_add]
      · rw [dif_neg hd, dif_neg hd, dif_neg hd, add_zero]

private lemma tensorEval_smul {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    (huniq : ∀ x : R.Obj, x = x0) :
    ∀ (L : List (Σ j : ℤ, KLin K (R.Hom x0 x0 (1 - j))))
      {x y z u : R.Obj} {t₁ d t₂ : ℤ}
      (p₁ : Path R.Obj R.Hom x y t₁) (c : K) (f : R.Hom y z d) (p₂ : Path R.Obj R.Hom z u t₂),
      tensorEval huniq L (p₁.append (Path.cons (c • f) p₂)) =
        c * tensorEval huniq L (p₁.append (Path.cons f p₂))
  | L, _, _, _, _, _, d, _, Path.nil _, c, f, p₂ => by
    dsimp only [Path.append]
    rw [tensorEval_cast, tensorEval_cast]
    cases L with
    | nil => simp [tensorEval]
    | cons hL L' =>
      rcases hL with ⟨j, φ⟩
      dsimp only [tensorEval]
      by_cases hd : d = 1 - j
      · rw [dif_pos hd, dif_pos hd, castHomObj_smul, φ.map_smul, mul_assoc]
      · rw [dif_neg hd, dif_neg hd, mul_zero]
  | L, _, _, _, _, _, _, _, Path.cons (d := d0) f0 rest, c, f, p₂ => by
    dsimp only [Path.append]
    rw [tensorEval_cast, tensorEval_cast]
    cases L with
    | nil => simp [tensorEval]
    | cons hL L' =>
      rcases hL with ⟨j, φ⟩
      dsimp only [tensorEval]
      by_cases hd : d0 = 1 - j
      · rw [dif_pos hd, dif_pos hd, tensorEval_smul huniq L' rest c f p₂,
          ← mul_assoc, mul_comm _ c, mul_assoc]
      · rw [dif_neg hd, dif_neg hd, mul_zero]

private def tensorPathLin {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    (huniq : ∀ x : R.Obj, x = x0)
    (L : List (Σ j : ℤ, KLin K (R.Hom x0 x0 (1 - j)))) :
    PathLinAt R (-listSumInt (L.map Sigma.fst)) where
  eval := fun p => tensorEval huniq L p
  eval_add := fun h p₁ f g p₂ => by
    rw [tensorEval_cast, tensorEval_cast, tensorEval_cast]
    exact tensorEval_add huniq L p₁ f g p₂
  eval_smul := fun h p₁ c f p₂ => by
    rw [tensorEval_cast, tensorEval_cast]
    exact tensorEval_smul huniq L p₁ c f p₂

/-- Build a path in `R` from a list of homogeneous morphisms `⟨j, v⟩` of degree `1 - j`. -/
private def mkVPath {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj} :
    (vs : List (Σ j : ℤ, R.Hom x0 x0 (1 - j))) →
      Path R.Obj R.Hom x0 x0 (-listSumInt (vs.map Sigma.fst))
  | [] => Path.nil x0
  | ⟨j, v⟩ :: vs' =>
    (Path.cons v (mkVPath vs')).cast (by simp [listSumInt]; omega)

private lemma mkVPath_length {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    (vs : List (Σ j : ℤ, R.Hom x0 x0 (1 - j))) :
    (mkVPath vs).length = vs.length := by
  induction vs with
  | nil => rfl
  | cons hv vs' ih =>
    rcases hv with ⟨j, v⟩
    simp [mkVPath, Path.length_cast, Path.length, ih]

private lemma tensorEval_mkVPath_nil_cons {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    (huniq : ∀ x : R.Obj, x = x0) (hv : Σ j : ℤ, R.Hom x0 x0 (1 - j))
    (vs : List (Σ j : ℤ, R.Hom x0 x0 (1 - j))) :
    tensorEval huniq [] (mkVPath (hv :: vs)) = 0 := by
  rcases hv with ⟨j, v⟩
  dsimp only [mkVPath]
  rw [tensorEval_cast]; rfl

private lemma tensorEval_mkVPath_cons {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    (huniq : ∀ x : R.Obj, x = x0)
    (j₁ : ℤ) (φ : KLin K (R.Hom x0 x0 (1 - j₁)))
    (L' : List (Σ j : ℤ, KLin K (R.Hom x0 x0 (1 - j))))
    (j₂ : ℤ) (v : R.Hom x0 x0 (1 - j₂))
    (vs' : List (Σ j : ℤ, R.Hom x0 x0 (1 - j))) :
    tensorEval huniq (⟨j₁, φ⟩ :: L') (mkVPath (⟨j₂, v⟩ :: vs')) =
      if h : j₂ = j₁ then φ.fn (h ▸ v) * tensorEval huniq L' (mkVPath vs') else 0 := by
  dsimp only [mkVPath]
  rw [tensorEval_cast]
  dsimp only [tensorEval]
  by_cases h : j₂ = j₁
  · subst h
    rw [dif_pos rfl, dif_pos rfl]
    rfl
  · have hne : ¬(1 - j₂ = 1 - j₁) := by omega
    rw [dif_neg hne, dif_neg h]

/-- Split a path at length `k` and multiply `α` on the prefix by `β` on the suffix. -/
private def splitEvalAux {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    {t₁ t₂ : ℤ} (α : PathLinAt R t₁) (β : PathLinAt R t₂) :
    (k : ℕ) → ∀ {u y : R.Obj} {ta tr : ℤ},
      Path R.Obj R.Hom x0 u ta → Path R.Obj R.Hom u y tr → K
  | 0, _, _, ta, tr, acc, rest =>
    if h1 : ta = t₁ then
      if h2 : tr = t₂ then α.eval (acc.cast h1) * β.eval (rest.cast h2) else 0
    else 0
  | _ + 1, _, _, _, _, _, Path.nil _ => 0
  | k + 1, _, _, _, _, acc, Path.cons f rest =>
    splitEvalAux α β k (acc.append (Path.cons f (Path.nil _))) rest

private lemma splitEvalAux_cast_left {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    {t₁ t₂ : ℤ} (α : PathLinAt R t₁) (β : PathLinAt R t₂) :
    ∀ (k : ℕ) {u y : R.Obj} {ta₁ ta₂ tr : ℤ} (h : ta₁ = ta₂)
      (acc : Path R.Obj R.Hom x0 u ta₁) (rest : Path R.Obj R.Hom u y tr),
      splitEvalAux α β k (acc.cast h) rest = splitEvalAux α β k acc rest := by
  intro k u y ta₁ ta₂ tr h acc rest; subst h; rfl

private lemma splitEvalAux_cast_right {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    {t₁ t₂ : ℤ} (α : PathLinAt R t₁) (β : PathLinAt R t₂) :
    ∀ (k : ℕ) {u y : R.Obj} {ta tr₁ tr₂ : ℤ} (h : tr₁ = tr₂)
      (acc : Path R.Obj R.Hom x0 u ta) (rest : Path R.Obj R.Hom u y tr₁),
      splitEvalAux α β k acc (rest.cast h) = splitEvalAux α β k acc rest := by
  intro k u y ta tr₁ tr₂ h acc rest; subst h; rfl

private lemma splitEvalAux_of_lt {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    {t₁ t₂ : ℤ} (α : PathLinAt R t₁) (β : PathLinAt R t₂) :
    ∀ (k : ℕ) {u y : R.Obj} {ta tr : ℤ}
      (acc : Path R.Obj R.Hom x0 u ta) (rest : Path R.Obj R.Hom u y tr),
      rest.length < k → splitEvalAux α β k acc rest = 0
  | 0, _, _, _, _, _, _, hlt => by omega
  | k + 1, _, _, _, _, _, Path.nil _, _ => rfl
  | k + 1, _, _, _, _, acc, Path.cons f rest, hlt => by
    dsimp only [splitEvalAux]
    exact splitEvalAux_of_lt α β k _ rest (by simp [Path.length] at hlt; omega)

private lemma path_append_nil_right {Obj : Type} {Hom : Obj → Obj → ℤ → Type} :
    ∀ {x y : Obj} {t : ℤ} (p : Path Obj Hom x y t),
      p.append (Path.nil y) = p.cast (by omega)
  | _, _, _, Path.nil _ => rfl
  | _, _, _, Path.cons f rest => by
    dsimp only [Path.append]
    rw [path_append_nil_right rest, Path.cast_cons, Path.cast_cast]

private lemma splitEvalAux_append {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    {t₁ t₂ : ℤ} (α : PathLinAt R t₁) (β : PathLinAt R t₂) :
    ∀ {u v y : R.Obj} {ta tq tr : ℤ}
      (acc : Path R.Obj R.Hom x0 u ta) (q : Path R.Obj R.Hom u v tq)
      (r : Path R.Obj R.Hom v y tr),
      splitEvalAux α β q.length acc (q.append r) =
        splitEvalAux α β 0 (acc.append q) r := by
  intro u v y ta tq tr acc q r
  induction q generalizing ta with
  | nil _ =>
    dsimp only [Path.length]
    rw [Path.append_nil_left, splitEvalAux_cast_right, path_append_nil_right, splitEvalAux_cast_left]
  | @cons u1 v1 w1 d1 t1 f rest ih =>
    dsimp only [Path.length]
    have hcons : (Path.cons f rest).append r = (Path.cons f (rest.append r)).cast (by omega) := rfl
    rw [hcons, splitEvalAux_cast_right]
    dsimp only [splitEvalAux]
    rw [ih (acc.append (Path.cons f (Path.nil v1)))]
    have hassoc : (acc.append (Path.cons f (Path.nil v1))).append rest =
        (acc.append (Path.cons f rest)).cast (by omega) := by
      rw [path_append_assoc]
      have hnil : (Path.cons f (Path.nil v1)).append rest = (Path.cons f rest).cast (by omega) := by
        dsimp only [Path.append]; rw [Path.cast_cons, Path.cast_cast]
      rw [hnil, Path.cast_append_right, Path.cast_cast]
    rw [hassoc, splitEvalAux_cast_left]
    rfl

private lemma splitEvalAux_add_acc {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    {t₁ t₂ : ℤ} (α : PathLinAt R t₁) (β : PathLinAt R t₂) :
    ∀ (k : ℕ) {a b u y : R.Obj} {ta₁ d ta₂ tr : ℤ}
      (q₁ : Path R.Obj R.Hom x0 a ta₁) (f g : R.Hom a b d)
      (q₂ : Path R.Obj R.Hom b u ta₂) (rest : Path R.Obj R.Hom u y tr),
      splitEvalAux α β k (q₁.append (Path.cons (f + g) q₂)) rest =
        splitEvalAux α β k (q₁.append (Path.cons f q₂)) rest +
        splitEvalAux α β k (q₁.append (Path.cons g q₂)) rest
  | 0, _, _, _, _, ta₁, d, ta₂, tr, q₁, f, g, q₂, rest => by
    dsimp only [splitEvalAux]
    by_cases h1 : ta₁ + (d - 1 + ta₂) = t₁
    · by_cases h2 : tr = t₂
      · rw [dif_pos h1, dif_pos h1, dif_pos h1, dif_pos h2, dif_pos h2, dif_pos h2,
          α.eval_add h1 q₁ f g q₂, add_mul]
      · simp [h1, h2]
    · simp [h1]
  | k + 1, _, _, _, _, _, _, _, _, _, _, _, _, Path.nil _ => by simp [splitEvalAux]
  | k + 1, a, b, _, _, _, d, _, _, q₁, f, g, q₂, Path.cons f0 rest => by
    dsimp only [splitEvalAux]
    have hconv : ∀ (h' : R.Hom a b d),
        (q₁.append (Path.cons h' q₂)).append (Path.cons f0 (Path.nil _)) =
        (q₁.append (Path.cons h' (q₂.append (Path.cons f0 (Path.nil _))))).cast (by omega) := by
      intro h'
      rw [path_append_assoc]
      have h2 : (Path.cons h' q₂).append (Path.cons f0 (Path.nil _)) =
          (Path.cons h' (q₂.append (Path.cons f0 (Path.nil _)))).cast (by omega) := rfl
      rw [h2, Path.cast_append_right, Path.cast_cast]
    rw [hconv (f + g), hconv f, hconv g,
      splitEvalAux_cast_left, splitEvalAux_cast_left, splitEvalAux_cast_left]
    exact splitEvalAux_add_acc α β k q₁ f g (q₂.append (Path.cons f0 (Path.nil _))) rest

private lemma splitEvalAux_smul_acc {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    {t₁ t₂ : ℤ} (α : PathLinAt R t₁) (β : PathLinAt R t₂) :
    ∀ (k : ℕ) {a b u y : R.Obj} {ta₁ d ta₂ tr : ℤ}
      (q₁ : Path R.Obj R.Hom x0 a ta₁) (c : K) (f : R.Hom a b d)
      (q₂ : Path R.Obj R.Hom b u ta₂) (rest : Path R.Obj R.Hom u y tr),
      splitEvalAux α β k (q₁.append (Path.cons (c • f) q₂)) rest =
        c * splitEvalAux α β k (q₁.append (Path.cons f q₂)) rest
  | 0, _, _, _, _, ta₁, d, ta₂, tr, q₁, c, f, q₂, rest => by
    dsimp only [splitEvalAux]
    by_cases h1 : ta₁ + (d - 1 + ta₂) = t₁
    · by_cases h2 : tr = t₂
      · rw [dif_pos h1, dif_pos h1, dif_pos h2, dif_pos h2, α.eval_smul h1 q₁ c f q₂, mul_assoc]
      · simp [h1, h2]
    · simp [h1]
  | k + 1, _, _, _, _, _, _, _, _, _, _, _, _, Path.nil _ => by simp [splitEvalAux]
  | k + 1, a, b, _, _, _, d, _, _, q₁, c, f, q₂, Path.cons f0 rest => by
    dsimp only [splitEvalAux]
    have hconv : ∀ (h' : R.Hom a b d),
        (q₁.append (Path.cons h' q₂)).append (Path.cons f0 (Path.nil _)) =
        (q₁.append (Path.cons h' (q₂.append (Path.cons f0 (Path.nil _))))).cast (by omega) := by
      intro h'
      rw [path_append_assoc]
      have h2 : (Path.cons h' q₂).append (Path.cons f0 (Path.nil _)) =
          (Path.cons h' (q₂.append (Path.cons f0 (Path.nil _)))).cast (by omega) := rfl
      rw [h2, Path.cast_append_right, Path.cast_cast]
    rw [hconv (c • f), hconv f, splitEvalAux_cast_left, splitEvalAux_cast_left]
    exact splitEvalAux_smul_acc α β k q₁ c f (q₂.append (Path.cons f0 (Path.nil _))) rest

private lemma splitEvalAux_add_rest {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    {t₁ t₂ : ℤ} (α : PathLinAt R t₁) (β : PathLinAt R t₂) :
    ∀ (k : ℕ) {u a b y : R.Obj} {ta tr₁ d tr₂ : ℤ}
      (acc : Path R.Obj R.Hom x0 u ta) (p₁ : Path R.Obj R.Hom u a tr₁)
      (f g : R.Hom a b d) (p₂ : Path R.Obj R.Hom b y tr₂),
      splitEvalAux α β k acc (p₁.append (Path.cons (f + g) p₂)) =
        splitEvalAux α β k acc (p₁.append (Path.cons f p₂)) +
        splitEvalAux α β k acc (p₁.append (Path.cons g p₂))
  | 0, _, _, _, _, ta, tr₁, d, tr₂, acc, p₁, f, g, p₂ => by
    dsimp only [splitEvalAux]
    by_cases h1 : ta = t₁
    · by_cases h2 : tr₁ + (d - 1 + tr₂) = t₂
      · rw [dif_pos h1, dif_pos h1, dif_pos h1, dif_pos h2, dif_pos h2, dif_pos h2,
          β.eval_add h2 p₁ f g p₂, mul_add]
      · simp [h1, h2]
    · simp [h1]
  | k + 1, _, _, _, _, _, _, _, _, acc, Path.nil _, f, g, p₂ => by
    dsimp only [Path.append]
    rw [splitEvalAux_cast_right, splitEvalAux_cast_right, splitEvalAux_cast_right]
    dsimp only [splitEvalAux]
    exact splitEvalAux_add_acc α β k acc f g (Path.nil _) p₂
  | k + 1, _, _, _, _, _, _, _, _, acc, Path.cons f0 rest, f, g, p₂ => by
    dsimp only [Path.append]
    rw [splitEvalAux_cast_right, splitEvalAux_cast_right, splitEvalAux_cast_right]
    dsimp only [splitEvalAux]
    exact splitEvalAux_add_rest α β k (acc.append (Path.cons f0 (Path.nil _))) rest f g p₂

private lemma splitEvalAux_smul_rest {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    {t₁ t₂ : ℤ} (α : PathLinAt R t₁) (β : PathLinAt R t₂) :
    ∀ (k : ℕ) {u a b y : R.Obj} {ta tr₁ d tr₂ : ℤ}
      (acc : Path R.Obj R.Hom x0 u ta) (p₁ : Path R.Obj R.Hom u a tr₁)
      (c : K) (f : R.Hom a b d) (p₂ : Path R.Obj R.Hom b y tr₂),
      splitEvalAux α β k acc (p₁.append (Path.cons (c • f) p₂)) =
        c * splitEvalAux α β k acc (p₁.append (Path.cons f p₂))
  | 0, _, _, _, _, ta, tr₁, d, tr₂, acc, p₁, c, f, p₂ => by
    dsimp only [splitEvalAux]
    by_cases h1 : ta = t₁
    · by_cases h2 : tr₁ + (d - 1 + tr₂) = t₂
      · rw [dif_pos h1, dif_pos h1, dif_pos h2, dif_pos h2, β.eval_smul h2 p₁ c f p₂,
          ← mul_assoc, mul_comm _ c, mul_assoc]
      · simp [h1, h2]
    · simp [h1]
  | k + 1, _, _, _, _, _, _, _, _, acc, Path.nil _, c, f, p₂ => by
    dsimp only [Path.append]
    rw [splitEvalAux_cast_right, splitEvalAux_cast_right]
    dsimp only [splitEvalAux]
    exact splitEvalAux_smul_acc α β k acc c f (Path.nil _) p₂
  | k + 1, _, _, _, _, _, _, _, _, acc, Path.cons f0 rest, c, f, p₂ => by
    dsimp only [Path.append]
    rw [splitEvalAux_cast_right, splitEvalAux_cast_right]
    dsimp only [splitEvalAux]
    exact splitEvalAux_smul_rest α β k (acc.append (Path.cons f0 (Path.nil _))) rest c f p₂

private def splitPathLin {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    (huniq : ∀ x : R.Obj, x = x0) (k : ℕ) {t₁ t₂ : ℤ}
    (α : PathLinAt R t₁) (β : PathLinAt R t₂) : PathLinAt R (t₁ + t₂) where
  eval := fun {x y} p => splitEvalAux α β k (Path.nil x0) (huniq x ▸ p)
  eval_add := fun {x y z u t₁' d t₂'} h p₁ f g p₂ => by
    have hx := huniq x
    subst hx
    rw [splitEvalAux_cast_right, splitEvalAux_cast_right, splitEvalAux_cast_right]
    exact splitEvalAux_add_rest α β k (Path.nil x) p₁ f g p₂
  eval_smul := fun {x y z u t₁' d t₂'} h p₁ c f p₂ => by
    have hx := huniq x
    subst hx
    rw [splitEvalAux_cast_right, splitEvalAux_cast_right]
    exact splitEvalAux_smul_rest α β k (Path.nil x) p₁ c f p₂

private lemma splitPathLin_eval_append {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    (huniq : ∀ x : R.Obj, x = x0) {t₁ t₂ : ℤ}
    (α : PathLinAt R t₁) (β : PathLinAt R t₂)
    (p₁ : Path R.Obj R.Hom x0 x0 t₁) (p₂ : Path R.Obj R.Hom x0 x0 t₂) :
    (splitPathLin huniq p₁.length α β).eval (p₁.append p₂) = α.eval p₁ * β.eval p₂ := by
  dsimp only [splitPathLin]
  rw [splitEvalAux_append, Path.append_nil_left, splitEvalAux_cast_left]
  dsimp only [splitEvalAux]
  rw [dif_pos rfl, dif_pos rfl]
  rfl

private lemma splitPathLin_eval_of_lt {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    (huniq : ∀ x : R.Obj, x = x0) (k : ℕ) {t₁ t₂ : ℤ}
    (α : PathLinAt R t₁) (β : PathLinAt R t₂)
    (p : Path R.Obj R.Hom x0 x0 (t₁ + t₂)) (hlt : p.length < k) :
    (splitPathLin huniq k α β).eval p = 0 := by
  dsimp only [splitPathLin]
  exact splitEvalAux_of_lt α β k (Path.nil x0) p hlt

private def PathLinAt.castTarget {K : Type} [Field K] {R : AInfCat K} {t₁ t₂ : ℤ}
    (h : t₁ = t₂) (α : PathLinAt R t₁) : PathLinAt R t₂ :=
  h ▸ α

private lemma PathLinAt.castTarget_eval {K : Type} [Field K] {R : AInfCat K} {t₁ t₂ : ℤ}
    (h : t₁ = t₂) (α : PathLinAt R t₁) {x y : R.Obj} (p : Path R.Obj R.Hom x y t₂) :
    (α.castTarget h).eval p = α.eval (p.cast h.symm) := by
  subst h; rfl

private lemma coeq_fromFin_add {K : Type} [Field K] {R : AInfCat K} {N : ℕ}
    (iso : CoeqFinIso R N) (a b : Fin ((words N).length - 1) → K) :
    iso.fromFin (fun i => a i + b i) = (iso.fromFin a).add (iso.fromFin b) := by
  rw [← iso.fromFin_toFin ((iso.fromFin a).add (iso.fromFin b))]
  congr 1
  funext i
  rw [iso.toFin_add, iso.toFin_fromFin, iso.toFin_fromFin]

private lemma coeq_fromFin_smul {K : Type} [Field K] {R : AInfCat K} {N : ℕ}
    (iso : CoeqFinIso R N) (c : K) (a : Fin ((words N).length - 1) → K) :
    iso.fromFin (fun i => c * a i) = PathLinAt.smul c (iso.fromFin a) := by
  rw [← iso.fromFin_toFin (PathLinAt.smul c (iso.fromFin a))]
  congr 1
  funext i
  rw [iso.toFin_smul, iso.toFin_fromFin]

private lemma coeq_fromFin_zero {K : Type} [Field K] {R : AInfCat K} {N : ℕ}
    (iso : CoeqFinIso R N) {x y : R.Obj} (p : Path R.Obj R.Hom x y (-(N : ℤ))) :
    (iso.fromFin (fun _ => 0)).eval p = 0 := by
  have h := coeq_fromFin_smul iso 0 (fun _ => 0)
  have h0 : (fun _ : Fin ((words N).length - 1) => (0 : K) * 0) = fun _ => 0 := by
    funext _; exact zero_mul 0
  rw [h0] at h
  have he := congrArg (fun α : PathLinAt R (-(N : ℤ)) => α.eval p) h
  dsimp only [PathLinAt.smul] at he
  rw [zero_mul] at he
  exact he

private lemma coeq_linComb_eval {K : Type} [Field K] {R : AInfCat K} {N k : ℕ}
    (iso : CoeqFinIso R N) (u : Fin k → (Fin ((words N).length - 1) → K)) (c : Fin k → K)
    {x y : R.Obj} (p : Path R.Obj R.Hom x y (-(N : ℤ))) :
    (iso.fromFin (fun a => listSum ((List.finRange k).map fun i => c i * u i a))).eval p =
      listSum ((List.finRange k).map fun i => c i * (iso.fromFin (u i)).eval p) := by
  have haux : ∀ (l : List (Fin k)),
      (iso.fromFin (fun a => listSum (l.map fun i => c i * u i a))).eval p =
        listSum (l.map fun i => c i * (iso.fromFin (u i)).eval p) := by
    intro l
    induction l with
    | nil => exact coeq_fromFin_zero iso p
    | cons i l ih =>
      simp only [List.map_cons, listSum_cons]
      rw [coeq_fromFin_add, coeq_fromFin_smul]
      change c i * (iso.fromFin (u i)).eval p + _ = _
      rw [ih]
  exact haux (List.finRange k)

/-- Every $K$-linear functional on `R.Hom x0 x0 (1 - j)` vanishes for all `j ≤ 1`. -/
private lemma dual_vanish_le_one {K : Type} [Field K] {R : AInfCat K}
    {q : AInfFunctor (catB K) R} (hcoeq : IsCoequalizer (funF K) (funG K) R q)
    {j : ℤ} (hj : j ≤ 1) (φ : KLin K (R.Hom (q.obj ()) (q.obj ()) (1 - j)))
    (v0 : R.Hom (q.obj ()) (q.obj ()) (1 - j)) :
    φ.fn v0 = 0 := by
  let x0 := q.obj ()
  have huniq : ∀ x : R.Obj, x = x0 := fun x => coeq_obj_unique hcoeq x
  by_cases hj1 : j = 1
  · subst hj1
    have iso1 := coeqFinIso hcoeq 1 (by omega)
    let α : PathLinAt R (-1) := (tensorPathLin huniq [⟨1, φ⟩]).castTarget (by simp [listSumInt])
    have hto0 : iso1.toFin α = fun _ => 0 := by
      funext i
      exfalso
      have hw := words_len_1
      have hi := i.2
      omega
    have hα0 : α = iso1.fromFin (fun _ => 0) := by
      rw [← iso1.fromFin_toFin α, hto0]
    have he := congrArg (fun β : PathLinAt R (-1) => β.eval ((mkVPath [⟨1, v0⟩]).cast (by simp [listSumInt]))) hα0
    rw [coeq_fromFin_zero] at he
    dsimp only [α] at he
    rw [PathLinAt.castTarget_eval] at he
    dsimp only [tensorPathLin] at he
    rw [tensorEval_cast, tensorEval_cast, tensorEval_mkVPath_cons, dif_pos rfl] at he
    dsimp only [mkVPath, tensorEval] at he
    rw [mul_one] at he
    exact he
  · -- j ≤ 0: argue by contradiction using `dim(PathLinAt R (-2)) = 1`
    by_contra hne
    let φ' : KLin K (R.Hom x0 x0 (1 - j)) :=
      { fn := fun v => (φ.fn v0)⁻¹ * φ.fn v
        map_add := fun u v => by rw [φ.map_add, mul_add]
        map_smul := fun c u => by rw [φ.map_smul, ← mul_assoc, mul_comm _ c, mul_assoc] }
    have hφ'1 : φ'.fn v0 = 1 := inv_mul_cancel₀ hne
    have iso2 := coeqFinIso hcoeq 2 (by omega)
    let α2 : PathLinAt R (-2) := iso2.fromFin (fun _ => 1)
    have hα2_ne : ∃ p2 : Path R.Obj R.Hom x0 x0 (-2), α2.eval p2 ≠ 0 := by
      by_contra hall
      have hα2_0 : α2 = iso2.fromFin (fun _ => 0) := by
        apply PathLinAt.ext
        intro x y p
        rw [coeq_fromFin_zero]
        have hx := huniq x; have hy := huniq y
        subst hx; subst hy
        by_contra hne2
        exact hall ⟨p, hne2⟩
      have hto := congrArg (fun β => iso2.toFin β ⟨0, by rw [words_len_2]; omega⟩) hα2_0
      rw [iso2.toFin_fromFin, iso2.toFin_fromFin] at hto
      exact one_ne_zero hto
    rcases hα2_ne with ⟨p2, hp2⟩
    -- Build a second functional `β2 : PathLinAt R (-2)` with `β2.eval p2 = 0` and `∃ p2', β2.eval p2' ≠ 0`
    have hex_β2 : ∃ (β2 : PathLinAt R (-2)) (p2' : Path R.Obj R.Hom x0 x0 (-2)),
        β2.eval p2 = 0 ∧ β2.eval p2' ≠ 0 := by
      by_cases hj0 : j = 0
      · subst hj0
        let m := p2.length + 1
        let L0 : List (Σ k : ℤ, KLin K (R.Hom x0 x0 (1 - k))) := List.replicate m ⟨0, φ'⟩
        let B0 : List (Σ k : ℤ, R.Hom x0 x0 (1 - k)) := List.replicate m ⟨0, v0⟩
        have hrep0 : ∀ r : ℕ, listSumInt (List.replicate r (0 : ℤ)) = 0 := by
          intro r; induction r with | zero => rfl | succ r ih => simp [List.replicate, listSumInt, ih]
        have hsumL0 : listSumInt (L0.map Sigma.fst) = 0 := by
          dsimp only [L0]; rw [List.map_replicate]; exact hrep0 m
        have hsumB0 : listSumInt (B0.map Sigma.fst) = 0 := by
          dsimp only [B0]; rw [List.map_replicate]; exact hrep0 m
        have hevalB0 : tensorEval huniq L0 (mkVPath B0) = 1 := by
          have haux : ∀ r : ℕ, tensorEval huniq (List.replicate r (⟨0, φ'⟩ : Σ k : ℤ, KLin K (R.Hom x0 x0 (1 - k))))
              (mkVPath (List.replicate r (⟨0, v0⟩ : Σ k : ℤ, R.Hom x0 x0 (1 - k)))) = 1 := by
            intro r
            induction r with
            | zero => rfl
            | succ r ih =>
              simp only [List.replicate]
              rw [tensorEval_mkVPath_cons, dif_pos rfl, hφ'1, one_mul, ih]
          exact haux m
        let γ : PathLinAt R 0 := (tensorPathLin huniq L0).castTarget (by omega)
        let β2 : PathLinAt R (-2) := (splitPathLin huniq m γ α2).castTarget (by omega)
        let pB0 : Path R.Obj R.Hom x0 x0 0 := (mkVPath B0).cast (by omega)
        have hpB0_len : pB0.length = m := by
          simp [pB0, Path.length_cast, mkVPath_length, B0]
        refine ⟨β2, (pB0.append p2).cast (by omega), ?_, ?_⟩
        · dsimp only [β2]
          rw [PathLinAt.castTarget_eval]
          exact splitPathLin_eval_of_lt huniq m γ α2 _ (by simp [Path.length_cast, m])
        · dsimp only [β2]
          rw [PathLinAt.castTarget_eval, Path.cast_cast]
          have hlen_eq : m = pB0.length := hpB0_len.symm
          have hsp := splitPathLin_eval_append huniq γ α2 pB0 p2
          rw [← hlen_eq] at hsp
          change (splitPathLin huniq m γ α2).eval (pB0.append p2) ≠ 0
          rw [hsp]
          have hγ : γ.eval pB0 = 1 := by
            dsimp only [γ, pB0]
            rw [PathLinAt.castTarget_eval, Path.cast_cast]
            dsimp only [tensorPathLin]
            rw [tensorEval_cast]
            exact hevalB0
          rw [hγ, one_mul]
          exact hp2
      · -- j < 0: let k = (-j).toNat ≥ 1; combine 2 copies of v0 (weight 2j = -2k) with k copies of p2 (weight +2k)
        let k : ℕ := (-j).toNat
        have hk_pos : 1 ≤ k := by omega
        have hkj : (k : ℤ) = -j := by omega
        -- Build `p2Pow r : Path R.Obj R.Hom x0 x0 (-(2 * r))` and `α2Pow r : PathLinAt R (-(2 * r))`
        have hpow : ∀ r : ℕ, ∃ (αr : PathLinAt R (-(2 * (r : ℤ)))) (pr : Path R.Obj R.Hom x0 x0 (-(2 * (r : ℤ)))),
            pr.length = r * p2.length ∧ αr.eval pr ≠ 0 := by
          intro r
          induction r with
          | zero =>
            refine ⟨(tensorPathLin huniq []).castTarget (by simp [listSumInt]),
              (Path.nil x0).cast (by omega), by simp [Path.length_cast, Path.length], ?_⟩
            rw [PathLinAt.castTarget_eval]
            dsimp only [tensorPathLin]
            rw [tensorEval_cast, tensorEval_cast]
            exact one_ne_zero
          | succ r ih =>
            rcases ih with ⟨αr, pr, hpr_len, hαr⟩
            refine ⟨(splitPathLin huniq p2.length α2 αr).castTarget (by omega),
              (p2.append pr).cast (by omega),
              by simp [Path.length_cast, Path.length_append, hpr_len, Nat.succ_mul, Nat.add_comm], ?_⟩
            rw [PathLinAt.castTarget_eval, Path.cast_cast]
            change (splitPathLin huniq p2.length α2 αr).eval (p2.append pr) ≠ 0
            rw [splitPathLin_eval_append]
            exact mul_ne_zero hp2 hαr
        rcases hpow k with ⟨αk, pk, hpk_len, hαk⟩
        let L0 : List (Σ m : ℤ, KLin K (R.Hom x0 x0 (1 - m))) := [⟨j, φ'⟩, ⟨j, φ'⟩]
        let B0 : List (Σ m : ℤ, R.Hom x0 x0 (1 - m)) := [⟨j, v0⟩, ⟨j, v0⟩]
        have hsumL0 : -listSumInt (L0.map Sigma.fst) = 2 * (k : ℤ) := by
          simp [L0, listSumInt]; omega
        have hsumB0 : -listSumInt (B0.map Sigma.fst) = 2 * (k : ℤ) := by
          simp [B0, listSumInt]; omega
        have hevalB0 : tensorEval huniq L0 (mkVPath B0) = 1 := by
          dsimp only [L0, B0]
          rw [tensorEval_mkVPath_cons, dif_pos rfl, hφ'1, one_mul,
            tensorEval_mkVPath_cons, dif_pos rfl, hφ'1, one_mul]
          rfl
        let γ0 : PathLinAt R (2 * (k : ℤ)) := (tensorPathLin huniq L0).castTarget hsumL0
        let pB0 : Path R.Obj R.Hom x0 x0 (2 * (k : ℤ)) := (mkVPath B0).cast hsumB0
        have hpB0_len : pB0.length = 2 := by simp [pB0, Path.length_cast, mkVPath_length, B0]
        let γ : PathLinAt R 0 := (splitPathLin huniq 2 γ0 αk).castTarget (by omega)
        let pγ : Path R.Obj R.Hom x0 x0 0 := (pB0.append pk).cast (by omega)
        have hpγ_len : pγ.length = 2 + k * p2.length := by
          simp [pγ, Path.length_cast, Path.length_append, hpB0_len, hpk_len]
        have hγ_ne : γ.eval pγ ≠ 0 := by
          dsimp only [γ, pγ]
          rw [PathLinAt.castTarget_eval, Path.cast_cast]
          have h2 : (2 : ℕ) = pB0.length := hpB0_len.symm
          have hsp := splitPathLin_eval_append huniq γ0 αk pB0 pk
          rw [← h2] at hsp
          change (splitPathLin huniq 2 γ0 αk).eval (pB0.append pk) ≠ 0
          rw [hsp]
          have hγ0 : γ0.eval pB0 = 1 := by
            dsimp only [γ0, pB0]
            rw [PathLinAt.castTarget_eval, Path.cast_cast]
            dsimp only [tensorPathLin]
            rw [tensorEval_cast]
            exact hevalB0
          rw [hγ0, one_mul]
          exact hαk
        let β2 : PathLinAt R (-2) := (splitPathLin huniq (2 + k * p2.length) γ α2).castTarget (by omega)
        refine ⟨β2, (pγ.append p2).cast (by omega), ?_, ?_⟩
        · dsimp only [β2]
          rw [PathLinAt.castTarget_eval]
          have hlt : p2.length < 2 + k * p2.length := by
            have : p2.length ≤ k * p2.length := Nat.le_mul_of_pos_left p2.length hk_pos
            omega
          exact splitPathLin_eval_of_lt huniq _ γ α2 _ (by simp [Path.length_cast]; exact hlt)
        · dsimp only [β2]
          rw [PathLinAt.castTarget_eval, Path.cast_cast]
          have hlen_eq : 2 + k * p2.length = pγ.length := hpγ_len.symm
          have hsp := splitPathLin_eval_append huniq γ α2 pγ p2
          rw [← hlen_eq] at hsp
          change (splitPathLin huniq (2 + k * p2.length) γ α2).eval (pγ.append p2) ≠ 0
          rw [hsp]
          exact mul_ne_zero hγ_ne hp2
    rcases hex_β2 with ⟨β2, p2', hβ2_0, hβ2_ne⟩
    -- `α2` and `β2` are 2 linearly independent elements in `PathLinAt R (-2) ≃ K^1`, contradiction!
    let T : (Fin 2 → K) → (Fin ((words 2).length - 1) → K) := fun c =>
      iso2.toFin ((PathLinAt.smul (c 0) α2).add (PathLinAt.smul (c 1) β2))
    have hTadd : ∀ v w i, T (fun a => v a + w a) i = T v i + T w i := by
      intro v w i
      dsimp only [T]
      have hcomb : (PathLinAt.smul (v 0 + w 0) α2).add (PathLinAt.smul (v 1 + w 1) β2) =
          ((PathLinAt.smul (v 0) α2).add (PathLinAt.smul (v 1) β2)).add
          ((PathLinAt.smul (w 0) α2).add (PathLinAt.smul (w 1) β2)) := by
        apply PathLinAt.ext; intro x y p
        change (v 0 + w 0) * α2.eval p + (v 1 + w 1) * β2.eval p =
          (v 0 * α2.eval p + v 1 * β2.eval p) + (w 0 * α2.eval p + w 1 * β2.eval p)
        rw [add_mul, add_mul, add_assoc, ← add_assoc (w 0 * α2.eval p),
          add_comm (w 0 * α2.eval p) (v 1 * β2.eval p), add_assoc, ← add_assoc]
      rw [hcomb, iso2.toFin_add]
    have hTsmul : ∀ s v i, T (fun a => s * v a) i = s * T v i := by
      intro s v i
      dsimp only [T]
      have hcomb : (PathLinAt.smul (s * v 0) α2).add (PathLinAt.smul (s * v 1) β2) =
          PathLinAt.smul s ((PathLinAt.smul (v 0) α2).add (PathLinAt.smul (v 1) β2)) := by
        apply PathLinAt.ext; intro x y p
        change s * v 0 * α2.eval p + s * v 1 * β2.eval p =
          s * (v 0 * α2.eval p + v 1 * β2.eval p)
        rw [mul_add, mul_assoc, mul_assoc]
      rw [hcomb, iso2.toFin_smul]
    rcases no_inj_larger_fin (by rw [words_len_2]; omega : (words 2).length - 1 < 2) T hTadd hTsmul with
      ⟨c, ⟨i0, hi0⟩, hTc⟩
    have hcomb0 : (PathLinAt.smul (c 0) α2).add (PathLinAt.smul (c 1) β2) = iso2.fromFin (fun _ => 0) := by
      rw [← iso2.fromFin_toFin ((PathLinAt.smul (c 0) α2).add (PathLinAt.smul (c 1) β2))]
      congr 1; funext i; exact hTc i
    have he1 := congrArg (fun γ : PathLinAt R (-2) => γ.eval p2) hcomb0
    rw [coeq_fromFin_zero] at he1
    change c 0 * α2.eval p2 + c 1 * β2.eval p2 = 0 at he1
    rw [hβ2_0, mul_zero, add_zero] at he1
    have hc0 : c 0 = 0 := (mul_eq_zero.mp he1).resolve_right hp2
    have he2 := congrArg (fun γ : PathLinAt R (-2) => γ.eval p2') hcomb0
    rw [coeq_fromFin_zero] at he2
    change c 0 * α2.eval p2' + c 1 * β2.eval p2' = 0 at he2
    rw [hc0, zero_mul, zero_add] at he2
    have hc1 : c 1 = 0 := (mul_eq_zero.mp he2).resolve_right hβ2_ne
    have : i0 = 0 ∨ i0 = 1 := by omega
    rcases this with rfl | rfl
    · exact hi0 hc0
    · exact hi0 hc1

/-- Any `PathLinAt R target` vanishes on any path containing a morphism of degree `d ≥ 0`
(i.e. shifted degree `≥ -1`). -/
private lemma pathLinAt_eq_zero_of_slot_ge_zero {K : Type} [Field K] {R : AInfCat K}
    {q : AInfFunctor (catB K) R} (hcoeq : IsCoequalizer (funF K) (funG K) R q)
    {target : ℤ} (α : PathLinAt R target)
    {x y z u : R.Obj} {t₁ d t₂ : ℤ} (h : t₁ + (d - 1 + t₂) = target) (hd : 0 ≤ d)
    (p₁ : Path R.Obj R.Hom x y t₁) (f : R.Hom y z d) (p₂ : Path R.Obj R.Hom z u t₂) :
    α.eval ((p₁.append (Path.cons f p₂)).cast h) = 0 := by
  let x0 := q.obj ()
  have huniq : ∀ a : R.Obj, a = x0 := fun a => coeq_obj_unique hcoeq a
  have hy := huniq y
  have hz := huniq z
  subst hy; subst hz
  let j : ℤ := 1 - d
  have hj : j ≤ 1 := by omega
  have hdj : 1 - j = d := by omega
  let φ : KLin K (R.Hom x0 x0 (1 - j)) :=
    { fn := fun v => α.eval ((p₁.append (Path.cons (castHomObj rfl rfl hdj v) p₂)).cast h)
      map_add := fun u₁ u₂ => by rw [castHomObj_add, α.eval_add]
      map_smul := fun c u₁ => by rw [castHomObj_smul, α.eval_smul] }
  have h0 := dual_vanish_le_one hcoeq hj φ (castHomObj rfl rfl hdj.symm f)
  dsimp only [φ] at h0
  have hff : castHomObj rfl rfl hdj (castHomObj rfl rfl hdj.symm f) = f := by
    have haux : ∀ {d₁ d₂ : ℤ} (h1 : d₁ = d₂) (h2 : d₂ = d₁) (x : R.Hom x0 x0 d₂),
        castHomObj rfl rfl h1 (castHomObj rfl rfl h2 x) = x := by
      intro _ _ h1 _ _; subst h1; rfl
    exact haux hdj hdj.symm f
  rw [hff] at h0
  exact h0

/-- A path in `R` with all morphisms of degree `≤ -1` has shifted degree `≤ -2 * p.length`. -/
private lemma path_has_ge_zero_of_gt_neg_two_mul_len {K : Type} [Field K] {R : AInfCat K}
    {q : AInfFunctor (catB K) R} (hcoeq : IsCoequalizer (funF K) (funG K) R q)
    {target : ℤ} (α : PathLinAt R target) :
    ∀ {x y : R.Obj} {t : ℤ} (p : Path R.Obj R.Hom x y t)
      (h : t = target), -(2 * (p.length : ℤ)) < t →
      α.eval (p.cast h) = 0 := by
  -- Prove more generally for any prefix `p₀` and suffix `p`
  have hgen : ∀ {x y z : R.Obj} {t₀ t : ℤ}
      (p₀ : Path R.Obj R.Hom x y t₀) (p : Path R.Obj R.Hom y z t)
      (h : t₀ + t = target) (ht : -(2 * (p.length : ℤ)) < t),
      α.eval ((p₀.append p).cast h) = 0 := by
    intro x y z t₀ t p₀ p
    induction p generalizing x t₀ with
    | nil _ => intro _ ht; simp [Path.length] at ht
    | @cons y1 y2 z1 d1 t1 f rest ih =>
      intro h ht
      by_cases hd : 0 ≤ d1
      · exact pathLinAt_eq_zero_of_slot_ge_zero hcoeq α h hd p₀ f rest
      · have hd_le : d1 ≤ -1 := by omega
        have ht_rest : -(2 * (rest.length : ℤ)) < t1 := by
          simp [Path.length] at ht; omega
        have hstep := ih (p₀.append (Path.cons f (Path.nil y2))) (by omega) ht_rest
        have hassoc : (p₀.append (Path.cons f (Path.nil y2))).append rest =
            (p₀.append (Path.cons f rest)).cast (by omega) := by
          rw [path_append_assoc]
          have hnil : (Path.cons f (Path.nil y2)).append rest = (Path.cons f rest).cast (by omega) := by
            dsimp only [Path.append]; rw [Path.cast_cons, Path.cast_cast]
          rw [hnil, Path.cast_append_right, Path.cast_cast]
        rw [hassoc, Path.cast_cast] at hstep
        exact hstep
  intro x y t p h ht
  have h0 := hgen (Path.nil x) p (by omega) ht
  rw [Path.append_nil_left, Path.cast_cast] at h0
  exact h0

private def singleSlotKLin {K : Type} [Field K] {R : AInfCat K} {x0 : R.Obj}
    (N : ℕ) (α : PathLinAt R (-(N : ℤ))) : KLin K (R.Hom x0 x0 (1 - (N : ℤ))) where
  fn := fun v => α.eval ((mkVPath [⟨(N : ℤ), v⟩]).cast (by simp [listSumInt]))
  map_add := fun u v => by
    dsimp only [mkVPath]
    rw [Path.cast_cast, Path.cast_cast, Path.cast_cast]
    have ha := α.eval_add (by omega : 0 + ((1 - (N : ℤ) - 1) + 0) = -(N : ℤ)) (Path.nil x0) u v (Path.nil x0)
    rw [Path.append_nil_left, Path.append_nil_left, Path.append_nil_left,
      Path.cast_cast, Path.cast_cast, Path.cast_cast] at ha
    exact ha
  map_smul := fun c u => by
    dsimp only [mkVPath]
    rw [Path.cast_cast, Path.cast_cast]
    have hs := α.eval_smul (by omega : 0 + ((1 - (N : ℤ) - 1) + 0) = -(N : ℤ)) (Path.nil x0) c u (Path.nil x0)
    rw [Path.append_nil_left, Path.append_nil_left, Path.cast_cast, Path.cast_cast] at hs
    exact hs

private lemma coeq_eval_eq_zero_of_single_deg {K : Type} [Field K] {R : AInfCat K}
    {q : AInfFunctor (catB K) R} (hcoeq : IsCoequalizer (funF K) (funG K) R q)
    (N : ℕ) (hN2 : 2 ≤ N) (hN3 : N ≤ 3)
    (α : PathLinAt R (-(N : ℤ)))
    (h1 : ∀ v : R.Hom (q.obj ()) (q.obj ()) (1 - (N : ℤ)),
      α.eval ((mkVPath [⟨(N : ℤ), v⟩]).cast (by simp [listSumInt])) = 0) :
    α = (coeqFinIso hcoeq N (by omega)).fromFin (fun _ => 0) := by
  let x0 := q.obj ()
  have huniq : ∀ a : R.Obj, a = x0 := fun a => coeq_obj_unique hcoeq a
  apply PathLinAt.ext
  intro x y p
  rw [coeq_fromFin_zero]
  have haux : ∀ {x y : R.Obj} {t : ℤ} (ht : t = -(N : ℤ)) (p : Path R.Obj R.Hom x y t),
      α.eval (p.cast ht) = 0 := by
    intro x y t ht p
    match p, ht with
    | Path.nil _, ht => omega
    | Path.cons (d := d1) f (Path.nil _), ht =>
      have hx := huniq x; have hy := huniq y
      subst hx; subst hy
      have hd1 : d1 = 1 - (N : ℤ) := by omega
      subst hd1
      exact h1 f
    | Path.cons f (Path.cons f2 rest2), ht =>
      exact path_has_ge_zero_of_gt_neg_two_mul_len hcoeq α (Path.cons f (Path.cons f2 rest2)) ht
        (by simp [Path.length]; omega)
  exact haux rfl p

/-- Main theorem: the parallel pair `(funF K, funG K) : catA K ⇉ catB K` admits no coequalizer. -/
private lemma no_coequalizer {K : Type} [Field K] {R : AInfCat K}
    {q : AInfFunctor (catB K) R} (hcoeq : IsCoequalizer (funF K) (funG K) R q) : False := by
  let x0 := q.obj ()
  have huniq : ∀ a : R.Obj, a = x0 := fun a => coeq_obj_unique hcoeq a
  -- Step 1: N = 2 (dim = 1) => basis functional `φ2` and dual `x : V(2)` with `φ2(x) = 1`
  let iso2 := coeqFinIso hcoeq 2 (by omega)
  let α2 : PathLinAt R (-2) := iso2.fromFin (fun _ => 1)
  let φ2_raw : KLin K (R.Hom x0 x0 (1 - 2)) := singleSlotKLin 2 α2
  have hφ2_ne : ∃ x : R.Hom x0 x0 (1 - 2), φ2_raw.fn x ≠ 0 := by
    by_contra h
    have h0 : α2 = iso2.fromFin (fun _ => 0) :=
      coeq_eval_eq_zero_of_single_deg hcoeq 2 (by omega) (by omega) α2
        (fun v => by by_contra hne; exact h ⟨v, hne⟩)
    have hto := congrArg (fun β => iso2.toFin β ⟨0, by rw [words_len_2]; omega⟩) h0
    rw [iso2.toFin_fromFin, iso2.toFin_fromFin] at hto
    exact one_ne_zero hto
  rcases hφ2_ne with ⟨x, hx_ne⟩
  let φ2 : KLin K (R.Hom x0 x0 (1 - 2)) :=
    { fn := fun v => (φ2_raw.fn x)⁻¹ * φ2_raw.fn v
      map_add := fun u v => by rw [φ2_raw.map_add, mul_add]
      map_smul := fun c u => by rw [φ2_raw.map_smul, ← mul_assoc, mul_comm _ c, mul_assoc] }
  have hφ2x : φ2.fn x = 1 := inv_mul_cancel₀ hx_ne
  -- Every functional `ψ ∈ V(2)^*` satisfies `ψ(v) = ψ(x) * φ2(v)`
  have hV2_span : ∀ (ψ : KLin K (R.Hom x0 x0 (1 - 2))) (v : R.Hom x0 x0 (1 - 2)),
      ψ.fn v = ψ.fn x * φ2.fn v := by
    intro ψ v
    let β : PathLinAt R (-2) := (tensorPathLin huniq [⟨2, ψ⟩]).castTarget (by simp [listSumInt])
    let c0 : K := iso2.toFin β ⟨0, by rw [words_len_2]; omega⟩
    have hβ_eq : β = PathLinAt.smul c0 α2 := by
      rw [← iso2.fromFin_toFin β, ← coeq_fromFin_smul]
      congr 1; funext i
      have hi : i = ⟨0, by rw [words_len_2]; omega⟩ := Fin.ext (by have hw := words_len_2; have hi2 := i.2; omega)
      rw [hi, mul_one]
    have heval : ∀ u : R.Hom x0 x0 (1 - 2), ψ.fn u = c0 * φ2_raw.fn u := by
      intro u
      have he := congrArg (fun γ : PathLinAt R (-2) => γ.eval ((mkVPath [⟨2, u⟩]).cast (by simp [listSumInt]))) hβ_eq
      dsimp only [β, PathLinAt.smul] at he
      rw [PathLinAt.castTarget_eval] at he
      dsimp only [tensorPathLin] at he
      rw [tensorEval_cast, tensorEval_cast, tensorEval_mkVPath_cons, dif_pos rfl] at he
      dsimp only [mkVPath, tensorEval] at he
      rw [mul_one] at he
      exact he
    rw [heval v, heval x]
    dsimp only [φ2]
    rw [mul_assoc, ← mul_assoc (φ2_raw.fn x), mul_inv_cancel₀ hx_ne, one_mul]
  -- Step 2: N = 3 (dim = 2) => 2 linearly independent `φ3 : Fin 2 → V(3)^*` and dual `y : Fin 2 → V(3)`
  let iso3 := coeqFinIso hcoeq 3 (by omega)
  let e3 : Fin 2 → (Fin ((words 3).length - 1) → K) := fun i j => if j.1 = i.1 then 1 else 0
  let φ3 : Fin 2 → KLin K (R.Hom x0 x0 (1 - 3)) := fun i => singleSlotKLin 3 (iso3.fromFin (e3 i))
  have hφ3_li : ∀ c : Fin 2 → K,
      (∀ v : R.Hom x0 x0 (1 - 3), listSum ((List.finRange 2).map fun i => c i * (φ3 i).fn v) = 0) →
      ∀ i : Fin 2, c i = 0 := by
    intro c hc i
    let coeff : Fin ((words 3).length - 1) → K := fun a => listSum ((List.finRange 2).map fun k => c k * e3 k a)
    have hα0 : iso3.fromFin coeff = iso3.fromFin (fun _ => 0) :=
      coeq_eval_eq_zero_of_single_deg hcoeq 3 (by omega) (by omega) (iso3.fromFin coeff) (fun v => by
        rw [coeq_linComb_eval]; exact hc v)
    have hto := congrArg (fun β => iso3.toFin β ⟨i.1, by rw [words_len_3]; omega⟩) hα0
    rw [iso3.toFin_fromFin, iso3.toFin_fromFin] at hto
    dsimp only [coeff] at hto
    rw [listSum_finRange_single i _ (fun k hki => by
      have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
      simp [e3, hne])] at hto
    simp [e3] at hto
    exact hto
  rcases dual_basis_of_linIndep 2 φ3 hφ3_li with ⟨y, hy⟩
  -- Every functional `ψ ∈ V(3)^*` is spanned by `φ3 0, φ3 1`: `ψ(v) = ψ(y 0) * φ3 0 v + ψ(y 1) * φ3 1 v`
  have hV3_span : ∀ (ψ : KLin K (R.Hom x0 x0 (1 - 3))) (v : R.Hom x0 x0 (1 - 3)),
      ψ.fn v = ψ.fn (y 0) * (φ3 0).fn v + ψ.fn (y 1) * (φ3 1).fn v := by
    intro ψ v
    let β : PathLinAt R (-3) := (tensorPathLin huniq [⟨3, ψ⟩]).castTarget (by simp [listSumInt])
    let c0 : K := iso3.toFin β ⟨0, by rw [words_len_3]; omega⟩
    let c1 : K := iso3.toFin β ⟨1, by rw [words_len_3]; omega⟩
    have hβ_eq : β = (PathLinAt.smul c0 (iso3.fromFin (e3 0))).add (PathLinAt.smul c1 (iso3.fromFin (e3 1))) := by
      rw [← iso3.fromFin_toFin β, ← coeq_fromFin_smul, ← coeq_fromFin_smul, ← coeq_fromFin_add]
      congr 1; funext j
      have hj : j.1 = 0 ∨ j.1 = 1 := by have hw := words_len_3; have hj2 := j.2; omega
      rcases hj with h0 | h1
      · have hj0 : j = ⟨0, by rw [words_len_3]; omega⟩ := Fin.ext h0
        rw [hj0]; simp [e3, c0]
      · have hj1 : j = ⟨1, by rw [words_len_3]; omega⟩ := Fin.ext h1
        rw [hj1]; simp [e3, c1]
    have heval : ∀ u : R.Hom x0 x0 (1 - 3), ψ.fn u = c0 * (φ3 0).fn u + c1 * (φ3 1).fn u := by
      intro u
      have he := congrArg (fun γ : PathLinAt R (-3) => γ.eval ((mkVPath [⟨3, u⟩]).cast (by simp [listSumInt]))) hβ_eq
      dsimp only [β, PathLinAt.add, PathLinAt.smul] at he
      rw [PathLinAt.castTarget_eval] at he
      dsimp only [tensorPathLin] at he
      rw [tensorEval_cast, tensorEval_cast, tensorEval_mkVPath_cons, dif_pos rfl] at he
      dsimp only [mkVPath, tensorEval] at he
      rw [mul_one] at he
      exact he
    have hc0 : ψ.fn (y 0) = c0 := by
      rw [heval (y 0), hy 0 0, hy 1 0]; simp
    have hc1 : ψ.fn (y 1) = c1 := by
      rw [heval (y 1), hy 0 1, hy 1 1]; simp
    rw [heval v, hc0, hc1]
  -- Step 3: N = 4 (dim = 4) => kernel of `α ↦ α([x, x])` gives 3 linearly independent `φ4 : Fin 3 → V(4)^*`
  let iso4 := coeqFinIso hcoeq 4 (by omega)
  let pxx : Path R.Obj R.Hom x0 x0 (-4) := (mkVPath [⟨2, x⟩, ⟨2, x⟩]).cast (by simp [listSumInt])
  let M4 : (Fin ((words 4).length - 1) → K) → (Fin 1 → K) := fun c _ => (iso4.fromFin c).eval pxx
  have hM4add : ∀ v w i, M4 (fun a => v a + w a) i = M4 v i + M4 w i := fun v w _ => by
    dsimp only [M4]; rw [coeq_fromFin_add]; rfl
  have hM4smul : ∀ s v i, M4 (fun a => s * v a) i = s * M4 v i := fun s v _ => by
    dsimp only [M4]; rw [coeq_fromFin_smul]; rfl
  rcases exists_linIndep_in_ker M4 hM4add hM4smul 3 (by rw [words_len_4]; omega) with ⟨u4, hu4ker, hu4li⟩
  let φ4 : Fin 3 → KLin K (R.Hom x0 x0 (1 - 4)) := fun i => singleSlotKLin 4 (iso4.fromFin (u4 i))
  have hφ4_li : ∀ c : Fin 3 → K,
      (∀ v : R.Hom x0 x0 (1 - 4), listSum ((List.finRange 3).map fun i => c i * (φ4 i).fn v) = 0) →
      ∀ i : Fin 3, c i = 0 := by
    intro c hc
    apply hu4li c
    let coeff : Fin ((words 4).length - 1) → K := fun a => listSum ((List.finRange 3).map fun k => c k * u4 k a)
    let α := iso4.fromFin coeff
    have hα_xx : α.eval pxx = 0 := by
      dsimp only [α, coeff]
      rw [coeq_linComb_eval]
      dsimp only [M4] at hu4ker
      exact listSum_eq_zero_of_forall (fun i _ => by rw [hu4ker i 0, mul_zero])
    have hα0 : α = iso4.fromFin (fun _ => 0) := by
      apply PathLinAt.ext
      intro a b p
      rw [coeq_fromFin_zero]
      have haux4 : ∀ {a b : R.Obj} {t : ℤ} (ht : t = -4) (p : Path R.Obj R.Hom a b t),
          α.eval (p.cast ht) = 0 := by
        intro a b t ht p
        match p, ht with
        | Path.nil _, ht => omega
        | Path.cons (d := d1) f1 (Path.nil _), ht =>
          have ha := huniq a; have hb := huniq b
          subst ha; subst hb
          have hd1 : d1 = 1 - 4 := by omega
          subst hd1
          dsimp only [α, coeff]
          rw [coeq_linComb_eval]
          exact hc f1
        | Path.cons (y := b1) (d := d1) f1 (Path.cons (d := d2) f2 (Path.nil _)), ht =>
              by_cases hd1 : 0 ≤ d1
              · have h0 := pathLinAt_eq_zero_of_slot_ge_zero hcoeq α (by omega) hd1 (Path.nil a) f1 (Path.cons f2 (Path.nil b))
                rw [Path.append_nil_left, Path.cast_cast] at h0
                exact h0
              · by_cases hd2 : 0 ≤ d2
                · have h0 := pathLinAt_eq_zero_of_slot_ge_zero hcoeq α (by omega) hd2
                    (Path.cons f1 (Path.nil b1)) f2 (Path.nil b)
                  have heq : (Path.cons f1 (Path.nil b1)).append (Path.cons f2 (Path.nil b)) =
                      (Path.cons f1 (Path.cons f2 (Path.nil b))).cast (by omega) := by
                    dsimp only [Path.append]; rw [Path.cast_cons, Path.cast_cast]
                  rw [heq, Path.cast_cast] at h0
                  exact h0
                · have hd1_eq : d1 = 1 - 2 := by omega
                  have hd2_eq : d2 = 1 - 2 := by omega
                  have ha := huniq a; have hb1 := huniq b1; have hb := huniq b
                  subst ha; subst hb1; subst hb; subst hd1_eq; subst hd2_eq
                  let ψ1 : KLin K (R.Hom x0 x0 (1 - 2)) :=
                    { fn := fun v => α.eval (Path.cons v (Path.cons f2 (Path.nil x0)))
                      map_add := fun u₁ u₂ => by
                        have ha := α.eval_add (by omega : 0 + ((1 - 2 - 1) + (1 - 2 - 1 + 0)) = -4)
                          (Path.nil x0) u₁ u₂ (Path.cons f2 (Path.nil x0))
                        rw [Path.append_nil_left, Path.append_nil_left, Path.append_nil_left,
                          Path.cast_cast, Path.cast_cast, Path.cast_cast] at ha
                        exact ha
                      map_smul := fun s u₁ => by
                        have hs := α.eval_smul (by omega : 0 + ((1 - 2 - 1) + (1 - 2 - 1 + 0)) = -4)
                          (Path.nil x0) s u₁ (Path.cons f2 (Path.nil x0))
                        rw [Path.append_nil_left, Path.append_nil_left, Path.cast_cast, Path.cast_cast] at hs
                        exact hs }
                  change ψ1.fn f1 = 0
                  rw [hV2_span ψ1 f1]
                  let ψ2 : KLin K (R.Hom x0 x0 (1 - 2)) :=
                    { fn := fun v => α.eval (Path.cons x (Path.cons v (Path.nil x0)))
                      map_add := fun u₁ u₂ =>
                        α.eval_add (by omega : (1 - 2 - 1 + 0) + ((1 - 2 - 1) + 0) = -4)
                          (Path.cons x (Path.nil x0)) u₁ u₂ (Path.nil x0)
                      map_smul := fun s u₁ =>
                        α.eval_smul (by omega : (1 - 2 - 1 + 0) + ((1 - 2 - 1) + 0) = -4)
                          (Path.cons x (Path.nil x0)) s u₁ (Path.nil x0) }
                  change ψ2.fn f2 * φ2.fn f1 = 0
                  rw [hV2_span ψ2 f2]
                  have hψ2x : ψ2.fn x = 0 := hα_xx
                  rw [hψ2x, zero_mul, zero_mul]
        | Path.cons f1 (Path.cons f2 (Path.cons f3 rest3)), ht =>
          exact path_has_ge_zero_of_gt_neg_two_mul_len hcoeq α _ ht
            (by simp [Path.length]; omega)
      exact haux4 rfl p
    intro a
    have hto := congrArg (fun β => iso4.toFin β a) hα0
    rw [iso4.toFin_fromFin, iso4.toFin_fromFin] at hto
    exact hto
  rcases dual_basis_of_linIndep 3 φ4 hφ4_li with ⟨e, he⟩
  -- Step 4: N = 5 (dim = 7) => kernel of 4 evaluations on `(2,3)` and `(3,2)` gives 3 linearly independent `φ5 : Fin 3 → V(5)^*`
  let iso5 := coeqFinIso hcoeq 5 (by omega)
  let p23 : Fin 4 → Path R.Obj R.Hom x0 x0 (-5) := fun j =>
    match j with
    | ⟨0, _⟩ => (mkVPath [⟨2, x⟩, ⟨3, y 0⟩]).cast (by simp [listSumInt])
    | ⟨1, _⟩ => (mkVPath [⟨2, x⟩, ⟨3, y 1⟩]).cast (by simp [listSumInt])
    | ⟨2, _⟩ => (mkVPath [⟨3, y 0⟩, ⟨2, x⟩]).cast (by simp [listSumInt])
    | ⟨3, _⟩ => (mkVPath [⟨3, y 1⟩, ⟨2, x⟩]).cast (by simp [listSumInt])
  let M5 : (Fin ((words 5).length - 1) → K) → (Fin 4 → K) := fun c j => (iso5.fromFin c).eval (p23 j)
  have hM5add : ∀ v w j, M5 (fun a => v a + w a) j = M5 v j + M5 w j := fun v w j => by
    dsimp only [M5]; rw [coeq_fromFin_add]; rfl
  have hM5smul : ∀ s v j, M5 (fun a => s * v a) j = s * M5 v j := fun s v j => by
    dsimp only [M5]; rw [coeq_fromFin_smul]; rfl
  rcases exists_linIndep_in_ker M5 hM5add hM5smul 3 (by rw [words_len_5]; omega) with ⟨u5, hu5ker, hu5li⟩
  let φ5 : Fin 3 → KLin K (R.Hom x0 x0 (1 - 5)) := fun i => singleSlotKLin 5 (iso5.fromFin (u5 i))
  have hφ5_li : ∀ c : Fin 3 → K,
      (∀ v : R.Hom x0 x0 (1 - 5), listSum ((List.finRange 3).map fun i => c i * (φ5 i).fn v) = 0) →
      ∀ i : Fin 3, c i = 0 := by
    intro c hc
    apply hu5li c
    let coeff : Fin ((words 5).length - 1) → K := fun a => listSum ((List.finRange 3).map fun k => c k * u5 k a)
    let α := iso5.fromFin coeff
    have hα_p23 : ∀ j : Fin 4, α.eval (p23 j) = 0 := fun j => by
      dsimp only [α, coeff]
      rw [coeq_linComb_eval]
      dsimp only [M5] at hu5ker
      exact listSum_eq_zero_of_forall (fun i _ => by rw [hu5ker i j, mul_zero])
    have hα0 : α = iso5.fromFin (fun _ => 0) := by
      apply PathLinAt.ext
      intro a b p
      rw [coeq_fromFin_zero]
      have haux5 : ∀ {a b : R.Obj} {t : ℤ} (ht : t = -5) (p : Path R.Obj R.Hom a b t),
          α.eval (p.cast ht) = 0 := by
        intro a b t ht p
        match p, ht with
        | Path.nil _, ht => omega
        | Path.cons (d := d1) f1 (Path.nil _), ht =>
          have ha := huniq a; have hb := huniq b
          subst ha; subst hb
          have hd1 : d1 = 1 - 5 := by omega
          subst hd1
          dsimp only [α, coeff]
          rw [coeq_linComb_eval]
          exact hc f1
        | Path.cons (y := b1) (d := d1) f1 (Path.cons (d := d2) f2 (Path.nil _)), ht =>
              by_cases hd1 : 0 ≤ d1
              · have h0 := pathLinAt_eq_zero_of_slot_ge_zero hcoeq α (by omega) hd1 (Path.nil a) f1 (Path.cons f2 (Path.nil b))
                rw [Path.append_nil_left, Path.cast_cast] at h0
                exact h0
              · by_cases hd2 : 0 ≤ d2
                · have h0 := pathLinAt_eq_zero_of_slot_ge_zero hcoeq α (by omega) hd2
                    (Path.cons f1 (Path.nil b1)) f2 (Path.nil b)
                  have heq : (Path.cons f1 (Path.nil b1)).append (Path.cons f2 (Path.nil b)) =
                      (Path.cons f1 (Path.cons f2 (Path.nil b))).cast (by omega) := by
                    dsimp only [Path.append]; rw [Path.cast_cons, Path.cast_cast]
                  rw [heq, Path.cast_cast] at h0
                  exact h0
                · have ha := huniq a; have hb1 := huniq b1; have hb := huniq b
                  subst ha; subst hb1; subst hb
                  have hd_cases : (d1 = 1 - 2 ∧ d2 = 1 - 3) ∨ (d1 = 1 - 3 ∧ d2 = 1 - 2) := by omega
                  rcases hd_cases with ⟨hd1_eq, hd2_eq⟩ | ⟨hd1_eq, hd2_eq⟩
                  · subst hd1_eq; subst hd2_eq
                    let ψ1 : KLin K (R.Hom x0 x0 (1 - 2)) :=
                      { fn := fun v => α.eval (Path.cons v (Path.cons f2 (Path.nil x0)))
                        map_add := fun u₁ u₂ => by
                          have ha := α.eval_add (by omega : 0 + ((1 - 2 - 1) + (1 - 3 - 1 + 0)) = -5)
                            (Path.nil x0) u₁ u₂ (Path.cons f2 (Path.nil x0))
                          rw [Path.append_nil_left, Path.append_nil_left, Path.append_nil_left,
                            Path.cast_cast, Path.cast_cast, Path.cast_cast] at ha
                          exact ha
                        map_smul := fun s u₁ => by
                          have hs := α.eval_smul (by omega : 0 + ((1 - 2 - 1) + (1 - 3 - 1 + 0)) = -5)
                            (Path.nil x0) s u₁ (Path.cons f2 (Path.nil x0))
                          rw [Path.append_nil_left, Path.append_nil_left, Path.cast_cast, Path.cast_cast] at hs
                          exact hs }
                    change ψ1.fn f1 = 0
                    rw [hV2_span ψ1 f1]
                    let ψ2 : KLin K (R.Hom x0 x0 (1 - 3)) :=
                      { fn := fun v => α.eval (Path.cons x (Path.cons v (Path.nil x0)))
                        map_add := fun u₁ u₂ =>
                          α.eval_add (by omega : (1 - 2 - 1 + 0) + ((1 - 3 - 1) + 0) = -5)
                            (Path.cons x (Path.nil x0)) u₁ u₂ (Path.nil x0)
                        map_smul := fun s u₁ =>
                          α.eval_smul (by omega : (1 - 2 - 1 + 0) + ((1 - 3 - 1) + 0) = -5)
                            (Path.cons x (Path.nil x0)) s u₁ (Path.nil x0) }
                    change ψ2.fn f2 * φ2.fn f1 = 0
                    rw [hV3_span ψ2 f2]
                    have h0 : ψ2.fn (y 0) = 0 := hα_p23 ⟨0, by omega⟩
                    have h1 : ψ2.fn (y 1) = 0 := hα_p23 ⟨1, by omega⟩
                    rw [h0, h1, zero_mul, zero_mul, add_zero, zero_mul]
                  · subst hd1_eq; subst hd2_eq
                    let ψ1 : KLin K (R.Hom x0 x0 (1 - 3)) :=
                      { fn := fun v => α.eval (Path.cons v (Path.cons f2 (Path.nil x0)))
                        map_add := fun u₁ u₂ => by
                          have ha := α.eval_add (by omega : 0 + ((1 - 3 - 1) + (1 - 2 - 1 + 0)) = -5)
                            (Path.nil x0) u₁ u₂ (Path.cons f2 (Path.nil x0))
                          rw [Path.append_nil_left, Path.append_nil_left, Path.append_nil_left,
                            Path.cast_cast, Path.cast_cast, Path.cast_cast] at ha
                          exact ha
                        map_smul := fun s u₁ => by
                          have hs := α.eval_smul (by omega : 0 + ((1 - 3 - 1) + (1 - 2 - 1 + 0)) = -5)
                            (Path.nil x0) s u₁ (Path.cons f2 (Path.nil x0))
                          rw [Path.append_nil_left, Path.append_nil_left, Path.cast_cast, Path.cast_cast] at hs
                          exact hs }
                    change ψ1.fn f1 = 0
                    rw [hV3_span ψ1 f1]
                    have hsub : ∀ i : Fin 2, ψ1.fn (y i) = 0 := fun i => by
                      let ψ2 : KLin K (R.Hom x0 x0 (1 - 2)) :=
                        { fn := fun v => α.eval (Path.cons (y i) (Path.cons v (Path.nil x0)))
                          map_add := fun u₁ u₂ =>
                            α.eval_add (by omega : (1 - 3 - 1 + 0) + ((1 - 2 - 1) + 0) = -5)
                              (Path.cons (y i) (Path.nil x0)) u₁ u₂ (Path.nil x0)
                          map_smul := fun s u₁ =>
                            α.eval_smul (by omega : (1 - 3 - 1 + 0) + ((1 - 2 - 1) + 0) = -5)
                              (Path.cons (y i) (Path.nil x0)) s u₁ (Path.nil x0) }
                      change ψ2.fn f2 = 0
                      rw [hV2_span ψ2 f2]
                      have hx0 : ψ2.fn x = 0 := by
                        have hi2 : i = 0 ∨ i = 1 := by omega
                        rcases hi2 with rfl | rfl
                        · exact hα_p23 ⟨2, by omega⟩
                        · exact hα_p23 ⟨3, by omega⟩
                      rw [hx0, zero_mul]
                    rw [hsub 0, hsub 1, zero_mul, zero_mul, add_zero]
        | Path.cons f1 (Path.cons f2 (Path.cons f3 rest3)), ht =>
          exact path_has_ge_zero_of_gt_neg_two_mul_len hcoeq α _ ht
            (by simp [Path.length]; omega)
      exact haux5 rfl p
    intro a
    have hto := congrArg (fun β => iso5.toFin β a) hα0
    rw [iso5.toFin_fromFin, iso5.toFin_fromFin] at hto
    exact hto
  rcases dual_basis_of_linIndep 3 φ5 hφ5_li with ⟨w, hw⟩
  -- Step 5: N = 7 (dim = 20) vs 24 explicitly dualized tensor functionals!
  let iso7 := coeqFinIso hcoeq 7 (by omega)
  let L7 : Fin 24 → List (Σ j : ℤ, KLin K (R.Hom x0 x0 (1 - j))) := fun k =>
    if h0 : k.1 < 3 then [⟨2, φ2⟩, ⟨5, φ5 ⟨k.1, h0⟩⟩]
    else if h1 : k.1 < 6 then [⟨5, φ5 ⟨k.1 - 3, by omega⟩⟩, ⟨2, φ2⟩]
    else if h2 : k.1 < 12 then [⟨3, φ3 ⟨(k.1 - 6) / 3, by omega⟩⟩, ⟨4, φ4 ⟨(k.1 - 6) % 3, by omega⟩⟩]
    else if h3 : k.1 < 18 then [⟨4, φ4 ⟨(k.1 - 12) / 2, by omega⟩⟩, ⟨3, φ3 ⟨(k.1 - 12) % 2, by omega⟩⟩]
    else if h4 : k.1 < 20 then [⟨2, φ2⟩, ⟨2, φ2⟩, ⟨3, φ3 ⟨k.1 - 18, by omega⟩⟩]
    else if h5 : k.1 < 22 then [⟨2, φ2⟩, ⟨3, φ3 ⟨k.1 - 20, by omega⟩⟩, ⟨2, φ2⟩]
    else [⟨3, φ3 ⟨k.1 - 22, by omega⟩⟩, ⟨2, φ2⟩, ⟨2, φ2⟩]
  let B7 : Fin 24 → List (Σ j : ℤ, R.Hom x0 x0 (1 - j)) := fun k =>
    if h0 : k.1 < 3 then [⟨2, x⟩, ⟨5, w ⟨k.1, h0⟩⟩]
    else if h1 : k.1 < 6 then [⟨5, w ⟨k.1 - 3, by omega⟩⟩, ⟨2, x⟩]
    else if h2 : k.1 < 12 then [⟨3, y ⟨(k.1 - 6) / 3, by omega⟩⟩, ⟨4, e ⟨(k.1 - 6) % 3, by omega⟩⟩]
    else if h3 : k.1 < 18 then [⟨4, e ⟨(k.1 - 12) / 2, by omega⟩⟩, ⟨3, y ⟨(k.1 - 12) % 2, by omega⟩⟩]
    else if h4 : k.1 < 20 then [⟨2, x⟩, ⟨2, x⟩, ⟨3, y ⟨k.1 - 18, by omega⟩⟩]
    else if h5 : k.1 < 22 then [⟨2, x⟩, ⟨3, y ⟨k.1 - 20, by omega⟩⟩, ⟨2, x⟩]
    else [⟨3, y ⟨k.1 - 22, by omega⟩⟩, ⟨2, x⟩, ⟨2, x⟩]
  let blockDeg : Fin 24 → List ℤ := fun k =>
    if k.1 < 3 then [2, 5]
    else if k.1 < 6 then [5, 2]
    else if k.1 < 12 then [3, 4]
    else if k.1 < 18 then [4, 3]
    else if k.1 < 20 then [2, 2, 3]
    else if k.1 < 22 then [2, 3, 2]
    else [3, 2, 2]
  have hdegL : ∀ k : Fin 24, (L7 k).map Sigma.fst = blockDeg k := fun k => by
    dsimp only [L7, blockDeg]
    by_cases h0 : k.1 < 3
    · simp [h0]
    · by_cases h1 : k.1 < 6
      · simp [h0, h1]
      · by_cases h2 : k.1 < 12
        · simp [h0, h1, h2]
        · by_cases h3 : k.1 < 18
          · simp [h0, h1, h2, h3]
          · by_cases h4 : k.1 < 20
            · simp [h0, h1, h2, h3, h4]
            · by_cases h5 : k.1 < 22
              · simp [h0, h1, h2, h3, h4, h5]
              · simp [h0, h1, h2, h3, h4, h5]
  have hdegB : ∀ k : Fin 24, (B7 k).map Sigma.fst = blockDeg k := fun k => by
    dsimp only [B7, blockDeg]
    by_cases h0 : k.1 < 3
    · simp [h0]
    · by_cases h1 : k.1 < 6
      · simp [h0, h1]
      · by_cases h2 : k.1 < 12
        · simp [h0, h1, h2]
        · by_cases h3 : k.1 < 18
          · simp [h0, h1, h2, h3]
          · by_cases h4 : k.1 < 20
            · simp [h0, h1, h2, h3, h4]
            · by_cases h5 : k.1 < 22
              · simp [h0, h1, h2, h3, h4, h5]
              · simp [h0, h1, h2, h3, h4, h5]
  have hsumBlock : ∀ k : Fin 24, -listSumInt (blockDeg k) = -7 := fun k => by
    dsimp only [blockDeg]
    by_cases h0 : k.1 < 3
    · simp [h0, listSumInt]
    · by_cases h1 : k.1 < 6
      · simp [h0, h1, listSumInt]
      · by_cases h2 : k.1 < 12
        · simp [h0, h1, h2, listSumInt]
        · by_cases h3 : k.1 < 18
          · simp [h0, h1, h2, h3, listSumInt]
          · by_cases h4 : k.1 < 20
            · simp [h0, h1, h2, h3, h4, listSumInt]
            · by_cases h5 : k.1 < 22
              · simp [h0, h1, h2, h3, h4, h5, listSumInt]
              · simp [h0, h1, h2, h3, h4, h5, listSumInt]
  have hsumL7 : ∀ k : Fin 24, -listSumInt ((L7 k).map Sigma.fst) = -7 := fun k => by
    rw [hdegL]; exact hsumBlock k
  have hsumB7 : ∀ k : Fin 24, -listSumInt ((B7 k).map Sigma.fst) = -7 := fun k => by
    rw [hdegB]; exact hsumBlock k
  let α7 : Fin 24 → PathLinAt R (-7) := fun k => (tensorPathLin huniq (L7 k)).castTarget (hsumL7 k)
  let p7 : Fin 24 → Path R.Obj R.Hom x0 x0 (-7) := fun k => (mkVPath (B7 k)).cast (hsumB7 k)
  have hpair_eval : ∀ (a₁ a₂ : ℤ)
      (f₁ : KLin K (R.Hom x0 x0 (1 - a₁))) (f₂ : KLin K (R.Hom x0 x0 (1 - a₂)))
      (v₁ : R.Hom x0 x0 (1 - a₁)) (v₂ : R.Hom x0 x0 (1 - a₂)),
      tensorEval huniq [⟨a₁, f₁⟩, ⟨a₂, f₂⟩] (mkVPath [⟨a₁, v₁⟩, ⟨a₂, v₂⟩]) =
        f₁.fn v₁ * f₂.fn v₂ := by
    intro a₁ a₂ f₁ f₂ v₁ v₂
    rw [tensorEval_mkVPath_cons, dif_pos rfl, tensorEval_mkVPath_cons, dif_pos rfl]
    dsimp [mkVPath, tensorEval]
    rw [mul_one]
  have htriple_eval : ∀ (a₁ a₂ a₃ : ℤ)
      (f₁ : KLin K (R.Hom x0 x0 (1 - a₁))) (f₂ : KLin K (R.Hom x0 x0 (1 - a₂))) (f₃ : KLin K (R.Hom x0 x0 (1 - a₃)))
      (v₁ : R.Hom x0 x0 (1 - a₁)) (v₂ : R.Hom x0 x0 (1 - a₂)) (v₃ : R.Hom x0 x0 (1 - a₃)),
      tensorEval huniq [⟨a₁, f₁⟩, ⟨a₂, f₂⟩, ⟨a₃, f₃⟩] (mkVPath [⟨a₁, v₁⟩, ⟨a₂, v₂⟩, ⟨a₃, v₃⟩]) =
        f₁.fn v₁ * (f₂.fn v₂ * f₃.fn v₃) := by
    intro a₁ a₂ a₃ f₁ f₂ f₃ v₁ v₂ v₃
    rw [tensorEval_mkVPath_cons, dif_pos rfl, tensorEval_mkVPath_cons, dif_pos rfl,
      tensorEval_mkVPath_cons, dif_pos rfl]
    dsimp [mkVPath, tensorEval]
    rw [mul_one]
  have hdiff : ∀ (L : List (Σ m : ℤ, KLin K (R.Hom x0 x0 (1 - m))))
      (B : List (Σ m : ℤ, R.Hom x0 x0 (1 - m))),
      L.map Sigma.fst ≠ B.map Sigma.fst → tensorEval huniq L (mkVPath B) = 0 := by
    intro L
    induction L with
    | nil =>
      intro B hne
      cases B with
      | nil => exact absurd rfl hne
      | cons hB B' => exact tensorEval_mkVPath_nil_cons huniq hB B'
    | cons hL L' ih =>
      rcases hL with ⟨m₁, f₁⟩
      intro B hne
      cases B with
      | nil => rfl
      | cons hB B' =>
        rcases hB with ⟨m₂, v₂⟩
        rw [tensorEval_mkVPath_cons]
        by_cases hm : m₂ = m₁
        · rw [dif_pos hm, ih B' (fun heq => hne (by simp [hm, heq])), mul_zero]
        · rw [dif_neg hm]
  have hsame_block : ∀ a b : Fin 24, blockDeg a = blockDeg b →
      (a.1 < 3 ∧ b.1 < 3) ∨ (3 ≤ a.1 ∧ a.1 < 6 ∧ 3 ≤ b.1 ∧ b.1 < 6) ∨
      (6 ≤ a.1 ∧ a.1 < 12 ∧ 6 ≤ b.1 ∧ b.1 < 12) ∨ (12 ≤ a.1 ∧ a.1 < 18 ∧ 12 ≤ b.1 ∧ b.1 < 18) ∨
      (18 ≤ a.1 ∧ a.1 < 20 ∧ 18 ≤ b.1 ∧ b.1 < 20) ∨ (20 ≤ a.1 ∧ a.1 < 22 ∧ 20 ≤ b.1 ∧ b.1 < 22) ∨
      (22 ≤ a.1 ∧ 22 ≤ b.1) := by decide
  have hdual7 : ∀ i j : Fin 24, (α7 i).eval (p7 j) = if i = j then 1 else 0 := by
    intro i j
    dsimp only [α7, p7]
    rw [PathLinAt.castTarget_eval]
    dsimp only [tensorPathLin]
    rw [tensorEval_cast, tensorEval_cast]
    by_cases hdeg : blockDeg i = blockDeg j
    · rcases hsame_block i j hdeg with
        ⟨hi0, hj0⟩ | ⟨hi0, hi1, hj0, hj1⟩ | ⟨hi0, hi1, hj0, hj1⟩ | ⟨hi0, hi1, hj0, hj1⟩ |
        ⟨hi0, hi1, hj0, hj1⟩ | ⟨hi0, hi1, hj0, hj1⟩ | ⟨hi0, hj0⟩
      · have hLi : L7 i = [⟨2, φ2⟩, ⟨5, φ5 ⟨i.1, hi0⟩⟩] := dif_pos hi0
        have hBj : B7 j = [⟨2, x⟩, ⟨5, w ⟨j.1, hj0⟩⟩] := dif_pos hj0
        rw [hLi, hBj, hpair_eval, hφ2x, one_mul, hw]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.1, hi0⟩ : Fin 3) ≠ ⟨j.1, hj0⟩ := fun h => hij (Fin.ext (congrArg (fun x : Fin 3 => x.1) h))
          rw [if_neg hne, if_neg hij]
      · have hLi : L7 i = [⟨5, φ5 ⟨i.1 - 3, by omega⟩⟩, ⟨2, φ2⟩] := by
          dsimp only [L7]; rw [dif_neg (by omega), dif_pos hi1]
        have hBj : B7 j = [⟨5, w ⟨j.1 - 3, by omega⟩⟩, ⟨2, x⟩] := by
          dsimp only [B7]; rw [dif_neg (by omega), dif_pos hj1]
        rw [hLi, hBj, hpair_eval, hφ2x, mul_one, hw]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.1 - 3, by omega⟩ : Fin 3) ≠ ⟨j.1 - 3, by omega⟩ := by
            intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega
          rw [if_neg hne, if_neg hij]
      · have hLi : L7 i = [⟨3, φ3 ⟨(i.1 - 6) / 3, by omega⟩⟩, ⟨4, φ4 ⟨(i.1 - 6) % 3, by omega⟩⟩] := by
          dsimp only [L7]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos hi1]
        have hBj : B7 j = [⟨3, y ⟨(j.1 - 6) / 3, by omega⟩⟩, ⟨4, e ⟨(j.1 - 6) % 3, by omega⟩⟩] := by
          dsimp only [B7]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos hj1]
        rw [hLi, hBj, hpair_eval, hy, he]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij]
          by_cases hq : (i.1 - 6) / 3 = (j.1 - 6) / 3
          · have hr : (⟨(i.1 - 6) % 3, by omega⟩ : Fin 3) ≠ ⟨(j.1 - 6) % 3, by omega⟩ := by
              intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega
            rw [if_neg hr, mul_zero]
          · have hq' : (⟨(i.1 - 6) / 3, by omega⟩ : Fin 2) ≠ ⟨(j.1 - 6) / 3, by omega⟩ := by
              intro h; exact hq (congrArg Fin.val h)
            rw [if_neg hq', zero_mul]
      · have hLi : L7 i = [⟨4, φ4 ⟨(i.1 - 12) / 2, by omega⟩⟩, ⟨3, φ3 ⟨(i.1 - 12) % 2, by omega⟩⟩] := by
          dsimp only [L7]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hi1]
        have hBj : B7 j = [⟨4, e ⟨(j.1 - 12) / 2, by omega⟩⟩, ⟨3, y ⟨(j.1 - 12) % 2, by omega⟩⟩] := by
          dsimp only [B7]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hj1]
        rw [hLi, hBj, hpair_eval, he, hy]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij]
          by_cases hq : (i.1 - 12) / 2 = (j.1 - 12) / 2
          · have hr : (⟨(i.1 - 12) % 2, by omega⟩ : Fin 2) ≠ ⟨(j.1 - 12) % 2, by omega⟩ := by
              intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega
            rw [if_neg hr, mul_zero]
          · have hq' : (⟨(i.1 - 12) / 2, by omega⟩ : Fin 3) ≠ ⟨(j.1 - 12) / 2, by omega⟩ := by
              intro h; exact hq (congrArg Fin.val h)
            rw [if_neg hq', zero_mul]
      · have hLi : L7 i = [⟨2, φ2⟩, ⟨2, φ2⟩, ⟨3, φ3 ⟨i.1 - 18, by omega⟩⟩] := by
          dsimp only [L7]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hi1]
        have hBj : B7 j = [⟨2, x⟩, ⟨2, x⟩, ⟨3, y ⟨j.1 - 18, by omega⟩⟩] := by
          dsimp only [B7]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hj1]
        rw [hLi, hBj, htriple_eval, hφ2x, one_mul, one_mul, hy]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.1 - 18, by omega⟩ : Fin 2) ≠ ⟨j.1 - 18, by omega⟩ := by
            intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega
          rw [if_neg hne, if_neg hij]
      · have hLi : L7 i = [⟨2, φ2⟩, ⟨3, φ3 ⟨i.1 - 20, by omega⟩⟩, ⟨2, φ2⟩] := by
          dsimp only [L7]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hi1]
        have hBj : B7 j = [⟨2, x⟩, ⟨3, y ⟨j.1 - 20, by omega⟩⟩, ⟨2, x⟩] := by
          dsimp only [B7]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hj1]
        rw [hLi, hBj, htriple_eval, hφ2x, one_mul, mul_one, hy]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.1 - 20, by omega⟩ : Fin 2) ≠ ⟨j.1 - 20, by omega⟩ := by
            intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega
          rw [if_neg hne, if_neg hij]
      · have hLi : L7 i = [⟨3, φ3 ⟨i.1 - 22, by omega⟩⟩, ⟨2, φ2⟩, ⟨2, φ2⟩] := by
          dsimp only [L7]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        have hBj : B7 j = [⟨3, y ⟨j.1 - 22, by omega⟩⟩, ⟨2, x⟩, ⟨2, x⟩] := by
          dsimp only [B7]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        rw [hLi, hBj, htriple_eval, hφ2x, mul_one, mul_one, hy]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.1 - 22, by omega⟩ : Fin 2) ≠ ⟨j.1 - 22, by omega⟩ := by
            intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega
          rw [if_neg hne, if_neg hij]
    · have hne : i ≠ j := fun h => hdeg (congrArg blockDeg h)
      rw [if_neg hne]
      exact hdiff (L7 i) (B7 j) (by rw [hdegL, hdegB]; exact hdeg)
  -- Now map `Fin 24 → K` linearly into `Fin ((words 7).length - 1) → K` (= `Fin 20 → K`)!
  let T7 : (Fin 24 → K) → (Fin ((words 7).length - 1) → K) := fun c a =>
    listSum ((List.finRange 24).map fun k => c k * iso7.toFin (α7 k) a)
  have hT7add : ∀ v w a, T7 (fun k => v k + w k) a = T7 v a + T7 w a := by
    intro v w a
    dsimp only [T7]
    rw [← finRange_sum_add]
    apply listSum_map_congr
    intro k _; exact add_mul _ _ _
  have hT7smul : ∀ s v a, T7 (fun k => s * v k) a = s * T7 v a := by
    intro s v a
    dsimp only [T7]
    rw [← finRange_sum_mul_left]
    apply listSum_map_congr
    intro k _; exact mul_assoc _ _ _
  rcases no_inj_larger_fin (by rw [words_len_7]; omega : (words 7).length - 1 < 24) T7 hT7add hT7smul with
    ⟨c, ⟨k0, hk0⟩, hTc⟩
  have hfrom0 : iso7.fromFin (T7 c) = iso7.fromFin (fun _ => 0) := by
    congr 1; funext a; exact hTc a
  have he := congrArg (fun β : PathLinAt R (-7) => β.eval (p7 k0)) hfrom0
  rw [coeq_fromFin_zero] at he
  dsimp only [T7] at he
  rw [coeq_linComb_eval iso7 (fun k => iso7.toFin (α7 k)) c (p7 k0)] at he
  have hcongr : listSum ((List.finRange 24).map fun k => c k * (iso7.fromFin (iso7.toFin (α7 k))).eval (p7 k0)) =
      listSum ((List.finRange 24).map fun k => c k * (α7 k).eval (p7 k0)) :=
    listSum_map_congr (fun k _ => by rw [iso7.fromFin_toFin])
  rw [hcongr] at he
  rw [listSum_finRange_single k0 _ (fun k hkk0 => by rw [hdual7 k k0, if_neg hkk0, mul_zero])] at he
  rw [hdual7 k0 k0, if_pos rfl, mul_one] at he
  exact hk0 he

end OMA.P_mo_128145

/-- The category of small $A_\infty$-categories over any field $K$ is not cocomplete:
the parallel pair `(funF K, funG K) : catA K ⇉ catB K` admits no coequalizer. -/
theorem OMA.solution : type_of% @OMA.S_mo_128145.main := by
  intro K _
  exact ⟨OMA.P_mo_128145.catA K, OMA.P_mo_128145.catB K,
    OMA.P_mo_128145.funF K, OMA.P_mo_128145.funG K,
    fun ⟨_, _, hcoeq⟩ => OMA.P_mo_128145.no_coequalizer hcoeq⟩
