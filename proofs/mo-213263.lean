import OMAStatements.S_mo_213263

namespace OMA.P_mo_213263

open OMA.S_mo_213263

private def facetsFor (d i : Nat) : List (CyclicFacet d) :=
  (List.range (d + 2)).filterMap fun j =>
    if h : i + 1 < j ∧ j + 1 < d + 2 then
      some ⟨i, j, h.1, h.2⟩
    else
      none

private lemma mem_facetsFor {d i : Nat} {f : CyclicFacet d} :
    f ∈ facetsFor d i ↔ f.i = i := by
  simp only [facetsFor, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨j, _, hj⟩
    split at hj
    · cases hj; rfl
    · cases hj
  · intro h
    refine ⟨f.j, Nat.lt_trans (Nat.lt_succ_self f.j) f.hj, ?_⟩
    have hc : i + 1 < f.j ∧ f.j + 1 < d + 2 := ⟨h ▸ f.hij, f.hj⟩
    rw [dif_pos hc]
    cases f
    cases h
    rfl

private lemma mem_allFacets {d : Nat} (f : CyclicFacet d) : f ∈ allFacets d := by
  change f ∈ (List.range (d + 2)).flatMap (facetsFor d)
  rw [List.mem_flatMap]
  refine ⟨f.i, List.mem_range.mpr ?_, mem_facetsFor.mpr rfl⟩
  have h1 : f.i + 1 < f.j := f.hij
  have h2 : f.j + 1 < d + 2 := f.hj
  omega

private lemma pairwise_filterMap_of_inj {α β : Type} {l : List α} {g : α → Option β}
    (hl : l.Pairwise (· ≠ ·))
    (hinj : ∀ a₁ a₂ b, g a₁ = some b → g a₂ = some b → a₁ = a₂) :
    (l.filterMap g).Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    cases hl with
    | cons ha ht =>
      dsimp only [List.filterMap]
      cases hga : g a with
      | none => exact ih ht
      | some b =>
        refine List.Pairwise.cons ?_ (ih ht)
        intro b' hb' hbb'
        rw [List.mem_filterMap] at hb'
        rcases hb' with ⟨a', ha', hga'⟩
        have heq : a = a' := hinj a a' b hga (hbb' ▸ hga')
        exact ha a' ha' heq

private lemma pairwise_range (n : Nat) : (List.range n).Pairwise (· ≠ ·) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb hab
    rw [List.mem_range] at ha
    rw [List.mem_singleton] at hb
    omega

private lemma facetsFor_pairwise (d i : Nat) : (facetsFor d i).Pairwise (· ≠ ·) := by
  refine pairwise_filterMap_of_inj (pairwise_range (d + 2)) ?_
  intro j₁ j₂ b h₁ h₂
  split at h₁
  · split at h₂
    · cases h₁
      injection h₂ with hEq
      have := congrArg CyclicFacet.j hEq
      exact this.symm
    · cases h₂
  · cases h₁

private lemma pairwise_flatMap_disjoint {α β : Type} {l : List α} {g : α → List β}
    (hl : l.Pairwise (· ≠ ·))
    (hg : ∀ a, (g a).Pairwise (· ≠ ·))
    (hdisj : ∀ a₁ a₂ b, b ∈ g a₁ → b ∈ g a₂ → a₁ = a₂) :
    (l.flatMap g).Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    cases hl with
    | cons ha ht =>
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨hg a, ih ht, ?_⟩
      intro b₁ hb₁ b₂ hb₂ hEq
      rw [List.mem_flatMap] at hb₂
      rcases hb₂ with ⟨a₂, ha₂, hb₂⟩
      exact ha a₂ ha₂ (hdisj a a₂ b₁ hb₁ (hEq ▸ hb₂))

private lemma allFacets_pairwise (d : Nat) : (allFacets d).Pairwise (· ≠ ·) := by
  change ((List.range (d + 2)).flatMap (facetsFor d)).Pairwise (· ≠ ·)
  refine pairwise_flatMap_disjoint (pairwise_range (d + 2)) (facetsFor_pairwise d) ?_
  intro i₁ i₂ f hf₁ hf₂
  exact (mem_facetsFor.mp hf₁).symm.trans (mem_facetsFor.mp hf₂)

private lemma filterMap_range_length (d i n : Nat) (hn : n ≤ d + 2) :
    ((List.range n).filterMap fun j =>
      if h : i + 1 < j ∧ j + 1 < d + 2 then
        some (⟨i, j, h.1, h.2⟩ : CyclicFacet d)
      else
        none).length = (min n (d + 1)) - (i + 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filterMap_append, List.length_append, ih (Nat.le_of_succ_le hn)]
    rcases Decidable.em (i + 1 < k ∧ k + 1 < d + 2) with hc | hc
    · simp only [List.filterMap_cons, List.filterMap_nil, dif_pos hc, List.length_cons, List.length_nil]
      omega
    · simp only [List.filterMap_cons, List.filterMap_nil, dif_neg hc, List.length_nil]
      omega

private lemma facetsFor_length (d i : Nat) :
    (facetsFor d i).length = d - 1 - i := by
  have h := filterMap_range_length d i (d + 2) (Nat.le_refl _)
  change ((List.range (d + 2)).filterMap _).length = d - 1 - i
  rw [h]
  omega

private lemma length_flatMap {α β : Type} (l : List α) (g : α → List β) :
    (l.flatMap g).length = (l.map fun a => (g a).length).foldl (· + ·) 0 := by
  have hfold : ∀ (m : List Nat) (acc : Nat), m.foldl (· + ·) acc = acc + m.foldl (· + ·) 0 := by
    intro m
    induction m with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl]
      rw [ih (acc + x), ih (0 + x)]
      omega
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.foldl_cons,
      hfold (t.map fun a => (g a).length) (0 + (g a).length)]
    omega

private lemma foldl_add_nat_append (l₁ l₂ : List Nat) (acc : Nat) :
    (l₁ ++ l₂).foldl (· + ·) acc = l₂.foldl (· + ·) (l₁.foldl (· + ·) acc) :=
  List.foldl_append

private lemma sum_sub_range (m k : Nat) (hk : k ≤ m) :
    2 * ((List.range m).map (fun i => k - i)).foldl (· + ·) 0 = k * (k + 1) := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, foldl_add_nat_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rcases Decidable.em (k ≤ n) with hkn | hkn
    · have h0 : k - n = 0 := Nat.sub_eq_zero_of_le hkn
      rw [h0, Nat.add_zero]
      exact ih k hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      have hsub : ∀ i, i < n → n + 1 - i = (n - i) + 1 := by
        intro i hi; omega
      have hmap : (List.range n).map (fun i => n + 1 - i) = (List.range n).map (fun i => (n - i) + 1) := by
        refine List.map_congr_left ?_
        intro i hi
        exact hsub i (List.mem_range.mp hi)
      rw [hmap]
      have hplus : ∀ (l : List Nat) (acc : Nat),
          (l.map (· + 1)).foldl (· + ·) acc = l.foldl (· + ·) acc + l.length := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons x xs ihs =>
          intro acc
          simp only [List.map_cons, List.foldl_cons, List.length_cons]
          have hshift : ∀ (m : List Nat) (a b : Nat),
              m.foldl (· + ·) (a + b) = m.foldl (· + ·) a + b := by
            intro m
            induction m with
            | nil => intro a b; rfl
            | cons y ys ihy =>
              intro a b
              simp only [List.foldl_cons]
              rw [Nat.add_right_comm a b y, ihy (a + y) b]
          rw [ihs (acc + (x + 1)), ← Nat.add_assoc acc x 1, hshift xs (acc + x) 1]
          omega
      have hcomp : (List.range n).map (fun i => (n - i) + 1) = ((List.range n).map (fun i => n - i)).map (· + 1) := by
        rw [List.map_map]; rfl
      rw [hcomp, hplus, List.length_map, List.length_range]
      have hih := ih n (Nat.le_refl n)
      have h1 : n + 1 - n = 1 := by omega
      rw [h1]
      have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
        omega
      omega

private lemma allFacets_length (d : Nat) (hd : 2 ≤ d) :
    (allFacets d).length = d * (d - 1) / 2 := by
  change ((List.range (d + 2)).flatMap (facetsFor d)).length = d * (d - 1) / 2
  rw [length_flatMap]
  have hmap : (List.range (d + 2)).map (fun a => (facetsFor d a).length) =
      (List.range (d + 2)).map (fun a => (d - 1) - a) := by
    refine List.map_congr_left ?_
    intro i _
    exact facetsFor_length d i
  rw [hmap]
  have h2 := sum_sub_range (d + 2) (d - 1) (by omega)
  have hprod : (d - 1) * (d - 1 + 1) = d * (d - 1) := by
    have h1 : d - 1 + 1 = d := by omega
    rw [h1, Nat.mul_comm]
  rw [hprod] at h2
  omega

private lemma moment_hyperplane_prop {d : Nat} (t : Nat → Int)
    (ht : ∀ a b : Nat, a < b → t a < t b)
    (f : CyclicFacet d) (k : Nat) :
    (momentHyperplaneVal t f k = 0 ↔
      k = f.i ∨ k = f.i + 1 ∨ k = f.j ∨ k = f.j + 1) ∧
    (k ≠ f.i → k ≠ f.i + 1 → k ≠ f.j → k ≠ f.j + 1 →
      0 < momentHyperplaneVal t f k) := by
  have hsub_zero : ∀ a b : Nat, t a - t b = 0 ↔ a = b := by
    intro a b
    constructor
    · intro h
      have heq : t a = t b := Int.sub_eq_zero.mp h
      rcases Decidable.em (a < b) with hlt | hlt
      · exfalso; have := ht a b hlt; omega
      · rcases Decidable.em (b < a) with hgt | hgt
        · exfalso; have := ht b a hgt; omega
        · omega
    · intro h; subst h; exact Int.sub_self (t a)
  have hmul_pos_neg : ∀ x y : Int, x < 0 → y < 0 → 0 < x * y := by
    intro x y hx hy
    have hx' : 0 < -x := by omega
    have hy' : 0 < -y := by omega
    have h := Int.mul_pos hx' hy'
    rw [Int.neg_mul_neg] at h
    exact h
  constructor
  · unfold momentHyperplaneVal
    constructor
    · intro h
      rcases Int.mul_eq_zero.mp h with h123 | h4
      · rcases Int.mul_eq_zero.mp h123 with h12 | h3
        · rcases Int.mul_eq_zero.mp h12 with h1 | h2
          · exact Or.inl ((hsub_zero k f.i).mp h1)
          · exact Or.inr (Or.inl ((hsub_zero k (f.i + 1)).mp h2))
        · exact Or.inr (Or.inr (Or.inl ((hsub_zero k f.j).mp h3)))
      · exact Or.inr (Or.inr (Or.inr ((hsub_zero k (f.j + 1)).mp h4)))
    · intro h
      rcases h with rfl | rfl | rfl | rfl
      · simp [Int.sub_self]
      · simp [Int.sub_self]
      · simp [Int.sub_self]
      · simp [Int.sub_self]
  · intro h1 h2 h3 h4
    unfold momentHyperplaneVal
    have hij : f.i + 1 < f.j := f.hij
    have hcase : k < f.i ∨ (f.i + 1 < k ∧ k < f.j) ∨ f.j + 1 < k := by omega
    rcases hcase with hlt | ⟨hmid1, hmid2⟩ | hgt
    · have ha : t k - t f.i < 0 := by have := ht k f.i hlt; omega
      have hb : t k - t (f.i + 1) < 0 := by have := ht k (f.i + 1) (by omega); omega
      have hc : t k - t f.j < 0 := by have := ht k f.j (by omega); omega
      have hd : t k - t (f.j + 1) < 0 := by have := ht k (f.j + 1) (by omega); omega
      rw [Int.mul_assoc]
      exact Int.mul_pos (hmul_pos_neg _ _ ha hb) (hmul_pos_neg _ _ hc hd)
    · have ha : 0 < t k - t f.i := by have := ht f.i k (by omega); omega
      have hb : 0 < t k - t (f.i + 1) := by have := ht (f.i + 1) k hmid1; omega
      have hc : t k - t f.j < 0 := by have := ht k f.j hmid2; omega
      have hd : t k - t (f.j + 1) < 0 := by have := ht k (f.j + 1) (by omega); omega
      rw [Int.mul_assoc]
      exact Int.mul_pos (Int.mul_pos ha hb) (hmul_pos_neg _ _ hc hd)
    · have ha : 0 < t k - t f.i := by have := ht f.i k (by omega); omega
      have hb : 0 < t k - t (f.i + 1) := by have := ht (f.i + 1) k (by omega); omega
      have hc : 0 < t k - t f.j := by have := ht f.j k (by omega); omega
      have hd : 0 < t k - t (f.j + 1) := by have := ht (f.j + 1) k hgt; omega
      exact Int.mul_pos (Int.mul_pos (Int.mul_pos ha hb) hc) hd

private lemma foldl_int_add_shift (l : List Int) (acc : Int) :
    l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (acc + x), ih (0 + x)]
    omega

private lemma nat_sum_zero {α : Type} (l : List α) (g : α → Nat)
    (h0 : ∀ x ∈ l, g x = 0) :
    (l.map g).foldl (· + ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [h0 a (List.mem_cons_self ..)]
    exact ih fun x hx => h0 x (List.mem_cons_of_mem a hx)

private lemma nat_sum_one {α : Type} (l : List α) (g : α → Nat) (x₁ : α)
    (hp : l.Pairwise (· ≠ ·)) (hmem : x₁ ∈ l)
    (h0 : ∀ x ∈ l, x ≠ x₁ → g x = 0) :
    (l.map g).foldl (· + ·) 0 = g x₁ := by
  have hshift : ∀ (m : List Nat) (acc : Nat), m.foldl (· + ·) acc = acc + m.foldl (· + ·) 0 := by
    intro m
    induction m with
    | nil => intro acc; simp
    | cons y ys ihy =>
      intro acc
      simp only [List.foldl_cons]
      rw [ihy (acc + y), ihy (0 + y)]
      omega
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    cases hp with
    | cons ha ht =>
      simp only [List.map_cons, List.foldl_cons]
      rw [hshift]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [nat_sum_zero t g (fun x hx => h0 x (List.mem_cons_of_mem x₁ hx) (fun h => ha x hx h.symm))]
        omega
      · have hne : a ≠ x₁ := fun h => ha x₁ hmem' h
        rw [h0 a (List.mem_cons_self ..) hne,
          ih ht hmem' (fun x hx => h0 x (List.mem_cons_of_mem a hx))]
        omega

private lemma nat_sum_two {α : Type} (l : List α) (g : α → Nat) (x₁ x₂ : α)
    (hp : l.Pairwise (· ≠ ·)) (hne12 : x₁ ≠ x₂) (h1 : x₁ ∈ l) (h2 : x₂ ∈ l)
    (h0 : ∀ x ∈ l, x ≠ x₁ → x ≠ x₂ → g x = 0) :
    (l.map g).foldl (· + ·) 0 = g x₁ + g x₂ := by
  have hshift : ∀ (m : List Nat) (acc : Nat), m.foldl (· + ·) acc = acc + m.foldl (· + ·) 0 := by
    intro m
    induction m with
    | nil => intro acc; simp
    | cons y ys ihy =>
      intro acc
      simp only [List.foldl_cons]
      rw [ihy (acc + y), ihy (0 + y)]
      omega
  induction l with
  | nil => cases h1
  | cons a t ih =>
    cases hp with
    | cons ha ht =>
      simp only [List.map_cons, List.foldl_cons]
      rw [hshift]
      rcases List.mem_cons.mp h1 with rfl | h1'
      · rcases List.mem_cons.mp h2 with hEq | h2'
        · exact absurd hEq.symm hne12
        · rw [nat_sum_one t g x₂ ht h2' (fun x hx hx2 => h0 x (List.mem_cons_of_mem x₁ hx) (fun h => ha x hx h.symm) hx2)]
          omega
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · rw [nat_sum_one t g x₁ ht h1' (fun x hx hx1 => h0 x (List.mem_cons_of_mem x₂ hx) hx1 (fun h => ha x hx h.symm))]
          omega
        · have hne1 : a ≠ x₁ := fun h => ha x₁ h1' h
          have hne2 : a ≠ x₂ := fun h => ha x₂ h2' h
          rw [h0 a (List.mem_cons_self ..) hne1 hne2,
            ih ht h1' h2' (fun x hx => h0 x (List.mem_cons_of_mem a hx))]
          omega

private lemma int_sum_zero {α : Type} (l : List α) (g : α → Int)
    (h0 : ∀ x ∈ l, g x = 0) :
    (l.map g).foldl (· + ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [h0 a (List.mem_cons_self ..)]
    exact ih fun x hx => h0 x (List.mem_cons_of_mem a hx)

private lemma int_sum_one {α : Type} (l : List α) (g : α → Int) (x₁ : α)
    (hp : l.Pairwise (· ≠ ·)) (hmem : x₁ ∈ l)
    (h0 : ∀ x ∈ l, x ≠ x₁ → g x = 0) :
    (l.map g).foldl (· + ·) 0 = g x₁ := by
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    cases hp with
    | cons ha ht =>
      simp only [List.map_cons, List.foldl_cons]
      rw [foldl_int_add_shift]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [int_sum_zero t g (fun x hx => h0 x (List.mem_cons_of_mem x₁ hx) (fun h => ha x hx h.symm))]
        omega
      · have hne : a ≠ x₁ := fun h => ha x₁ hmem' h
        rw [h0 a (List.mem_cons_self ..) hne,
          ih ht hmem' (fun x hx => h0 x (List.mem_cons_of_mem a hx))]
        omega

private lemma int_sum_two {α : Type} (l : List α) (g : α → Int) (x₁ x₂ : α)
    (hp : l.Pairwise (· ≠ ·)) (hne12 : x₁ ≠ x₂) (h1 : x₁ ∈ l) (h2 : x₂ ∈ l)
    (h0 : ∀ x ∈ l, x ≠ x₁ → x ≠ x₂ → g x = 0) :
    (l.map g).foldl (· + ·) 0 = g x₁ + g x₂ := by
  induction l with
  | nil => cases h1
  | cons a t ih =>
    cases hp with
    | cons ha ht =>
      simp only [List.map_cons, List.foldl_cons]
      rw [foldl_int_add_shift]
      rcases List.mem_cons.mp h1 with rfl | h1'
      · rcases List.mem_cons.mp h2 with hEq | h2'
        · exact absurd hEq.symm hne12
        · rw [int_sum_one t g x₂ ht h2' (fun x hx hx2 => h0 x (List.mem_cons_of_mem x₁ hx) (fun h => ha x hx h.symm) hx2)]
          omega
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · rw [int_sum_one t g x₁ ht h1' (fun x hx hx1 => h0 x (List.mem_cons_of_mem x₂ hx) hx1 (fun h => ha x hx h.symm))]
          omega
        · have hne1 : a ≠ x₁ := fun h => ha x₁ h1' h
          have hne2 : a ≠ x₂ := fun h => ha x₂ h2' h
          rw [h0 a (List.mem_cons_self ..) hne1 hne2,
            ih ht h1' h2' (fun x hx => h0 x (List.mem_cons_of_mem a hx))]
          omega

private def faceHit {d : Nat} (t : Tri2 d) (f : CyclicFacet d) : Nat :=
  ((signedFaces f).filter fun p => decide (p.1 = t)).length

private def faceContrib {d : Nat} (c : CyclicFacet d → Int) (t : Tri2 d) (f : CyclicFacet d) : Int :=
  ((signedFaces f).map fun p => if p.1 = t then p.2 * c f else 0).foldl (· + ·) 0

private lemma incidenceCount_eq {d : Nat} (t : Tri2 d) :
    incidenceCount d t = ((allFacets d).map (faceHit t)).foldl (· + ·) 0 := by
  unfold incidenceCount faceHit
  exact length_flatMap (allFacets d) (fun f => (signedFaces f).filter fun p => decide (p.1 = t))

private lemma boundary3_eq {d : Nat} (c : CyclicFacet d → Int) (t : Tri2 d) :
    boundary3 d c t = ((allFacets d).map (faceContrib c t)).foldl (· + ·) 0 := by
  unfold boundary3 faceContrib
  induction (allFacets d) with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.foldl_append, foldl_int_add_shift, ih]
    simp only [List.map_cons, List.foldl_cons, Int.zero_add]
    exact (foldl_int_add_shift _ _).symm

private lemma tri2_eq_iff {d : Nat} (t₁ t₂ : Tri2 d) :
    t₁ = t₂ ↔ t₁.a = t₂.a ∧ t₁.b = t₂.b ∧ t₁.c = t₂.c := by
  cases t₁; cases t₂
  simp

private lemma facet_eq_iff {d : Nat} (f₁ f₂ : CyclicFacet d) :
    f₁ = f₂ ↔ f₁.i = f₂.i ∧ f₁.j = f₂.j := by
  cases f₁; cases f₂
  simp

private lemma faceHit_cases {d : Nat} (t : Tri2 d) (f : CyclicFacet d) :
    (faceOf f 0 = t → faceHit t f = 1) ∧
    (faceOf f 1 = t → faceHit t f = 1) ∧
    (faceOf f 2 = t → faceHit t f = 1) ∧
    (faceOf f 3 = t → faceHit t f = 1) ∧
    (faceOf f 0 ≠ t → faceOf f 1 ≠ t →
     faceOf f 2 ≠ t → faceOf f 3 ≠ t → faceHit t f = 0) := by
  have h01 : faceOf f 0 ≠ faceOf f 1 := by
    intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
  have h02 : faceOf f 0 ≠ faceOf f 2 := by
    intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hij; omega
  have h03 : faceOf f 0 ≠ faceOf f 3 := by
    intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hij; omega
  have h12 : faceOf f 1 ≠ faceOf f 2 := by
    intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hij; omega
  have h13 : faceOf f 1 ≠ faceOf f 3 := by
    intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hij; omega
  have h23 : faceOf f 2 ≠ faceOf f 3 := by
    intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; subst h; unfold faceHit signedFaces; simp [h01.symm, h02.symm, h03.symm]
  · intro h; subst h; unfold faceHit signedFaces; simp [h01, h12.symm, h13.symm]
  · intro h; subst h; unfold faceHit signedFaces; simp [h02, h12, h23.symm]
  · intro h; subst h; unfold faceHit signedFaces; simp [h03, h13, h23]
  · intro n0 n1 n2 n3; unfold faceHit signedFaces; simp [n0, n1, n2, n3]

private lemma faceContrib_cases {d : Nat} (c : CyclicFacet d → Int) (t : Tri2 d) (f : CyclicFacet d) :
    (faceOf f 0 = t → faceContrib c t f = c f) ∧
    (faceOf f 1 = t → faceContrib c t f = -c f) ∧
    (faceOf f 2 = t → faceContrib c t f = c f) ∧
    (faceOf f 3 = t → faceContrib c t f = -c f) ∧
    (faceOf f 0 ≠ t → faceOf f 1 ≠ t →
     faceOf f 2 ≠ t → faceOf f 3 ≠ t → faceContrib c t f = 0) := by
  have h01 : faceOf f 0 ≠ faceOf f 1 := by
    intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
  have h02 : faceOf f 0 ≠ faceOf f 2 := by
    intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hij; omega
  have h03 : faceOf f 0 ≠ faceOf f 3 := by
    intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hij; omega
  have h12 : faceOf f 1 ≠ faceOf f 2 := by
    intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hij; omega
  have h13 : faceOf f 1 ≠ faceOf f 3 := by
    intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hij; omega
  have h23 : faceOf f 2 ≠ faceOf f 3 := by
    intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; subst h; unfold faceContrib signedFaces faceSign; simp [h01.symm, h02.symm, h03.symm]
  · intro h; subst h; unfold faceContrib signedFaces faceSign; simp [h01, h12.symm, h13.symm]
  · intro h; subst h; unfold faceContrib signedFaces faceSign; simp [h02, h12, h23.symm]
  · intro h; subst h; unfold faceContrib signedFaces faceSign; simp [h03, h13, h23]
  · intro n0 n1 n2 n3; unfold faceContrib signedFaces; simp [n0, n1, n2, n3]

private lemma classify_tri2 {d : Nat} (hd : 2 ≤ d) (t : Tri2 d) :
    incidenceCount d t ≤ 2 ∧
    (2 ≤ incidenceCount d t →
      ∃ (f₁ f₂ : CyclicFacet d),
        ∀ c : CyclicFacet d → Int, boundary3 d c t = c f₁ - c f₂) := by
  have hab := t.hab
  have hbc := t.hbc
  have hc := t.hc
  rcases Decidable.em (t.a + 1 < t.b) with h1 | h1
  · rcases Decidable.em (t.c = t.b + 1) with h2 | h2
    · rcases Decidable.em (t.a = 0) with ha0 | ha0
      · -- Only facet f₁ = (0, t.b)
        let f₁ : CyclicFacet d := ⟨t.a, t.b, h1, h2 ▸ hc⟩
        have hhit1 : faceOf f₁ 1 = t := (tri2_eq_iff _ _).mpr ⟨rfl, rfl, h2.symm⟩
        have hzero : ∀ f ∈ allFacets d, f ≠ f₁ → faceHit t f = 0 := by
          intro f _ hne
          refine (faceHit_cases t f).2.2.2.2 ?_ ?_ ?_ ?_
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this
            exact hne ((facet_eq_iff f f₁).mpr ⟨this.1, this.2.1⟩)
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
        have hinc : incidenceCount d t = 1 := by
          rw [incidenceCount_eq, nat_sum_one _ _ f₁ (allFacets_pairwise d) (mem_allFacets f₁) hzero]
          exact (faceHit_cases t f₁).2.1 hhit1
        exact ⟨by omega, fun h => by omega⟩
      · -- Two facets f₀ = (t.a - 1, t.b) and f₁ = (t.a, t.b)
        let f₀ : CyclicFacet d := ⟨t.a - 1, t.b, by omega, h2 ▸ hc⟩
        let f₁ : CyclicFacet d := ⟨t.a, t.b, h1, h2 ▸ hc⟩
        have hne01 : f₀ ≠ f₁ := fun h => by have := (facet_eq_iff f₀ f₁).mp h; dsimp [f₀, f₁] at this; omega
        have hhit0 : faceOf f₀ 0 = t := (tri2_eq_iff _ _).mpr ⟨by dsimp [faceOf, f₀]; omega, rfl, h2.symm⟩
        have hhit1 : faceOf f₁ 1 = t := (tri2_eq_iff _ _).mpr ⟨rfl, rfl, h2.symm⟩
        have hnot : ∀ f : CyclicFacet d, f ≠ f₀ → f ≠ f₁ →
            faceOf f 0 ≠ t ∧ faceOf f 1 ≠ t ∧
            faceOf f 2 ≠ t ∧ faceOf f 3 ≠ t := by
          intro f hn0 hn1
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this
            exact hn0 ((facet_eq_iff f f₀).mpr ⟨by dsimp [f₀]; omega, this.2.1⟩)
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this
            exact hn1 ((facet_eq_iff f f₁).mpr ⟨this.1, this.2.1⟩)
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
        have hinc : incidenceCount d t = 2 := by
          rw [incidenceCount_eq, nat_sum_two _ _ f₀ f₁ (allFacets_pairwise d) hne01 (mem_allFacets f₀) (mem_allFacets f₁)
            (fun f _ hn0 hn1 => let hn := hnot f hn0 hn1; (faceHit_cases t f).2.2.2.2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2)]
          rw [(faceHit_cases t f₀).1 hhit0, (faceHit_cases t f₁).2.1 hhit1]
        refine ⟨by omega, fun _ => ⟨f₀, f₁, fun c => ?_⟩⟩
        rw [boundary3_eq, int_sum_two _ _ f₀ f₁ (allFacets_pairwise d) hne01 (mem_allFacets f₀) (mem_allFacets f₁)
          (fun f _ hn0 hn1 => let hn := hnot f hn0 hn1; (faceContrib_cases c t f).2.2.2.2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2)]
        rw [(faceContrib_cases c t f₀).1 hhit0, (faceContrib_cases c t f₁).2.1 hhit1]
        omega
    · -- No facet hits t
      have hzero : ∀ f ∈ allFacets d, faceHit t f = 0 := by
        intro f _
        refine (faceHit_cases t f).2.2.2.2 ?_ ?_ ?_ ?_
        · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
        · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
        · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
        · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
      have hinc : incidenceCount d t = 0 := by
        rw [incidenceCount_eq, nat_sum_zero _ _ hzero]
      exact ⟨by omega, fun h => by omega⟩
  · have hb : t.b = t.a + 1 := by omega
    rcases Decidable.em (t.b + 1 < t.c) with h2 | h2
    · rcases Decidable.em (t.c + 1 < d + 2) with hcmax | hcmax
      · -- Two facets f₂ = (t.a, t.c - 1) and f₃ = (t.a, t.c)
        let f₂ : CyclicFacet d := ⟨t.a, t.c - 1, by omega, by omega⟩
        let f₃ : CyclicFacet d := ⟨t.a, t.c, by omega, hcmax⟩
        have hne23 : f₂ ≠ f₃ := fun h => by have := (facet_eq_iff f₂ f₃).mp h; dsimp [f₂, f₃] at this; omega
        have hhit2 : faceOf f₂ 2 = t := (tri2_eq_iff _ _).mpr ⟨rfl, hb.symm, by dsimp [faceOf, f₂]; omega⟩
        have hhit3 : faceOf f₃ 3 = t := (tri2_eq_iff _ _).mpr ⟨rfl, hb.symm, rfl⟩
        have hnot : ∀ f : CyclicFacet d, f ≠ f₂ → f ≠ f₃ →
            faceOf f 0 ≠ t ∧ faceOf f 1 ≠ t ∧
            faceOf f 2 ≠ t ∧ faceOf f 3 ≠ t := by
          intro f hn2 hn3
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this
            exact hn2 ((facet_eq_iff f f₂).mpr ⟨this.1, by dsimp [f₂]; omega⟩)
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this
            exact hn3 ((facet_eq_iff f f₃).mpr ⟨this.1, this.2.2⟩)
        have hinc : incidenceCount d t = 2 := by
          rw [incidenceCount_eq, nat_sum_two _ _ f₂ f₃ (allFacets_pairwise d) hne23 (mem_allFacets f₂) (mem_allFacets f₃)
            (fun f _ hn2 hn3 => let hn := hnot f hn2 hn3; (faceHit_cases t f).2.2.2.2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2)]
          rw [(faceHit_cases t f₂).2.2.1 hhit2, (faceHit_cases t f₃).2.2.2.1 hhit3]
        refine ⟨by omega, fun _ => ⟨f₂, f₃, fun c => ?_⟩⟩
        rw [boundary3_eq, int_sum_two _ _ f₂ f₃ (allFacets_pairwise d) hne23 (mem_allFacets f₂) (mem_allFacets f₃)
          (fun f _ hn2 hn3 => let hn := hnot f hn2 hn3; (faceContrib_cases c t f).2.2.2.2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2)]
        rw [(faceContrib_cases c t f₂).2.2.1 hhit2, (faceContrib_cases c t f₃).2.2.2.1 hhit3]
        omega
      · -- Only facet f₂ = (t.a, t.c - 1)
        let f₂ : CyclicFacet d := ⟨t.a, t.c - 1, by omega, by omega⟩
        have hhit2 : faceOf f₂ 2 = t := (tri2_eq_iff _ _).mpr ⟨rfl, hb.symm, by dsimp [faceOf, f₂]; omega⟩
        have hzero : ∀ f ∈ allFacets d, f ≠ f₂ → faceHit t f = 0 := by
          intro f _ hne
          refine (faceHit_cases t f).2.2.2.2 ?_ ?_ ?_ ?_
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this
            exact hne ((facet_eq_iff f f₂).mpr ⟨this.1, by dsimp [f₂]; omega⟩)
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hj; omega
        have hinc : incidenceCount d t = 1 := by
          rw [incidenceCount_eq, nat_sum_one _ _ f₂ (allFacets_pairwise d) (mem_allFacets f₂) hzero]
          exact (faceHit_cases t f₂).2.2.1 hhit2
        exact ⟨by omega, fun h => by omega⟩
    · have hcb : t.c = t.b + 1 := by omega
      rcases Decidable.em (t.a = 0) with ha0 | ha0
      · -- Only facet f₃ = (0, 2)
        let f₃ : CyclicFacet d := ⟨t.a, t.c, by omega, by omega⟩
        have hhit3 : faceOf f₃ 3 = t := (tri2_eq_iff _ _).mpr ⟨rfl, hb.symm, rfl⟩
        have hzero : ∀ f ∈ allFacets d, f ≠ f₃ → faceHit t f = 0 := by
          intro f _ hne
          refine (faceHit_cases t f).2.2.2.2 ?_ ?_ ?_ ?_
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; omega
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hij; omega
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hij; omega
          · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this
            exact hne ((facet_eq_iff f f₃).mpr ⟨this.1, this.2.2⟩)
        have hinc : incidenceCount d t = 1 := by
          rw [incidenceCount_eq, nat_sum_one _ _ f₃ (allFacets_pairwise d) (mem_allFacets f₃) hzero]
          exact (faceHit_cases t f₃).2.2.2.1 hhit3
        exact ⟨by omega, fun h => by omega⟩
      · rcases Decidable.em (t.c + 1 < d + 2) with hcmax | hcmax
        · -- Two facets f₀ = (t.a - 1, t.b) and f₃ = (t.a, t.c)
          let f₀ : CyclicFacet d := ⟨t.a - 1, t.b, by omega, by omega⟩
          let f₃ : CyclicFacet d := ⟨t.a, t.c, by omega, hcmax⟩
          have hne03 : f₀ ≠ f₃ := fun h => by have := (facet_eq_iff f₀ f₃).mp h; dsimp [f₀, f₃] at this; omega
          have hhit0 : faceOf f₀ 0 = t := (tri2_eq_iff _ _).mpr ⟨by dsimp [faceOf, f₀]; omega, rfl, hcb.symm⟩
          have hhit3 : faceOf f₃ 3 = t := (tri2_eq_iff _ _).mpr ⟨rfl, hb.symm, rfl⟩
          have hnot : ∀ f : CyclicFacet d, f ≠ f₀ → f ≠ f₃ →
              faceOf f 0 ≠ t ∧ faceOf f 1 ≠ t ∧
              faceOf f 2 ≠ t ∧ faceOf f 3 ≠ t := by
            intro f hn0 hn3
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this
              exact hn0 ((facet_eq_iff f f₀).mpr ⟨by dsimp [f₀]; omega, this.2.1⟩)
            · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hij; omega
            · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hij; omega
            · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this
              exact hn3 ((facet_eq_iff f f₃).mpr ⟨this.1, this.2.2⟩)
          have hinc : incidenceCount d t = 2 := by
            rw [incidenceCount_eq, nat_sum_two _ _ f₀ f₃ (allFacets_pairwise d) hne03 (mem_allFacets f₀) (mem_allFacets f₃)
              (fun f _ hn0 hn3 => let hn := hnot f hn0 hn3; (faceHit_cases t f).2.2.2.2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2)]
            rw [(faceHit_cases t f₀).1 hhit0, (faceHit_cases t f₃).2.2.2.1 hhit3]
          refine ⟨by omega, fun _ => ⟨f₀, f₃, fun c => ?_⟩⟩
          rw [boundary3_eq, int_sum_two _ _ f₀ f₃ (allFacets_pairwise d) hne03 (mem_allFacets f₀) (mem_allFacets f₃)
            (fun f _ hn0 hn3 => let hn := hnot f hn0 hn3; (faceContrib_cases c t f).2.2.2.2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2)]
          rw [(faceContrib_cases c t f₀).1 hhit0, (faceContrib_cases c t f₃).2.2.2.1 hhit3]
          omega
        · -- Only facet f₀ = (t.a - 1, t.b)
          let f₀ : CyclicFacet d := ⟨t.a - 1, t.b, by omega, by omega⟩
          have hhit0 : faceOf f₀ 0 = t := (tri2_eq_iff _ _).mpr ⟨by dsimp [faceOf, f₀]; omega, rfl, hcb.symm⟩
          have hzero : ∀ f ∈ allFacets d, f ≠ f₀ → faceHit t f = 0 := by
            intro f _ hne
            refine (faceHit_cases t f).2.2.2.2 ?_ ?_ ?_ ?_
            · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this
              exact hne ((facet_eq_iff f f₀).mpr ⟨by dsimp [f₀]; omega, this.2.1⟩)
            · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hij; omega
            · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hij; omega
            · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf] at this; have := f.hj; omega
          have hinc : incidenceCount d t = 1 := by
            rw [incidenceCount_eq, nat_sum_one _ _ f₀ (allFacets_pairwise d) (mem_allFacets f₀) hzero]
            exact (faceHit_cases t f₀).1 hhit0
          exact ⟨by omega, fun h => by omega⟩

private lemma cycle_step_i {d : Nat} (c : CyclicFacet d → Int) (hc : IsRel3Cycle d c)
    (i j : Nat) (hi : 0 < i) (hij : i + 1 < j) (hj : j + 1 < d + 2) :
    c ⟨i, j, hij, hj⟩ = c ⟨i - 1, j, by omega, hj⟩ := by
  let t : Tri2 d := ⟨i, j, j + 1, by omega, Nat.lt_succ_self j, hj⟩
  let f₀ : CyclicFacet d := ⟨i - 1, j, by omega, hj⟩
  let f₁ : CyclicFacet d := ⟨i, j, hij, hj⟩
  have hne01 : f₀ ≠ f₁ := fun h => by have := (facet_eq_iff f₀ f₁).mp h; dsimp [f₀, f₁] at this; omega
  have hhit0 : faceOf f₀ 0 = t := (tri2_eq_iff _ _).mpr ⟨by dsimp [faceOf, f₀, t]; omega, rfl, rfl⟩
  have hhit1 : faceOf f₁ 1 = t := (tri2_eq_iff _ _).mpr ⟨rfl, rfl, rfl⟩
  have hnot : ∀ f : CyclicFacet d, f ≠ f₀ → f ≠ f₁ →
      faceOf f 0 ≠ t ∧ faceOf f 1 ≠ t ∧
      faceOf f 2 ≠ t ∧ faceOf f 3 ≠ t := by
    intro f hn0 hn1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf, t] at this
      exact hn0 ((facet_eq_iff f f₀).mpr ⟨by dsimp [f₀]; omega, this.2.1⟩)
    · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf, t] at this
      exact hn1 ((facet_eq_iff f f₁).mpr ⟨this.1, this.2.1⟩)
    · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf, t] at this; omega
    · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf, t] at this; omega
  have hinc : incidenceCount d t = 2 := by
    rw [incidenceCount_eq, nat_sum_two _ _ f₀ f₁ (allFacets_pairwise d) hne01 (mem_allFacets f₀) (mem_allFacets f₁)
      (fun f _ hn0 hn1 => let hn := hnot f hn0 hn1; (faceHit_cases t f).2.2.2.2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2)]
    rw [(faceHit_cases t f₀).1 hhit0, (faceHit_cases t f₁).2.1 hhit1]
  have hb0 : boundary3 d c t = 0 := hc t (by omega)
  rw [boundary3_eq, int_sum_two _ _ f₀ f₁ (allFacets_pairwise d) hne01 (mem_allFacets f₀) (mem_allFacets f₁)
    (fun f _ hn0 hn1 => let hn := hnot f hn0 hn1; (faceContrib_cases c t f).2.2.2.2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2),
    (faceContrib_cases c t f₀).1 hhit0, (faceContrib_cases c t f₁).2.1 hhit1] at hb0
  dsimp only [f₀, f₁] at hb0
  omega

private lemma cycle_step_j {d : Nat} (c : CyclicFacet d → Int) (hc : IsRel3Cycle d c)
    (j : Nat) (h2j : 2 < j) (hj : j + 1 < d + 2) :
    c ⟨0, j, by omega, hj⟩ = c ⟨0, j - 1, by omega, by omega⟩ := by
  let t : Tri2 d := ⟨0, 1, j, by omega, by omega, by omega⟩
  let f₂ : CyclicFacet d := ⟨0, j - 1, by omega, by omega⟩
  let f₃ : CyclicFacet d := ⟨0, j, by omega, hj⟩
  have hne23 : f₂ ≠ f₃ := fun h => by have := (facet_eq_iff f₂ f₃).mp h; dsimp [f₂, f₃] at this; omega
  have hhit2 : faceOf f₂ 2 = t := (tri2_eq_iff _ _).mpr ⟨rfl, rfl, by dsimp [faceOf, f₂, t]; omega⟩
  have hhit3 : faceOf f₃ 3 = t := (tri2_eq_iff _ _).mpr ⟨rfl, rfl, rfl⟩
  have hnot : ∀ f : CyclicFacet d, f ≠ f₂ → f ≠ f₃ →
      faceOf f 0 ≠ t ∧ faceOf f 1 ≠ t ∧
      faceOf f 2 ≠ t ∧ faceOf f 3 ≠ t := by
    intro f hn2 hn3
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf, t] at this; omega
    · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf, t] at this; omega
    · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf, t] at this
      exact hn2 ((facet_eq_iff f f₂).mpr ⟨this.1, by dsimp [f₂]; omega⟩)
    · intro h; have := (tri2_eq_iff _ _).mp h; dsimp [faceOf, t] at this
      exact hn3 ((facet_eq_iff f f₃).mpr ⟨this.1, this.2.2⟩)
  have hinc : incidenceCount d t = 2 := by
    rw [incidenceCount_eq, nat_sum_two _ _ f₂ f₃ (allFacets_pairwise d) hne23 (mem_allFacets f₂) (mem_allFacets f₃)
      (fun f _ hn2 hn3 => let hn := hnot f hn2 hn3; (faceHit_cases t f).2.2.2.2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2)]
    rw [(faceHit_cases t f₂).2.2.1 hhit2, (faceHit_cases t f₃).2.2.2.1 hhit3]
  have hb0 : boundary3 d c t = 0 := hc t (by omega)
  rw [boundary3_eq, int_sum_two _ _ f₂ f₃ (allFacets_pairwise d) hne23 (mem_allFacets f₂) (mem_allFacets f₃)
    (fun f _ hn2 hn3 => let hn := hnot f hn2 hn3; (faceContrib_cases c t f).2.2.2.2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2),
    (faceContrib_cases c t f₂).2.2.1 hhit2, (faceContrib_cases c t f₃).2.2.2.1 hhit3] at hb0
  dsimp only [f₂, f₃] at hb0
  omega

private lemma cycle_const_i {d : Nat} (c : CyclicFacet d → Int) (hc : IsRel3Cycle d c) :
    ∀ (i j : Nat) (hij : i + 1 < j) (hj : j + 1 < d + 2),
      c ⟨i, j, hij, hj⟩ = c ⟨0, j, by omega, hj⟩ := by
  intro i
  induction i with
  | zero => intro j hij hj; rfl
  | succ k ih =>
    intro j hij hj
    exact (cycle_step_i c hc (k + 1) j (Nat.succ_pos k) hij hj).trans (ih j (by omega) hj)

private lemma cycle_const_j {d : Nat} (hd : 2 ≤ d) (c : CyclicFacet d → Int) (hc : IsRel3Cycle d c) :
    ∀ (j : Nat) (h1j : 1 < j) (hj : j + 1 < d + 2),
      c ⟨0, j, h1j, hj⟩ = c ⟨0, 2, by omega, by omega⟩ := by
  intro j
  induction j with
  | zero => intro h1j; omega
  | succ k ih =>
    intro h1j hj
    rcases Decidable.em (k = 1) with hk | hk
    · subst hk; rfl
    · exact (cycle_step_j c hc (k + 1) (by omega) hj).trans (ih (by omega) (by omega))

private lemma foldl_const_one {α : Type} (l : List α) :
    (l.map fun _ => (1 : Int)).foldl (· + ·) 0 = Int.ofNat l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons, List.length_cons, Int.zero_add]
    rw [foldl_int_add_shift, ih]
    change (1 : Int) + (t.length : Int) = ((t.length + 1 : Nat) : Int)
    omega

theorem main_proof : type_of% @OMA.S_mo_213263.main := by
  intro d hd
  refine ⟨⟨allFacets_pairwise d, mem_allFacets, allFacets_length d hd⟩, ?_, ?_, ?_⟩
  · intro t ht f k _
    exact moment_hyperplane_prop t ht f k
  · intro t
    exact (classify_tri2 hd t).1
  · refine ⟨fun _ => 1, ?_, ?_, ?_⟩
    · intro t ht
      rcases (classify_tri2 hd t).2 ht with ⟨f₁, f₂, hbd⟩
      rw [hbd]
      rfl
    · intro c
      constructor
      · intro hc
        let fbase : CyclicFacet d := ⟨0, 2, by omega, by omega⟩
        refine ⟨c fbase, ?_, ?_⟩
        · intro f
          rw [Int.mul_one]
          cases f with
          | mk i j hij hj =>
            exact (cycle_const_i c hc i j hij hj).trans (cycle_const_j hd c hc j (by omega) hj)
        · intro m hm
          have hmf := hm fbase
          dsimp only at hmf
          rw [Int.mul_one] at hmf
          exact hmf.symm
      · rintro ⟨m, hm, _⟩ t ht
        rcases (classify_tri2 hd t).2 ht with ⟨f₁, f₂, hbd⟩
        rw [hbd, hm f₁, hm f₂]
        dsimp only
        rw [Int.mul_one, Int.sub_self]
    · unfold pinchDegree
      rw [foldl_const_one, allFacets_length d hd]

end OMA.P_mo_213263

theorem OMA.solution : type_of% @OMA.S_mo_213263.main := OMA.P_mo_213263.main_proof
