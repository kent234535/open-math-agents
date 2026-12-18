import OMAStatements.S_mo_270440

/-!
# Proof of MO 270440: Unaugmentable Cosimplicial Simplicial Sheaves & Realization

Completely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`)
of `OMA.S_mo_270440.main`.
-/

namespace OMA.S_mo_270440

/-! ## Private Extensionality & Simplex Helpers -/

private theorem simplexMap_ext {m n : Nat} {f g : SimplexMap m n}
    (h : ∀ i : Fin (m + 1), f.toFun i = g.toFun i) : f = g := by
  cases f; cases g
  congr 1; funext i; exact h i

private theorem simpSetMap_ext {X Y : SimpSet} {f g : SimpSetMap X Y}
    (h : ∀ (n : Nat) (x : X.level n), f.app n x = g.app n x) : f = g := by
  cases f; cases g
  congr 1; funext n x; exact h n x

private def toZero (n : Nat) : SimplexMap n 0 where
  toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
  mono := fun _ _ _ => Nat.le_refl 0

private def minOne {n : Nat} (f g : SimplexMap n 1) : SimplexMap n 1 where
  toFun := fun i =>
    if (f.toFun i).val ≤ (g.toFun i).val then f.toFun i else g.toFun i
  mono := fun i j hij => by
    have hf := f.mono i j hij
    have hg := g.mono i j hij
    by_cases h1 : (f.toFun i).val ≤ (g.toFun i).val <;>
    by_cases h2 : (f.toFun j).val ≤ (g.toFun j).val
    · simp only [h1, h2, ↓reduceIte]; exact hf
    · simp only [h1, h2, ↓reduceIte]; exact Nat.le_trans h1 hg
    · simp only [h1, h2, ↓reduceIte]
      exact Nat.le_trans (Nat.le_of_lt (Nat.gt_of_not_le h1)) hf
    · simp only [h1, h2, ↓reduceIte]; exact hg

private theorem minOne_constZero {n : Nat} (s : SimplexMap n 1) :
    minOne s (SimplexMap.constZero n) = SimplexMap.constZero n := by
  apply simplexMap_ext
  intro i
  change (if (s.toFun i).val ≤ 0 then s.toFun i else ⟨0, Nat.zero_lt_succ 1⟩) =
         ⟨0, Nat.zero_lt_succ 1⟩
  by_cases h : (s.toFun i).val ≤ 0
  · simp only [h, ↓reduceIte]
    exact Fin.ext (Nat.eq_zero_of_le_zero h)
  · simp only [h, ↓reduceIte]

private theorem minOne_constOne {n : Nat} (s : SimplexMap n 1) :
    minOne s (SimplexMap.constOne n) = s := by
  apply simplexMap_ext
  intro i
  have hle : (s.toFun i).val ≤ 1 := Nat.lt_succ_iff.mp (s.toFun i).isLt
  change (if (s.toFun i).val ≤ 1 then s.toFun i else ⟨1, Nat.lt_succ_self 1⟩) = s.toFun i
  simp only [hle, ↓reduceIte]

private theorem minOne_comp {m n : Nat} (α : SimplexMap m n) (s t : SimplexMap n 1) :
    minOne (SimplexMap.comp s α) (SimplexMap.comp t α) =
      SimplexMap.comp (minOne s t) α := by
  apply simplexMap_ext
  intro i
  rfl

private theorem toZero_comp_any {n : Nat} (α : SimplexMap 0 n) :
    SimplexMap.comp (toZero n) α = SimplexMap.id 0 := by
  apply simplexMap_ext
  intro i
  exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm

private theorem vertex_strictMono {n : Nat} (v : Fin (n + 1)) :
    (SimplexMap.vertex v).IsStrictMono := by
  intro i j hij
  exfalso
  have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)
  have hj : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt)
  rw [hi, hj] at hij
  exact Nat.lt_irrefl 0 hij

private theorem strictMono_inj {m n : Nat} {α : SimplexMap m n} (hα : α.IsStrictMono)
    {i j : Fin (m + 1)} (h : α.toFun i = α.toFun j) : i = j := by
  apply Fin.ext
  by_cases hlt : i.val < j.val
  · exfalso
    have hlt' := hα i j hlt
    rw [h] at hlt'
    exact Nat.lt_irrefl _ hlt'
  · by_cases hgt : j.val < i.val
    · exfalso
      have hgt' := hα j i hgt
      rw [h] at hgt'
      exact Nat.lt_irrefl _ hgt'
    · exact Nat.le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt)

private theorem strictMono_comp {k m n : Nat} {g : SimplexMap m n} {f : SimplexMap k m}
    (hg : g.IsStrictMono) (hf : f.IsStrictMono) : (SimplexMap.comp g f).IsStrictMono := by
  intro i j hij
  exact hg (f.toFun i) (f.toFun j) (hf i j hij)

/-! ## Part 1: Unaugmentability Equivalence -/

private theorem cosimp_left_inv_toZero (D : CosimpSimpSet) {n : Nat} (α : SimplexMap 0 n)
    (k : Nat) (x : (D.obj 0).level k) :
    (D.map (toZero n)).app k ((D.map α).app k x) = x := by
  have h1 : SimpSetMap.comp (D.map (toZero n)) (D.map α) = SimpSetMap.id (D.obj 0) := by
    rw [← D.map_comp, toZero_comp_any, D.map_id]
  exact congrFun (congrFun (congrArg SimpSetMap.app h1) k) x

private theorem part1_unaugmentable_iff (D : CosimpSimpSet) :
    IsUnaugmentable D ↔ EmptyEqualizer D := by
  constructor
  · intro hun k x heq
    have h := hun k (Sum.inl x) (Sum.inr x) heq
    cases h
  · intro hemp k u v heq
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        dsimp only [Sum.elim] at heq
        have hxy := congrArg ((D.map (toZero 1)).app k) heq
        rw [cosimp_left_inv_toZero, cosimp_left_inv_toZero] at hxy
        exact congrArg Sum.inl hxy
      | inr y =>
        dsimp only [Sum.elim] at heq
        have hxy := congrArg ((D.map (toZero 1)).app k) heq
        rw [cosimp_left_inv_toZero, cosimp_left_inv_toZero] at hxy
        subst hxy
        exact False.elim (hemp k x heq)
    | inr x =>
      cases v with
      | inl y =>
        dsimp only [Sum.elim] at heq
        have hxy := congrArg ((D.map (toZero 1)).app k) heq
        rw [cosimp_left_inv_toZero, cosimp_left_inv_toZero] at hxy
        subst hxy
        exact False.elim (hemp k x heq.symm)
      | inr y =>
        dsimp only [Sum.elim] at heq
        have hxy := congrArg ((D.map (toZero 1)).app k) heq
        rw [cosimp_left_inv_toZero, cosimp_left_inv_toZero] at hxy
        exact congrArg Sum.inr hxy

/-! ## Part 2a: Representable Identification `Realize (stdSimplex n) D ≅ D.obj n` -/

private def realizeStdToObj (D : CosimpSimpSet) (n : Nat) :
    SimpSetMap (Realize (stdSimplex n) D) (D.obj n) where
  app := fun k =>
    Quot.lift
      (fun g => (D.map g.2.1).app k g.2.2)
      (fun _ _ h => by
        cases h with
        | step α σ u =>
          have hmc := D.map_comp σ α
          exact congrFun (congrFun (congrArg SimpSetMap.app hmc) k) u)
  nat := fun β q => by
    induction q using Quot.ind with
    | _ g => exact (D.map g.2.1).nat β g.2.2

private def objToRealizeStd (D : CosimpSimpSet) (n : Nat) :
    SimpSetMap (D.obj n) (Realize (stdSimplex n) D) where
  app := fun k u => Quot.mk (RealizeRel (stdSimplex n) D k) ⟨n, (SimplexMap.id n, u)⟩
  nat := fun _ _ => rfl

private def realizeStdIso (D : CosimpSimpSet) (n : Nat) :
    SimpSetIso (Realize (stdSimplex n) D) (D.obj n) where
  toFun := realizeStdToObj D n
  invFun := objToRealizeStd D n
  left_inv := by
    apply simpSetMap_ext
    intro k q
    induction q using Quot.ind with
    | _ g =>
      cases g with
      | mk m p =>
        cases p with
        | mk σ u =>
          exact (Quot.sound (RealizeRel.step (X := stdSimplex n) (D := D) (k := k)
            σ (SimplexMap.id n) u)).symm
  right_inv := by
    apply simpSetMap_ext
    intro k u
    change (D.map (SimplexMap.id n)).app k u = u
    rw [D.map_id]
    rfl

private theorem realizeStdIso_nat_left (D : CosimpSimpSet) {m n : Nat} (α : SimplexMap m n) :
    SimpSetMap.comp (realizeStdIso D n).toFun (realizeMapLeft (stdSimplexMap α) D) =
      SimpSetMap.comp (D.map α) (realizeStdIso D m).toFun := by
  apply simpSetMap_ext
  intro k q
  induction q using Quot.ind with
  | _ g =>
    exact congrFun (congrFun (congrArg SimpSetMap.app (D.map_comp α g.2.1)) k) g.2.2

private theorem realizeStdIso_nat_right {A B : CosimpSimpSet} (g : CosimpSimpMap A B) (n : Nat) :
    SimpSetMap.comp (realizeStdIso B n).toFun (realizeMapRight (stdSimplex n) g) =
      SimpSetMap.comp (g.app n) (realizeStdIso A n).toFun := by
  apply simpSetMap_ext
  intro k q
  induction q using Quot.ind with
  | _ p =>
    change (B.map p.2.1).app k ((g.app p.1).app k p.2.2) =
           (g.app n).app k ((A.map p.2.1).app k p.2.2)
    have hnat := g.nat p.2.1
    exact (congrFun (congrFun (congrArg SimpSetMap.app hnat) k) p.2.2).symm

/-! ## Part 2b: Constructive Epi-Mono Factorization in `Δ` & Latching Isomorphism -/

private structure EpiMonoFact {m n : Nat} (σ : SimplexMap m n) where
  rank : Nat
  epi : SimplexMap m rank
  mono : SimplexMap rank n
  epi_surj : Function.Surjective epi.toFun
  mono_strict : mono.IsStrictMono
  comp_eq : SimplexMap.comp mono epi = σ

private theorem epi_last_eq {m r : Nat} (ρ : SimplexMap m r) (hsurj : Function.Surjective ρ.toFun) :
    ρ.toFun ⟨m, Nat.lt_succ_self m⟩ = ⟨r, Nat.lt_succ_self r⟩ := by
  rcases hsurj ⟨r, Nat.lt_succ_self r⟩ with ⟨i, hi⟩
  have h1 : (ρ.toFun i).val ≤ (ρ.toFun ⟨m, Nat.lt_succ_self m⟩).val :=
    ρ.mono i ⟨m, Nat.lt_succ_self m⟩ (Nat.lt_succ_iff.mp i.isLt)
  rw [hi] at h1
  have h2 : (ρ.toFun ⟨m, Nat.lt_succ_self m⟩).val ≤ r :=
    Nat.lt_succ_iff.mp (ρ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt
  exact Fin.ext (Nat.le_antisymm h2 h1)

private def restrictInit {m n : Nat} (σ : SimplexMap (m + 1) n) : SimplexMap m n where
  toFun := fun i => σ.toFun ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 1))⟩
  mono := fun i j hij =>
    σ.mono ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 1))⟩
           ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (m + 1))⟩ hij

private def epiMonoFact : ∀ {m n : Nat} (σ : SimplexMap m n), EpiMonoFact σ
  | 0, _, σ =>
    { rank := 0
      epi := SimplexMap.id 0
      mono := σ
      epi_surj := fun y => ⟨y, rfl⟩
      mono_strict := fun i j hij => by
        exfalso
        have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)
        have hj : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt)
        rw [hi, hj] at hij
        exact Nat.lt_irrefl 0 hij
      comp_eq := rfl }
  | m + 1, n, σ =>
    let F := epiMonoFact (restrictInit σ)
    let r := F.rank
    let ρ := F.epi
    let ι := F.mono
    let hρ_last : ρ.toFun ⟨m, Nat.lt_succ_self m⟩ = ⟨r, Nat.lt_succ_self r⟩ :=
      epi_last_eq ρ F.epi_surj
    let hι_last : ι.toFun ⟨r, Nat.lt_succ_self r⟩ = σ.toFun ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ := by
      have hc := congrFun (congrArg SimplexMap.toFun F.comp_eq) ⟨m, Nat.lt_succ_self m⟩
      change ι.toFun (ρ.toFun ⟨m, Nat.lt_succ_self m⟩) = σ.toFun ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ at hc
      rw [hρ_last] at hc
      exact hc
    if heq : (σ.toFun ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩).val =
             (σ.toFun ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).val then
      { rank := r
        epi :=
          { toFun := fun i =>
              if hi : i.val < m + 1 then ρ.toFun ⟨i.val, hi⟩ else ⟨r, Nat.lt_succ_self r⟩
            mono := fun i j hij => by
              by_cases hi : i.val < m + 1 <;> by_cases hj : j.val < m + 1
              · simp only [hi, hj, ↓reduceDIte]; exact ρ.mono ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
              · simp only [hi, hj, ↓reduceDIte]
                exact Nat.lt_succ_iff.mp (ρ.toFun ⟨i.val, hi⟩).isLt
              · exfalso; exact hi (Nat.lt_of_le_of_lt hij hj)
              · simp only [hi, hj, ↓reduceDIte]; exact Nat.le_refl r }
        mono := ι
        epi_surj := fun y => by
          rcases F.epi_surj y with ⟨i, hi⟩
          refine ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 1))⟩, ?_⟩
          simp only [i.isLt, ↓reduceDIte]
          exact hi
        mono_strict := F.mono_strict
        comp_eq := by
          apply simplexMap_ext
          intro i
          change ι.toFun (if hi : i.val < m + 1 then ρ.toFun ⟨i.val, hi⟩ else ⟨r, Nat.lt_succ_self r⟩) =
                 σ.toFun i
          by_cases hi : i.val < m + 1
          · simp only [hi, ↓reduceDIte]
            exact congrFun (congrArg SimplexMap.toFun F.comp_eq) ⟨i.val, hi⟩
          · simp only [hi, ↓reduceDIte]
            have him : i.val = m + 1 :=
              Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp hi)
            have hi_eq : i = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext him
            rw [hi_eq, hι_last]
            exact Fin.ext heq }
    else
      have hlt : (σ.toFun ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩).val <
                 (σ.toFun ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).val :=
        Nat.lt_of_le_of_ne
          (σ.mono ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
                  ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ (Nat.le_succ m))
          heq
      { rank := r + 1
        epi :=
          { toFun := fun i =>
              if hi : i.val < m + 1 then
                ⟨(ρ.toFun ⟨i.val, hi⟩).val, Nat.lt_succ_of_lt (ρ.toFun ⟨i.val, hi⟩).isLt⟩
              else
                ⟨r + 1, Nat.lt_succ_self (r + 1)⟩
            mono := fun i j hij => by
              by_cases hi : i.val < m + 1 <;> by_cases hj : j.val < m + 1
              · simp only [hi, hj, ↓reduceDIte]; exact ρ.mono ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
              · simp only [hi, hj, ↓reduceDIte]
                exact Nat.le_trans (Nat.lt_succ_iff.mp (ρ.toFun ⟨i.val, hi⟩).isLt) (Nat.le_succ r)
              · exfalso; exact hi (Nat.lt_of_le_of_lt hij hj)
              · simp only [hi, hj, ↓reduceDIte]; exact Nat.le_refl (r + 1) }
        mono :=
          { toFun := fun j =>
              if hj : j.val < r + 1 then ι.toFun ⟨j.val, hj⟩
              else σ.toFun ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
            mono := fun j₁ j₂ hj => by
              by_cases h1 : j₁.val < r + 1 <;> by_cases h2 : j₂.val < r + 1
              · simp only [h1, h2, ↓reduceDIte]; exact ι.mono ⟨j₁.val, h1⟩ ⟨j₂.val, h2⟩ hj
              · simp only [h1, h2, ↓reduceDIte]
                have hle : (ι.toFun ⟨j₁.val, h1⟩).val ≤ (ι.toFun ⟨r, Nat.lt_succ_self r⟩).val :=
                  ι.mono ⟨j₁.val, h1⟩ ⟨r, Nat.lt_succ_self r⟩ (Nat.lt_succ_iff.mp h1)
                rw [hι_last] at hle
                exact Nat.le_trans hle (Nat.le_of_lt hlt)
              · exfalso; exact h1 (Nat.lt_of_le_of_lt hj h2)
              · simp only [h1, h2, ↓reduceDIte]; exact Nat.le_refl _ }
        epi_surj := fun y => by
          by_cases hy : y.val < r + 1
          · rcases F.epi_surj ⟨y.val, hy⟩ with ⟨i, hi⟩
            refine ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 1))⟩, ?_⟩
            simp only [i.isLt, ↓reduceDIte]
            exact Fin.ext (by change (ρ.toFun i).val = y.val; exact congrArg Fin.val hi)
          · refine ⟨⟨m + 1, Nat.lt_succ_self (m + 1)⟩, ?_⟩
            have hnot : ¬ (m + 1 < m + 1) := Nat.lt_irrefl (m + 1)
            simp only [hnot, ↓reduceDIte]
            exact Fin.ext (Nat.le_antisymm (Nat.not_lt.mp hy) (Nat.lt_succ_iff.mp y.isLt))
        mono_strict := fun j₁ j₂ hj => by
          by_cases h1 : j₁.val < r + 1 <;> by_cases h2 : j₂.val < r + 1
          · simp only [h1, h2, ↓reduceDIte]; exact F.mono_strict ⟨j₁.val, h1⟩ ⟨j₂.val, h2⟩ hj
          · simp only [h1, h2, ↓reduceDIte]
            have hle : (ι.toFun ⟨j₁.val, h1⟩).val ≤ (ι.toFun ⟨r, Nat.lt_succ_self r⟩).val :=
              ι.mono ⟨j₁.val, h1⟩ ⟨r, Nat.lt_succ_self r⟩ (Nat.lt_succ_iff.mp h1)
            rw [hι_last] at hle
            exact Nat.lt_of_le_of_lt hle hlt
          · exfalso; exact h1 (Nat.lt_trans hj h2)
          · exfalso
            have hj1 : j₁.val = r + 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp j₁.isLt) (Nat.not_lt.mp h1)
            have hj2 : j₂.val = r + 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp j₂.isLt) (Nat.not_lt.mp h2)
            rw [hj1, hj2] at hj
            exact Nat.lt_irrefl _ hj
        comp_eq := by
          apply simplexMap_ext
          intro i
          dsimp only [SimplexMap.comp]
          by_cases hi : i.val < m + 1
          · have hρlt : (ρ.toFun ⟨i.val, hi⟩).val < r + 1 := (ρ.toFun ⟨i.val, hi⟩).isLt
            simp only [hi, hρlt, ↓reduceDIte]
            exact congrFun (congrArg SimplexMap.toFun F.comp_eq) ⟨i.val, hi⟩
          · have hnot : ¬ (r + 1 < r + 1) := Nat.lt_irrefl (r + 1)
            simp only [hi, hnot, ↓reduceDIte]
            have him : i.val = m + 1 :=
              Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp hi)
            exact congrArg σ.toFun (Fin.ext him.symm) }

private theorem strictMono_eq_pointwise {r₁ r₂ n : Nat}
    {ι₁ : SimplexMap r₁ n} {ι₂ : SimplexMap r₂ n}
    (h₁ : ι₁.IsStrictMono) (h₂ : ι₂.IsStrictMono)
    (himg : ∀ y : Fin (n + 1), (∃ i : Fin (r₁ + 1), ι₁.toFun i = y) ↔
                               (∃ j : Fin (r₂ + 1), ι₂.toFun j = y)) :
    ∀ (k : Nat) (hk1 : k < r₁ + 1) (hk2 : k < r₂ + 1),
      ι₁.toFun ⟨k, hk1⟩ = ι₂.toFun ⟨k, hk2⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk1 hk2
    rcases (himg (ι₁.toFun ⟨0, hk1⟩)).mp ⟨⟨0, hk1⟩, rfl⟩ with ⟨j, hj⟩
    rcases (himg (ι₂.toFun ⟨0, hk2⟩)).mpr ⟨⟨0, hk2⟩, rfl⟩ with ⟨i, hi⟩
    have hle1 : (ι₂.toFun ⟨0, hk2⟩).val ≤ (ι₁.toFun ⟨0, hk1⟩).val := by
      rw [← hj]
      exact ι₂.mono ⟨0, hk2⟩ j (Nat.zero_le j.val)
    have hle2 : (ι₁.toFun ⟨0, hk1⟩).val ≤ (ι₂.toFun ⟨0, hk2⟩).val := by
      rw [← hi]
      exact ι₁.mono ⟨0, hk1⟩ i (Nat.zero_le i.val)
    exact Fin.ext (Nat.le_antisymm hle2 hle1)
  | succ k ih =>
    intro hk1 hk2
    have hprev := ih (Nat.lt_of_succ_lt hk1) (Nat.lt_of_succ_lt hk2)
    rcases (himg (ι₁.toFun ⟨k + 1, hk1⟩)).mp ⟨⟨k + 1, hk1⟩, rfl⟩ with ⟨j, hj⟩
    rcases (himg (ι₂.toFun ⟨k + 1, hk2⟩)).mpr ⟨⟨k + 1, hk2⟩, rfl⟩ with ⟨i, hi⟩
    have hj_ge : k + 1 ≤ j.val := by
      by_cases hjlt : j.val < k + 1
      · exfalso
        have hlt1 : (ι₁.toFun ⟨k, Nat.lt_of_succ_lt hk1⟩).val < (ι₁.toFun ⟨k + 1, hk1⟩).val :=
          h₁ ⟨k, Nat.lt_of_succ_lt hk1⟩ ⟨k + 1, hk1⟩ (Nat.lt_succ_self k)
        have hle2 : (ι₂.toFun j).val ≤ (ι₂.toFun ⟨k, Nat.lt_of_succ_lt hk2⟩).val :=
          ι₂.mono j ⟨k, Nat.lt_of_succ_lt hk2⟩ (Nat.lt_succ_iff.mp hjlt)
        rw [hj, ← hprev] at hle2
        exact Nat.not_lt.mpr hle2 hlt1
      · exact Nat.not_lt.mp hjlt
    have hi_ge : k + 1 ≤ i.val := by
      by_cases hilt : i.val < k + 1
      · exfalso
        have hlt2 : (ι₂.toFun ⟨k, Nat.lt_of_succ_lt hk2⟩).val < (ι₂.toFun ⟨k + 1, hk2⟩).val :=
          h₂ ⟨k, Nat.lt_of_succ_lt hk2⟩ ⟨k + 1, hk2⟩ (Nat.lt_succ_self k)
        have hle1 : (ι₁.toFun i).val ≤ (ι₁.toFun ⟨k, Nat.lt_of_succ_lt hk1⟩).val :=
          ι₁.mono i ⟨k, Nat.lt_of_succ_lt hk1⟩ (Nat.lt_succ_iff.mp hilt)
        rw [hi, hprev] at hle1
        exact Nat.not_lt.mpr hle1 hlt2
      · exact Nat.not_lt.mp hilt
    have hle1 : (ι₂.toFun ⟨k + 1, hk2⟩).val ≤ (ι₁.toFun ⟨k + 1, hk1⟩).val := by
      rw [← hj]; exact ι₂.mono ⟨k + 1, hk2⟩ j hj_ge
    have hle2 : (ι₁.toFun ⟨k + 1, hk1⟩).val ≤ (ι₂.toFun ⟨k + 1, hk2⟩).val := by
      rw [← hi]; exact ι₁.mono ⟨k + 1, hk1⟩ i hi_ge
    exact Fin.ext (Nat.le_antisymm hle2 hle1)

private theorem strictMono_rank_eq_of_same_image {r₁ r₂ n : Nat}
    {ι₁ : SimplexMap r₁ n} {ι₂ : SimplexMap r₂ n}
    (h₁ : ι₁.IsStrictMono) (h₂ : ι₂.IsStrictMono)
    (himg : ∀ y : Fin (n + 1), (∃ i : Fin (r₁ + 1), ι₁.toFun i = y) ↔
                               (∃ j : Fin (r₂ + 1), ι₂.toFun j = y)) :
    r₁ = r₂ := by
  have hpw := strictMono_eq_pointwise h₁ h₂ himg
  by_cases hlt : r₁ < r₂
  · exfalso
    have hlt2 : r₁ + 1 < r₂ + 1 := Nat.succ_lt_succ hlt
    rcases (himg (ι₂.toFun ⟨r₁ + 1, hlt2⟩)).mpr ⟨⟨r₁ + 1, hlt2⟩, rfl⟩ with ⟨i, hi⟩
    have hi2 : i.val < r₂ + 1 := Nat.lt_trans i.isLt hlt2
    have heq := hpw i.val i.isLt hi2
    rw [heq] at hi
    have hlt' := h₂ ⟨i.val, hi2⟩ ⟨r₁ + 1, hlt2⟩ i.isLt
    rw [hi] at hlt'
    exact Nat.lt_irrefl _ hlt'
  · by_cases hgt : r₂ < r₁
    · exfalso
      have hgt1 : r₂ + 1 < r₁ + 1 := Nat.succ_lt_succ hgt
      rcases (himg (ι₁.toFun ⟨r₂ + 1, hgt1⟩)).mp ⟨⟨r₂ + 1, hgt1⟩, rfl⟩ with ⟨j, hj⟩
      have hj1 : j.val < r₁ + 1 := Nat.lt_trans j.isLt hgt1
      have heq := hpw j.val hj1 j.isLt
      rw [← heq] at hj
      have hlt' := h₁ ⟨j.val, hj1⟩ ⟨r₂ + 1, hgt1⟩ j.isLt
      rw [hj] at hlt'
      exact Nat.lt_irrefl _ hlt'
    · exact Nat.le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt)

private theorem epiMonoFact_unique {m n : Nat} {σ : SimplexMap m n}
    (F₁ F₂ : EpiMonoFact σ) :
    ∃ _ : F₁.rank = F₂.rank,
      HEq F₁.mono F₂.mono ∧ HEq F₁.epi F₂.epi := by
  have himg : ∀ y : Fin (n + 1),
      (∃ i : Fin (F₁.rank + 1), F₁.mono.toFun i = y) ↔
      (∃ j : Fin (F₂.rank + 1), F₂.mono.toFun j = y) := by
    intro y
    constructor
    · rintro ⟨i, hi⟩
      rcases F₁.epi_surj i with ⟨a, ha⟩
      refine ⟨F₂.epi.toFun a, ?_⟩
      have h1 := congrFun (congrArg SimplexMap.toFun F₁.comp_eq) a
      have h2 := congrFun (congrArg SimplexMap.toFun F₂.comp_eq) a
      change F₁.mono.toFun (F₁.epi.toFun a) = σ.toFun a at h1
      change F₂.mono.toFun (F₂.epi.toFun a) = σ.toFun a at h2
      rw [h2, ← h1, ha, hi]
    · rintro ⟨j, hj⟩
      rcases F₂.epi_surj j with ⟨a, ha⟩
      refine ⟨F₁.epi.toFun a, ?_⟩
      have h1 := congrFun (congrArg SimplexMap.toFun F₁.comp_eq) a
      have h2 := congrFun (congrArg SimplexMap.toFun F₂.comp_eq) a
      change F₁.mono.toFun (F₁.epi.toFun a) = σ.toFun a at h1
      change F₂.mono.toFun (F₂.epi.toFun a) = σ.toFun a at h2
      rw [h1, ← h2, ha, hj]
  have hr : F₁.rank = F₂.rank :=
    strictMono_rank_eq_of_same_image F₁.mono_strict F₂.mono_strict himg
  cases F₁ with
  | mk r₁ epi₁ mono₁ es₁ ms₁ ce₁ =>
    cases F₂ with
    | mk r₂ epi₂ mono₂ es₂ ms₂ ce₂ =>
      dsimp only at hr himg
      subst hr
      have hm : mono₁ = mono₂ := by
        apply simplexMap_ext
        intro i
        exact strictMono_eq_pointwise ms₁ ms₂ himg i.val i.isLt i.isLt
      subst hm
      have he : epi₁ = epi₂ := by
        apply simplexMap_ext
        intro a
        apply strictMono_inj ms₁
        have h1 := congrFun (congrArg SimplexMap.toFun ce₁) a
        have h2 := congrFun (congrArg SimplexMap.toFun ce₂) a
        exact h1.trans h2.symm
      exact ⟨rfl, HEq.rfl, heq_of_eq he⟩

private theorem strictMono_val_ge {m n : Nat} {ι : SimplexMap m n} (hι : ι.IsStrictMono) :
    ∀ i : Fin (m + 1), i.val ≤ (ι.toFun i).val := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt := hι ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk)) hlt)

private theorem strictMono_self_eq_id {n : Nat} {ι : SimplexMap n n} (hι : ι.IsStrictMono) :
    ∀ i : Fin (n + 1), ι.toFun i = i := by
  have hle : ∀ d : Nat, ∀ i : Fin (n + 1), i.val + d = n → (ι.toFun i).val ≤ i.val := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hin : i.val = n := hi
      rw [hin]
      exact Nat.lt_succ_iff.mp (ι.toFun i).isLt
    | succ d ih =>
      intro i hi
      have hsucc : i.val + 1 < n + 1 := by
        have h1 : i.val + 1 ≤ n :=
          Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le d)) i.val) (Nat.le_of_eq hi)
        exact Nat.lt_succ_of_le h1
      have hlt := hι i ⟨i.val + 1, hsucc⟩ (Nat.lt_succ_self i.val)
      have hnext : (ι.toFun ⟨i.val + 1, hsucc⟩).val ≤ i.val + 1 :=
        ih ⟨i.val + 1, hsucc⟩ (by
          change (i.val + 1) + d = n
          rw [Nat.add_assoc, Nat.add_comm 1 d]
          exact hi)
      exact Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le hlt hnext)
  intro i
  apply Fin.ext
  exact Nat.le_antisymm
    (hle (n - i.val) i (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp i.isLt)))
    (strictMono_val_ge hι i)

private theorem rank_lt_of_not_surj {m n : Nat} {σ : SimplexMap m n}
    (hns : ¬ Function.Surjective σ.toFun) : (epiMonoFact σ).rank < n := by
  let F := epiMonoFact σ
  have hle : F.rank ≤ n := by
    have h1 := strictMono_val_ge F.mono_strict ⟨F.rank, Nat.lt_succ_self F.rank⟩
    exact Nat.le_trans h1 (Nat.lt_succ_iff.mp (F.mono.toFun ⟨F.rank, Nat.lt_succ_self F.rank⟩).isLt)
  apply Nat.lt_of_le_of_ne hle
  intro heq
  apply hns
  intro y
  have hmono_surj : ∀ {r : Nat} (ι : SimplexMap r n), ι.IsStrictMono → r = n →
      Function.Surjective ι.toFun := by
    intro r ι hι hr
    subst hr
    exact fun z => ⟨z, strictMono_self_eq_id hι z⟩
  rcases hmono_surj F.mono F.mono_strict heq y with ⟨j, hj⟩
  rcases F.epi_surj j with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have hc := congrFun (congrArg SimplexMap.toFun F.comp_eq) i
  change F.mono.toFun (F.epi.toFun i) = σ.toFun i at hc
  rw [← hc, hi, hj]

private theorem not_surj_of_strictMono_lt {m n : Nat} (hlt : m < n)
    {ι : SimplexMap m n} : ¬ Function.Surjective ι.toFun := by
  intro hsurj
  have hstep : ∀ k : Nat, (hk : k < n + 1) → ∃ i : Fin (m + 1), k ≤ i.val ∧ (ι.toFun i).val = k := by
    intro k
    induction k with
    | zero =>
      intro hk
      rcases hsurj ⟨0, hk⟩ with ⟨i, hi⟩
      exact ⟨i, Nat.zero_le i.val, congrArg Fin.val hi⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.lt_of_succ_lt hk) with ⟨i₁, hi₁, hval₁⟩
      rcases hsurj ⟨k + 1, hk⟩ with ⟨i₂, hi₂⟩
      have hgt : i₁.val < i₂.val := by
        by_cases hle : i₂.val ≤ i₁.val
        · exfalso
          have hm := ι.mono i₂ i₁ hle
          rw [congrArg Fin.val hi₂, hval₁] at hm
          exact Nat.not_lt.mpr hm (Nat.lt_succ_self k)
        · exact Nat.gt_of_not_le hle
      exact ⟨i₂, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hi₁ hgt), congrArg Fin.val hi₂⟩
  rcases hstep n (Nat.lt_succ_self n) with ⟨i, hi, _⟩
  exact Nat.not_lt.mpr (Nat.le_trans hi (Nat.lt_succ_iff.mp i.isLt)) hlt

private def boundaryToLatching (n : Nat) (D : CosimpSimpSet) :
    SimpSetMap (Realize (boundarySimplex n) D) (LatchingObj n D) where
  app := fun k =>
    Quot.lift
      (fun g =>
        let F := epiMonoFact g.2.1.1
        let ιSub : { ι : SimplexMap F.rank n // F.rank < n ∧ ι.IsStrictMono } :=
          ⟨F.mono, rank_lt_of_not_surj g.2.1.2, F.mono_strict⟩
        Quot.mk (LatchingRel n D k) ⟨F.rank, (ιSub, (D.map F.epi).app k g.2.2)⟩)
      (fun _ _ h => by
        cases h with
        | step α σSub u =>
          cases σSub with
          | mk σ hns =>
            let F₂ := epiMonoFact σ
            let Fmid := epiMonoFact (SimplexMap.comp F₂.epi α)
            let F₁_alt : EpiMonoFact (SimplexMap.comp σ α) :=
              { rank := Fmid.rank
                epi := Fmid.epi
                mono := SimplexMap.comp F₂.mono Fmid.mono
                epi_surj := Fmid.epi_surj
                mono_strict := strictMono_comp F₂.mono_strict Fmid.mono_strict
                comp_eq := by
                  have h1 : SimplexMap.comp (SimplexMap.comp F₂.mono Fmid.mono) Fmid.epi =
                            SimplexMap.comp F₂.mono (SimplexMap.comp Fmid.mono Fmid.epi) := rfl
                  rw [h1, Fmid.comp_eq]
                  have h2 : SimplexMap.comp F₂.mono (SimplexMap.comp F₂.epi α) =
                            SimplexMap.comp (SimplexMap.comp F₂.mono F₂.epi) α := rfl
                  rw [h2, F₂.comp_eq] }
            let F₁ := epiMonoFact (SimplexMap.comp σ α)
            have huniq := epiMonoFact_unique F₁ F₁_alt
            rcases huniq with ⟨hr, hmono, hepi⟩
            have hleft :
                Quot.mk (LatchingRel n D k)
                  ⟨F₁.rank, (⟨F₁.mono, rank_lt_of_not_surj ((boundarySimplex n).reindex α ⟨σ, hns⟩).2,
                              F₁.mono_strict⟩, (D.map F₁.epi).app k u)⟩ =
                Quot.mk (LatchingRel n D k)
                  ⟨F₁_alt.rank, (⟨F₁_alt.mono, rank_lt_of_not_surj ((boundarySimplex n).reindex α ⟨σ, hns⟩).2 |>
                                    fun h => hr ▸ h,
                                  F₁_alt.mono_strict⟩, (D.map F₁_alt.epi).app k u)⟩ := by
              have hgen :
                  ∀ {r₁ r₂ : Nat} (hr' : r₁ = r₂)
                    {ι₁ : SimplexMap r₁ n} {ι₂ : SimplexMap r₂ n}
                    {ρ₁ : SimplexMap _ r₁} {ρ₂ : SimplexMap _ r₂}
                    (hι : HEq ι₁ ι₂) (hρ : HEq ρ₁ ρ₂)
                    (h1 : r₁ < n ∧ ι₁.IsStrictMono) (h2 : r₂ < n ∧ ι₂.IsStrictMono),
                    (⟨r₁, (⟨ι₁, h1⟩, (D.map ρ₁).app k u)⟩ : LatchingGen n D k) =
                    ⟨r₂, (⟨ι₂, h2⟩, (D.map ρ₂).app k u)⟩ := by
                intro r₁ r₂ hr' ι₁ ι₂ ρ₁ ρ₂ hι hρ h1 h2
                subst hr'
                cases eq_of_heq hι
                cases eq_of_heq hρ
                rfl
              exact congrArg (Quot.mk (LatchingRel n D k))
                (hgen hr hmono hepi _ _)
            have hstep :=
              Quot.sound (LatchingRel.step (n := n) (D := D) (k := k)
                ⟨F₁_alt.mono, hr ▸ rank_lt_of_not_surj ((boundarySimplex n).reindex α ⟨σ, hns⟩).2,
                 F₁_alt.mono_strict⟩
                ⟨F₂.mono, rank_lt_of_not_surj hns, F₂.mono_strict⟩
                Fmid.mono Fmid.mono_strict rfl ((D.map Fmid.epi).app k u))
            have hmap : (D.map Fmid.mono).app k ((D.map Fmid.epi).app k u) =
                        (D.map F₂.epi).app k ((D.map α).app k u) := by
              have h1 : (D.map Fmid.mono).app k ((D.map Fmid.epi).app k u) =
                        (D.map (SimplexMap.comp Fmid.mono Fmid.epi)).app k u := by
                rw [D.map_comp]; rfl
              rw [h1, Fmid.comp_eq, D.map_comp]
              rfl
            rw [hmap] at hstep
            exact hleft.trans hstep)
  nat := fun β q => by
    induction q using Quot.ind with
    | _ g =>
      let F := epiMonoFact g.2.1.1
      let ιSub : { ι : SimplexMap F.rank n // F.rank < n ∧ ι.IsStrictMono } :=
        ⟨F.mono, rank_lt_of_not_surj g.2.1.2, F.mono_strict⟩
      exact congrArg (fun v => Quot.mk (LatchingRel n D _) ⟨F.rank, (ιSub, v)⟩)
        ((D.map F.epi).nat β g.2.2)

private def latchingToBoundary (n : Nat) (D : CosimpSimpSet) :
    SimpSetMap (LatchingObj n D) (Realize (boundarySimplex n) D) where
  app := fun k =>
    Quot.lift
      (fun g =>
        Quot.mk (RealizeRel (boundarySimplex n) D k)
          ⟨g.1, (⟨g.2.1.1, not_surj_of_strictMono_lt g.2.1.2.1⟩, g.2.2)⟩)
      (fun _ _ h => by
        cases h with
        | step ι₁ ι₂ α _ hcomp u =>
          have hsub : (boundarySimplex n).reindex α ⟨ι₂.1, not_surj_of_strictMono_lt ι₂.2.1⟩ =
                      ⟨ι₁.1, not_surj_of_strictMono_lt ι₁.2.1⟩ := by
            apply Subtype.ext
            exact hcomp
          rw [← hsub]
          exact Quot.sound (RealizeRel.step (X := boundarySimplex n) (D := D) (k := k)
            α ⟨ι₂.1, not_surj_of_strictMono_lt ι₂.2.1⟩ u))
  nat := fun _ q => by
    induction q using Quot.ind with
    | _ _ => rfl

private def boundaryLatchingIso (n : Nat) (D : CosimpSimpSet) :
    SimpSetIso (Realize (boundarySimplex n) D) (LatchingObj n D) where
  toFun := boundaryToLatching n D
  invFun := latchingToBoundary n D
  left_inv := by
    apply simpSetMap_ext
    intro k q
    induction q using Quot.ind with
    | _ g =>
      cases g with
      | mk m p =>
        cases p with
        | mk σSub u =>
          let F := epiMonoFact σSub.1
          have hsub : (boundarySimplex n).reindex F.epi
                        ⟨F.mono, not_surj_of_strictMono_lt (rank_lt_of_not_surj σSub.2)⟩ = σSub := by
            apply Subtype.ext
            exact F.comp_eq
          have hstep := Quot.sound (RealizeRel.step (X := boundarySimplex n) (D := D) (k := k)
            F.epi ⟨F.mono, not_surj_of_strictMono_lt (rank_lt_of_not_surj σSub.2)⟩ u)
          rw [hsub] at hstep
          exact hstep.symm
  right_inv := by
    apply simpSetMap_ext
    intro k q
    induction q using Quot.ind with
    | _ g =>
      cases g with
      | mk m p =>
        cases p with
        | mk ιSub u =>
          let F_id : EpiMonoFact ιSub.1 :=
            { rank := m
              epi := SimplexMap.id m
              mono := ιSub.1
              epi_surj := fun y => ⟨y, rfl⟩
              mono_strict := ιSub.2.2
              comp_eq := rfl }
          let F := epiMonoFact ιSub.1
          rcases epiMonoFact_unique F F_id with ⟨hr, hmono, hepi⟩
          have hgen :
              ∀ {r₁ r₂ : Nat} (hr' : r₁ = r₂)
                {ι₁ : SimplexMap r₁ n} {ι₂ : SimplexMap r₂ n}
                {ρ₁ : SimplexMap m r₁} {ρ₂ : SimplexMap m r₂}
                (hι : HEq ι₁ ι₂) (hρ : HEq ρ₁ ρ₂)
                (h1 : r₁ < n ∧ ι₁.IsStrictMono) (h2 : r₂ < n ∧ ι₂.IsStrictMono),
                (⟨r₁, (⟨ι₁, h1⟩, (D.map ρ₁).app k u)⟩ : LatchingGen n D k) =
                ⟨r₂, (⟨ι₂, h2⟩, (D.map ρ₂).app k u)⟩ := by
            intro r₁ r₂ hr' ι₁ ι₂ ρ₁ ρ₂ hι hρ h1 h2
            subst hr'
            cases eq_of_heq hι
            cases eq_of_heq hρ
            rfl
          have heq := congrArg (Quot.mk (LatchingRel n D k))
            (hgen hr hmono hepi ⟨hr.symm ▸ ιSub.2.1, F.mono_strict⟩ ιSub.2)
          exact heq.trans (by
            change Quot.mk (LatchingRel n D k) ⟨m, (ιSub, (D.map (SimplexMap.id m)).app k u)⟩ =
                   Quot.mk (LatchingRel n D k) ⟨m, (ιSub, u)⟩
            rw [D.map_id]
            rfl)

private theorem boundaryLatchingIso_comm (D : CosimpSimpSet) (n : Nat) :
    SimpSetMap.comp (latchingMap n D) (boundaryLatchingIso n D).toFun =
      SimpSetMap.comp (realizeStdIso D n).toFun (realizeMapLeft (boundaryIncl n) D) := by
  apply simpSetMap_ext
  intro k q
  induction q using Quot.ind with
  | _ g =>
    let F := epiMonoFact g.2.1.1
    change (D.map F.mono).app k ((D.map F.epi).app k g.2.2) = (D.map g.2.1.1).app k g.2.2
    have h1 : (D.map F.mono).app k ((D.map F.epi).app k g.2.2) =
              (D.map (SimplexMap.comp F.mono F.epi)).app k g.2.2 := by
      rw [D.map_comp]; rfl
    rw [h1, F.comp_eq]

/-! ## Part 3: Refutation (`sk0Simplex` & `d¹ : Δ⁰ ↪ Δ¹`) -/

private theorem sk0Simplex_unaugmentable : IsUnaugmentable sk0Simplex := by
  rw [part1_unaugmentable_iff]
  intro _ x heq
  have hx : x = ⟨0, Nat.zero_lt_one⟩ :=
    Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp x.isLt))
  rw [hx] at heq
  exact Nat.one_ne_zero (congrArg Fin.val heq)

private theorem sk0Simplex_reedyCofibrant : IsReedyCofibrant sk0Simplex := by
  intro n k a b hab
  cases n with
  | zero =>
    induction a using Quot.ind with
    | _ g => exact False.elim (Nat.not_lt_zero g.1 g.2.1.2.1)
  | succ n =>
    have hcanon : ∀ q : (LatchingObj (n + 1) sk0Simplex).level k,
        q = Quot.mk (LatchingRel (n + 1) sk0Simplex k)
              ⟨0, (⟨SimplexMap.vertex ((latchingMap (n + 1) sk0Simplex).app k q),
                    Nat.zero_lt_succ n,
                    vertex_strictMono _⟩,
                   ⟨0, Nat.zero_lt_one⟩)⟩ := by
      intro q
      induction q using Quot.ind with
      | _ g =>
        cases g with
        | mk m p =>
          cases p with
          | mk ιSub x =>
            have hcomp : SimplexMap.comp ιSub.1 (SimplexMap.vertex x) =
                         SimplexMap.vertex (ιSub.1.toFun x) := by
              apply simplexMap_ext
              intro i
              rfl
            have hstep := Quot.sound (LatchingRel.step (n := n + 1) (D := sk0Simplex) (k := k)
              ⟨SimplexMap.vertex (ιSub.1.toFun x), Nat.zero_lt_succ n, vertex_strictMono _⟩
              ιSub
              (SimplexMap.vertex x) (vertex_strictMono x) hcomp ⟨0, Nat.zero_lt_one⟩)
            exact hstep.symm
    rw [hcanon a, hcanon b, hab]

private theorem face1_isMono :
    IsMono (stdSimplexMap (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩)) := by
  intro k σ₁ σ₂ _
  apply simplexMap_ext
  intro i
  exact Fin.ext ((Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (σ₁.toFun i).isLt)).trans
                 (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (σ₂.toFun i).isLt)).symm)

private def face1HomotopyEquiv : SimpHomotopyEquiv (stdSimplex 0) (stdSimplex 1) where
  toFun := stdSimplexMap (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩)
  invFun := stdSimplexMap (toZero 1)
  left_homotopy :=
    { homotopy := fun k σ _ => σ
      nat := fun _ _ _ => rfl
      at_zero := fun _ σ => by
        apply simplexMap_ext
        intro i
        exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (σ.toFun i).isLt))
      at_one := fun _ _ => rfl }
  right_homotopy :=
    { homotopy := fun _ σ t => minOne σ t
      nat := fun α σ t => minOne_comp α σ t
      at_zero := fun _ σ =>
        (minOne_constZero σ).trans (by
          apply simplexMap_ext
          intro _
          rfl)
      at_one := fun _ σ => minOne_constOne σ }

private theorem pi0Map_comp {X Y Z : SimpSet} (g : SimpSetMap Y Z) (f : SimpSetMap X Y) :
    ∀ q : pi0 X, pi0Map (SimpSetMap.comp g f) q = pi0Map g (pi0Map f q) := by
  intro q
  induction q using Quot.ind with
  | _ x => rfl

private theorem pi0Map_id {X : SimpSet} (q : pi0 X) :
    pi0Map (SimpSetMap.id X) q = q := by
  induction q using Quot.ind with
  | _ x => rfl

private theorem pi0Map_homotopy {X Y : SimpSet} {f g : SimpSetMap X Y}
    (H : SimpHomotopy f g) (q : pi0 X) : pi0Map f q = pi0Map g q := by
  induction q using Quot.ind with
  | _ x =>
    apply Quot.sound
    refine ⟨H.homotopy 1 (X.reindex (toZero 1) x) (SimplexMap.id 1), ?_, ?_⟩
    · rw [← H.nat, ← X.reindex_comp, toZero_comp_any, X.reindex_id]
      have h0 : SimplexMap.comp (SimplexMap.id 1) (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩) =
                SimplexMap.constZero 0 := by
        apply simplexMap_ext; intro i
        have hi : i = ⟨0, Nat.zero_lt_one⟩ :=
          Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))
        rw [hi]; rfl
      rw [h0, H.at_zero]
    · rw [← H.nat, ← X.reindex_comp, toZero_comp_any, X.reindex_id]
      have h1 : SimplexMap.comp (SimplexMap.id 1) (SimplexMap.face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩) =
                SimplexMap.constOne 0 := by
        apply simplexMap_ext; intro i
        have hi : i = ⟨0, Nat.zero_lt_one⟩ :=
          Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))
        rw [hi]; rfl
      rw [h1, H.at_one]

private theorem pi0Map_bijective_of_homotopyEquiv {X Y : SimpSet} (h : SimpHomotopyEquiv X Y) :
    IsBijective (pi0Map h.toFun) := by
  have hl : ∀ x : pi0 X, pi0Map h.invFun (pi0Map h.toFun x) = x := by
    intro x
    rw [← pi0Map_comp, pi0Map_homotopy h.left_homotopy, pi0Map_id]
  have hr : ∀ y : pi0 Y, pi0Map h.toFun (pi0Map h.invFun y) = y := by
    intro y
    rw [← pi0Map_comp, pi0Map_homotopy h.right_homotopy, pi0Map_id]
  exact ⟨fun x₁ x₂ hx => by rw [← hl x₁, ← hl x₂, hx], fun y => ⟨pi0Map h.invFun y, hr y⟩⟩

private theorem pi0Map_bijective_of_iso {X Y : SimpSet} (e : SimpSetIso X Y) :
    IsBijective (pi0Map e.toFun) := by
  have hl : ∀ x : pi0 X, pi0Map e.invFun (pi0Map e.toFun x) = x := by
    intro x
    rw [← pi0Map_comp, e.left_inv, pi0Map_id]
  have hr : ∀ y : pi0 Y, pi0Map e.toFun (pi0Map e.invFun y) = y := by
    intro y
    rw [← pi0Map_comp, e.right_inv, pi0Map_id]
  exact ⟨fun x₁ x₂ hx => by rw [← hl x₁, ← hl x₂, hx], fun y => ⟨pi0Map e.invFun y, hr y⟩⟩

private theorem sk0_pi0_eval (n : Nat) :
    ∀ x y : Fin (n + 1),
      Quot.mk (SimpEdge (sk0Simplex.obj n)) x = Quot.mk (SimpEdge (sk0Simplex.obj n)) y →
      x = y := by
  intro x y h
  let proj : pi0 (sk0Simplex.obj n) → Fin (n + 1) :=
    Quot.lift (fun z => z) (fun a b ⟨e, ha, hb⟩ => ha.symm.trans hb)
  exact congrArg proj h

private theorem part3_not_pi0_bijective :
    ¬ IsBijective
        (pi0Map (realizeMapLeft (stdSimplexMap (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩))
                                sk0Simplex)) := by
  intro hbij
  let f := realizeMapLeft (stdSimplexMap (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩)) sk0Simplex
  let e0 := realizeStdIso sk0Simplex 0
  let e1 := realizeStdIso sk0Simplex 1
  have hnat := realizeStdIso_nat_left sk0Simplex (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩)
  -- Check surjectivity on the 1-vertex of sk0Simplex.obj 1
  have h1_surj := (pi0Map_bijective_of_iso e1).2
  rcases h1_surj (Quot.mk (SimpEdge (sk0Simplex.obj 1)) ⟨1, Nat.lt_succ_self 1⟩) with ⟨y, hy⟩
  rcases hbij.2 y with ⟨x, hx⟩
  have heq : pi0Map (sk0Simplex.map (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩))
               (pi0Map e0.toFun x) =
             Quot.mk (SimpEdge (sk0Simplex.obj 1)) ⟨1, Nat.lt_succ_self 1⟩ := by
    rw [← pi0Map_comp, ← hnat, pi0Map_comp, hx, hy]
  have h0_eq : ∀ q : pi0 (sk0Simplex.obj 0),
      pi0Map (sk0Simplex.map (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩)) q =
      Quot.mk (SimpEdge (sk0Simplex.obj 1)) ⟨0, Nat.zero_lt_succ 1⟩ := by
    intro q
    induction q using Quot.ind with
    | _ z =>
      have hz : z = ⟨0, Nat.zero_lt_one⟩ :=
        Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp z.isLt))
      rw [hz]
      rfl
  rw [h0_eq] at heq
  have h01 := sk0_pi0_eval 1 ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ heq
  exact Nat.zero_ne_one (congrArg Fin.val h01)

private theorem part3_not_homotopyEquiv :
    ¬ ∃ h : SimpHomotopyEquiv (Realize (stdSimplex 0) sk0Simplex)
                              (Realize (stdSimplex 1) sk0Simplex),
        h.toFun = realizeMapLeft (stdSimplexMap (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩))
                                 sk0Simplex := by
  rintro ⟨h, hto⟩
  have hbij := pi0Map_bijective_of_homotopyEquiv h
  rw [hto] at hbij
  exact part3_not_pi0_bijective hbij

/-! ## Part 4: Homotopical-Constancy Obstruction & Positive Contrast with `Δ•` -/

private theorem bijective_comp {α β γ : Type} {g : β → γ} {f : α → β}
    (hg : IsBijective g) (hf : IsBijective f) : IsBijective (fun x => g (f x)) :=
  ⟨fun x₁ x₂ h => hf.1 x₁ x₂ (hg.1 _ _ h),
   fun z =>
     let ⟨y, hy⟩ := hg.2 z
     let ⟨x, hx⟩ := hf.2 y
     ⟨x, by dsimp only; rw [hx, hy]⟩⟩

private theorem bijective_of_comp_right {α β γ : Type} {g : β → γ} {f : α → β}
    (hcomp : IsBijective (fun x => g (f x))) (hf : IsBijective f) : IsBijective g :=
  ⟨fun y₁ y₂ hy => by
     rcases hf.2 y₁ with ⟨x₁, rfl⟩
     rcases hf.2 y₂ with ⟨x₂, rfl⟩
     exact congrArg f (hcomp.1 x₁ x₂ hy),
   fun z =>
     let ⟨x, hx⟩ := hcomp.2 z
     ⟨f x, hx⟩⟩

private theorem part4_pi0_constancy (D : CosimpSimpSet)
    (hvert : ∀ (n : Nat) (v : Fin (n + 1)),
      IsBijective (pi0Map (realizeMapLeft (stdSimplexMap (SimplexMap.vertex v)) D)))
    {m n : Nat} (α : SimplexMap m n) : IsBijective (pi0Map (D.map α)) := by
  have hD_vert : ∀ (k : Nat) (v : Fin (k + 1)), IsBijective (pi0Map (D.map (SimplexMap.vertex v))) := by
    intro k v
    have hnat := realizeStdIso_nat_left D (SimplexMap.vertex v)
    have hcomp : IsBijective (fun q => pi0Map (D.map (SimplexMap.vertex v)) (pi0Map (realizeStdIso D 0).toFun q)) := by
      have heq : (fun q => pi0Map (D.map (SimplexMap.vertex v)) (pi0Map (realizeStdIso D 0).toFun q)) =
                 (fun q => pi0Map (realizeStdIso D k).toFun (pi0Map (realizeMapLeft (stdSimplexMap (SimplexMap.vertex v)) D) q)) := by
        funext q
        rw [← pi0Map_comp, ← hnat, pi0Map_comp]
      rw [heq]
      exact bijective_comp (pi0Map_bijective_of_iso (realizeStdIso D k)) (hvert k v)
    exact bijective_of_comp_right hcomp (pi0Map_bijective_of_iso (realizeStdIso D 0))
  let v0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  have hcomp_α : SimplexMap.comp α (SimplexMap.vertex v0) = SimplexMap.vertex (α.toFun v0) := by
    apply simplexMap_ext; intro i; rfl
  have hcomp_pi0 : (fun q => pi0Map (D.map α) (pi0Map (D.map (SimplexMap.vertex v0)) q)) =
                   pi0Map (D.map (SimplexMap.vertex (α.toFun v0))) := by
    funext q
    rw [← pi0Map_comp, ← D.map_comp, hcomp_α]
  have hbij_comp : IsBijective (fun q => pi0Map (D.map α) (pi0Map (D.map (SimplexMap.vertex v0)) q)) := by
    rw [hcomp_pi0]
    exact hD_vert n (α.toFun v0)
  exact bijective_of_comp_right hbij_comp (hD_vert m v0)

private theorem cosimpStdSimplex_unaugmentable : IsUnaugmentable cosimpStdSimplex := by
  rw [part1_unaugmentable_iff]
  intro k σ heq
  have h0 := congrFun (congrArg SimplexMap.toFun heq) ⟨0, Nat.zero_lt_succ k⟩
  have hσ : σ.toFun ⟨0, Nat.zero_lt_succ k⟩ = ⟨0, Nat.zero_lt_one⟩ :=
    Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (σ.toFun ⟨0, Nat.zero_lt_succ k⟩).isLt))
  change (SimplexMap.face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩).toFun (σ.toFun ⟨0, Nat.zero_lt_succ k⟩) =
         (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩).toFun (σ.toFun ⟨0, Nat.zero_lt_succ k⟩) at h0
  rw [hσ] at h0
  exact Nat.one_ne_zero (congrArg Fin.val h0)

private def realizeCosimpStdToSelf (X : SimpSet) :
    SimpSetMap (Realize X cosimpStdSimplex) X where
  app := fun _ =>
    Quot.lift
      (fun g => X.reindex g.2.2 g.2.1)
      (fun _ _ h => by
        cases h with
        | step α x σ =>
          exact (X.reindex_comp α σ x).symm)
  nat := fun β q => by
    induction q using Quot.ind with
    | _ g =>
      exact X.reindex_comp g.2.2 β g.2.1

private def selfToRealizeCosimpStd (X : SimpSet) :
    SimpSetMap X (Realize X cosimpStdSimplex) where
  app := fun k x => Quot.mk (RealizeRel X cosimpStdSimplex k) ⟨k, (x, SimplexMap.id k)⟩
  nat := fun {m n} β x => by
    exact Quot.sound (RealizeRel.step (X := X) (D := cosimpStdSimplex) (k := m)
      β x (SimplexMap.id m))

private def realizeCosimpStdIso (X : SimpSet) :
    SimpSetIso (Realize X cosimpStdSimplex) X where
  toFun := realizeCosimpStdToSelf X
  invFun := selfToRealizeCosimpStd X
  left_inv := by
    apply simpSetMap_ext
    intro k q
    induction q using Quot.ind with
    | _ g =>
      cases g with
      | mk n p =>
        cases p with
        | mk x σ =>
          exact Quot.sound (RealizeRel.step (X := X) (D := cosimpStdSimplex) (k := k)
            σ x (SimplexMap.id k))
  right_inv := by
    apply simpSetMap_ext
    intro k x
    exact X.reindex_id x

private theorem realizeCosimpStdIso_nat {X Y : SimpSet} (f : SimpSetMap X Y) :
    SimpSetMap.comp (realizeCosimpStdIso Y).toFun (realizeMapLeft f cosimpStdSimplex) =
      SimpSetMap.comp f (realizeCosimpStdIso X).toFun := by
  apply simpSetMap_ext
  intro k q
  induction q using Quot.ind with
  | _ g =>
    exact (f.nat g.2.2 g.2.1).symm

private theorem cosimpStdSimplex_reedyCofibrant : IsReedyCofibrant cosimpStdSimplex := by
  intro n k a b hab
  let bIso := boundaryLatchingIso n cosimpStdSimplex
  let rIso := realizeCosimpStdIso (boundarySimplex n)
  have hcomm := boundaryLatchingIso_comm cosimpStdSimplex n
  have hnat := realizeCosimpStdIso_nat (boundaryIncl n)
  have hstd_eq : (realizeStdIso cosimpStdSimplex n).toFun = (realizeCosimpStdIso (stdSimplex n)).toFun := by
    apply simpSetMap_ext
    intro j q
    induction q using Quot.ind with
    | _ g => rfl
  have hfull : SimpSetMap.comp (latchingMap n cosimpStdSimplex) bIso.toFun =
               SimpSetMap.comp (boundaryIncl n) rIso.toFun :=
    (hcomm.trans (congrArg (fun u => SimpSetMap.comp u (realizeMapLeft (boundaryIncl n) cosimpStdSimplex)) hstd_eq)).trans hnat
  have hinv_a : bIso.toFun.app k (bIso.invFun.app k a) = a :=
    congrFun (congrFun (congrArg SimpSetMap.app bIso.right_inv) k) a
  have hinv_b : bIso.toFun.app k (bIso.invFun.app k b) = b :=
    congrFun (congrFun (congrArg SimpSetMap.app bIso.right_inv) k) b
  have h1 : (boundaryIncl n).app k (rIso.toFun.app k (bIso.invFun.app k a)) =
            (boundaryIncl n).app k (rIso.toFun.app k (bIso.invFun.app k b)) := by
    have ha := congrFun (congrFun (congrArg SimpSetMap.app hfull) k) (bIso.invFun.app k a)
    have hb := congrFun (congrFun (congrArg SimpSetMap.app hfull) k) (bIso.invFun.app k b)
    change (latchingMap n cosimpStdSimplex).app k (bIso.toFun.app k (bIso.invFun.app k a)) =
           (boundaryIncl n).app k (rIso.toFun.app k (bIso.invFun.app k a)) at ha
    change (latchingMap n cosimpStdSimplex).app k (bIso.toFun.app k (bIso.invFun.app k b)) =
           (boundaryIncl n).app k (rIso.toFun.app k (bIso.invFun.app k b)) at hb
    rw [← ha, ← hb, hinv_a, hinv_b, hab]
  have h2 : rIso.toFun.app k (bIso.invFun.app k a) = rIso.toFun.app k (bIso.invFun.app k b) :=
    Subtype.ext h1
  have h3 : bIso.invFun.app k a = bIso.invFun.app k b := by
    have ha := congrFun (congrFun (congrArg SimpSetMap.app rIso.left_inv) k) (bIso.invFun.app k a)
    have hb := congrFun (congrFun (congrArg SimpSetMap.app rIso.left_inv) k) (bIso.invFun.app k b)
    change rIso.invFun.app k (rIso.toFun.app k (bIso.invFun.app k a)) = bIso.invFun.app k a at ha
    change rIso.invFun.app k (rIso.toFun.app k (bIso.invFun.app k b)) = bIso.invFun.app k b at hb
    rw [← ha, ← hb, h2]
  rw [← hinv_a, ← hinv_b, h3]

end OMA.S_mo_270440

open OMA.S_mo_270440 in
theorem OMA.solution : type_of% @OMA.S_mo_270440.main :=
  ⟨part1_unaugmentable_iff,
   ⟨realizeStdIso,
    fun D _ _ α => realizeStdIso_nat_left D α,
    fun g n => realizeStdIso_nat_right g n,
    fun D n => ⟨boundaryLatchingIso n D, boundaryLatchingIso_comm D n⟩⟩,
   ⟨sk0Simplex_unaugmentable,
    sk0Simplex_reedyCofibrant,
    face1_isMono,
    ⟨face1HomotopyEquiv, rfl⟩,
    part3_not_pi0_bijective,
    part3_not_homotopyEquiv⟩,
   ⟨fun D hv _ _ α => part4_pi0_constancy D hv α,
    cosimpStdSimplex_unaugmentable,
    cosimpStdSimplex_reedyCofibrant,
    ⟨realizeCosimpStdIso, fun f => realizeCosimpStdIso_nat f⟩⟩⟩
