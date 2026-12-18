import OMAStatements.S_mo_85772
import Mathlib.Tactic.Ring

namespace OMA.S_mo_85772

/-! ## Section 1: Simplicial Identities and Algebraic Tensor Calculus -/

private theorem neg_one_pow_succ {k : Type} [CommRing k] (m : ℕ) :
    (-1 : k) ^ (m + 1) = -((-1 : k) ^ m) := by
  rw [pow_succ]
  ring

private theorem neg_one_pow_add_cancel {k : Type} [CommRing k] (m : ℕ) (a : k) :
    (-1 : k) ^ m * a + (-1 : k) ^ (m + 1) * a = 0 := by
  rw [neg_one_pow_succ]
  ring

private theorem evalTensorList_cons {G k : Type} [CommRing k] {n : ℕ}
    (p : k × (Fin n → G → k)) (L : List (k × (Fin n → G → k))) (x : Fin n → G) :
    evalTensorList (p :: L) x = p.1 * pureTensor p.2 x + evalTensorList L x := rfl

private theorem evalTensorList_append {G k : Type} [CommRing k] {n : ℕ}
    (L₁ L₂ : List (k × (Fin n → G → k))) (x : Fin n → G) :
    evalTensorList (L₁ ++ L₂) x = evalTensorList L₁ x + evalTensorList L₂ x := by
  simp [evalTensorList, List.map_append, List.sum_append]

private theorem evalTensorList_smul {G k : Type} [CommRing k] {n : ℕ}
    (c : k) (L : List (k × (Fin n → G → k))) (x : Fin n → G) :
    evalTensorList (L.map (fun p => (c * p.1, p.2))) x = c * evalTensorList L x := by
  induction L with
  | nil => simp [evalTensorList]
  | cons p L ih =>
    simp only [List.map_cons, evalTensorList_cons, ih]
    ring

private theorem isAlgTensor_zero {G k : Type} [CommRing k] (A : (G → k) → Prop) (n : ℕ) :
    IsAlgTensor A n (fun _ => 0) :=
  ⟨[], fun _ h => (by cases h), funext fun _ => rfl⟩

private theorem isAlgTensor_add {G k : Type} [CommRing k] {A : (G → k) → Prop} {n : ℕ}
    {F₁ F₂ : (Fin n → G) → k} (h₁ : IsAlgTensor A n F₁) (h₂ : IsAlgTensor A n F₂) :
    IsAlgTensor A n (fun x => F₁ x + F₂ x) := by
  rcases h₁ with ⟨L₁, hL₁, rfl⟩
  rcases h₂ with ⟨L₂, hL₂, rfl⟩
  refine ⟨L₁ ++ L₂, ?_, funext fun x => (evalTensorList_append L₁ L₂ x).symm⟩
  intro p hp
  rcases List.mem_append.mp hp with hp₁ | hp₂
  · exact hL₁ p hp₁
  · exact hL₂ p hp₂

private theorem isAlgTensor_smul {G k : Type} [CommRing k] {A : (G → k) → Prop} {n : ℕ}
    (c : k) {F : (Fin n → G) → k} (h : IsAlgTensor A n F) :
    IsAlgTensor A n (fun x => c * F x) := by
  rcases h with ⟨L, hL, rfl⟩
  refine ⟨L.map (fun p => (c * p.1, p.2)), ?_, funext fun x => (evalTensorList_smul c L x).symm⟩
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  exact hL q hq

private theorem isAlgTensor_sub {G k : Type} [CommRing k] {A : (G → k) → Prop} {n : ℕ}
    {F₁ F₂ : (Fin n → G) → k} (h₁ : IsAlgTensor A n F₁) (h₂ : IsAlgTensor A n F₂) :
    IsAlgTensor A n (fun x => F₁ x - F₂ x) := by
  have h := isAlgTensor_add h₁ (isAlgTensor_smul (-1 : k) h₂)
  convert h using 1
  funext x
  ring

private theorem isAlgTensor_pure {G k : Type} [CommRing k] {A : (G → k) → Prop} {n : ℕ}
    (f : Fin n → G → k) (hf : ∀ j : Fin n, A (f j)) :
    IsAlgTensor A n (pureTensor f) := by
  refine ⟨[(1, f)], ?_, ?_⟩
  · intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact hf
  · funext x
    simp [evalTensorList]

private theorem isAlgTensor_fin_sum {G k : Type} [CommRing k] {A : (G → k) → Prop} {n m : ℕ}
    (F : Fin m → (Fin n → G) → k) (hF : ∀ i : Fin m, IsAlgTensor A n (F i)) :
    IsAlgTensor A n (fun x => ∑ i : Fin m, F i x) := by
  induction m with
  | zero =>
    simpa using isAlgTensor_zero A n
  | succ m ih =>
    have h0 := hF 0
    have hrest := ih (fun i => F i.succ) (fun i => hF i.succ)
    have hadd := isAlgTensor_add h0 hrest
    convert hadd using 1
    funext x
    exact Fin.sum_univ_succ (fun i => F i x)

private theorem isAlgTensor_const {G k : Type} [Group G] [CommRing k]
    (A : HopfCoordRing G k) (n : ℕ) (c : k) :
    IsAlgTensor A.mem n (fun _ => c) := by
  have h1 : IsAlgTensor A.mem n (pureTensor (fun (_ : Fin n) (_ : G) => (1 : k))) :=
    isAlgTensor_pure _ (fun _ => A.one_mem)
  have hc := isAlgTensor_smul c h1
  convert hc using 1
  funext x
  simp [pureTensor]

private theorem isAlgTensor_mul {G k : Type} [Group G] [CommRing k]
    (A : HopfCoordRing G k) {n : ℕ} {F₁ F₂ : (Fin n → G) → k}
    (h₁ : IsAlgTensor A.mem n F₁) (h₂ : IsAlgTensor A.mem n F₂) :
    IsAlgTensor A.mem n (fun x => F₁ x * F₂ x) := by
  rcases h₁ with ⟨L₁, hL₁, rfl⟩
  rcases h₂ with ⟨L₂, hL₂, rfl⟩
  induction L₁ with
  | nil =>
    have h0 := isAlgTensor_zero A.mem n
    convert h0 using 1
    funext x
    simp [evalTensorList]
  | cons p L₁ ih =>
    have hrest := ih (fun q hq => hL₁ q (List.mem_cons_of_mem p hq))
    have hp_mem : ∀ j, A.mem (p.2 j) := hL₁ p List.mem_cons_self
    have hhead : IsAlgTensor A.mem n (fun x => (p.1 * pureTensor p.2 x) * evalTensorList L₂ x) := by
      clear ih hrest hL₁ L₁
      induction L₂ with
      | nil =>
        have h0 := isAlgTensor_zero A.mem n
        convert h0 using 1
        funext x
        simp [evalTensorList]
      | cons q L₂ ih₂ =>
        have hq_mem : ∀ j, A.mem (q.2 j) := hL₂ q List.mem_cons_self
        have htail := ih₂ (fun r hr => hL₂ r (List.mem_cons_of_mem q hr))
        have hprod : IsAlgTensor A.mem n
            (fun x => (p.1 * q.1) * pureTensor (fun j t => p.2 j t * q.2 j t) x) :=
          isAlgTensor_smul (p.1 * q.1)
            (isAlgTensor_pure _ (fun j => A.mul_mem (hp_mem j) (hq_mem j)))
        have hsum := isAlgTensor_add hprod htail
        convert hsum using 1
        funext x
        simp only [evalTensorList_cons, pureTensor, Finset.prod_mul_distrib]
        ring
    have hsum := isAlgTensor_add hhead hrest
    convert hsum using 1
    funext x
    simp only [evalTensorList_cons]
    ring

private theorem isAlgTensor_fin_prod {G k : Type} [Group G] [CommRing k]
    (A : HopfCoordRing G k) {n m : ℕ}
    (F : Fin m → (Fin n → G) → k) (hF : ∀ i : Fin m, IsAlgTensor A.mem n (F i)) :
    IsAlgTensor A.mem n (fun x => ∏ i : Fin m, F i x) := by
  induction m with
  | zero =>
    simpa using isAlgTensor_const A n 1
  | succ m ih =>
    have h0 := hF 0
    have hrest := ih (fun i => F i.succ) (fun i => hF i.succ)
    have hmul := isAlgTensor_mul A h0 hrest
    convert hmul using 1
    funext x
    exact Fin.prod_univ_succ (fun i => F i x)

private theorem isAlgTensor_coord {G k : Type} [Group G] [CommRing k]
    (A : HopfCoordRing G k) {n : ℕ} (j : Fin n) {f : G → k} (hf : A.mem f) :
    IsAlgTensor A.mem n (fun x => f (x j)) := by
  let g : Fin n → G → k := fun i t => if i = j then f t else 1
  have hg : ∀ i : Fin n, A.mem (g i) := by
    intro i
    by_cases h : i = j
    · subst h; simpa [g] using hf
    · simpa [g, h] using A.one_mem
  have hp := isAlgTensor_pure g hg
  convert hp using 1
  funext x
  simp [pureTensor, g]

private theorem isAlgTensor_comp_succ {G k : Type} [Group G] [CommRing k]
    (A : HopfCoordRing G k) {n : ℕ} {F : (Fin n → G) → k} (hF : IsAlgTensor A.mem n F) :
    IsAlgTensor A.mem (n + 1) (fun x => F (fun j => x j.succ)) := by
  rcases hF with ⟨L, hL, rfl⟩
  induction L with
  | nil =>
    simpa [evalTensorList] using isAlgTensor_zero A.mem (n + 1)
  | cons p L ih =>
    have hp : IsAlgTensor A.mem (n + 1)
        (fun x => p.1 * pureTensor (Fin.cases (fun _ => (1 : k)) p.2) x) := by
      apply isAlgTensor_smul
      apply isAlgTensor_pure
      intro j
      refine Fin.cases ?_ ?_ j
      · simpa using A.one_mem
      · intro i
        simpa using hL p List.mem_cons_self i
    have htail := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
    have hsum := isAlgTensor_add hp htail
    convert hsum using 1
    funext x
    simp only [evalTensorList_cons, pureTensor, Fin.prod_univ_succ,
      Fin.cases_zero, Fin.cases_succ, one_mul]

private theorem isAlgTensor_comp_mul {G k : Type} [Group G] [CommRing k]
    (A : HopfCoordRing G k) {n : ℕ} {f : G → k} (hf : A.mem f)
    (u v : (Fin n → G) → G)
    (hu : ∀ g : G → k, A.mem g → IsAlgTensor A.mem n (fun x => g (u x)))
    (hv : ∀ g : G → k, A.mem g → IsAlgTensor A.mem n (fun x => g (v x))) :
    IsAlgTensor A.mem n (fun x => f (u x * v x)) := by
  rcases A.comul_mem hf with ⟨L, hL, hEq⟩
  have hpoint : ∀ x : Fin n → G,
      f (u x * v x) = evalTensorList L (Fin.cons (u x) (fun _ => v x)) := by
    intro x
    have := congrFun hEq (Fin.cons (u x) (fun _ => v x))
    simpa using this
  have hmain : IsAlgTensor A.mem n
      (fun x => evalTensorList L (Fin.cons (u x) (fun _ => v x))) := by
    clear hEq hpoint
    induction L with
    | nil =>
      simpa [evalTensorList] using isAlgTensor_zero A.mem n
    | cons p L ih =>
      have hp0 := hu (p.2 0) (hL p List.mem_cons_self 0)
      have hp1 := hv (p.2 1) (hL p List.mem_cons_self 1)
      have hhead := isAlgTensor_smul p.1 (isAlgTensor_mul A hp0 hp1)
      have htail := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
      have hsum := isAlgTensor_add hhead htail
      convert hsum using 1
      funext x
      simp [evalTensorList_cons, pureTensor, Fin.prod_univ_two]
  convert hmain using 1
  funext x
  exact hpoint x

/-! ## Section 2: Homogeneous Coboundary Properties (Part 1) -/

private theorem succAbove_succAbove_le {n : ℕ}
    (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : i.val ≤ j.val) (k : Fin (n + 1)) :
    i.succAbove (j.succAbove k) =
      j.succ.succAbove ((⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩ : Fin (n + 2)).succAbove k) := by
  ext
  simp only [Fin.succAbove]
  split_ifs
  all_goals (simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; try omega)

private theorem dHom_dHom {G k : Type} [CommRing k] {n : ℕ}
    (F : (Fin (n + 1) → G) → k) :
    dHom (dHom F) = fun _ => 0 := by
  funext x
  simp only [dHom, Finset.mul_sum]
  let T : Fin (n + 3) → Fin (n + 2) → k := fun i j =>
    (-1 : k) ^ i.val * ((-1 : k) ^ j.val * F (fun m => x (i.succAbove (j.succAbove m))))
  change ∑ i : Fin (n + 3), ∑ j : Fin (n + 2), T i j = 0
  let S : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ
  have hprod : ∑ i : Fin (n + 3), ∑ j : Fin (n + 2), T i j =
      ∑ p ∈ S, T p.1 p.2 := (Fintype.sum_prod_type (fun p => T p.1 p.2)).symm
  rw [hprod]
  let S₁ := S.filter (fun p => p.1.val ≤ p.2.val)
  let S₂ := S.filter (fun p => ¬ p.1.val ≤ p.2.val)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.1.val ≤ p.2.val)]
  change (∑ p ∈ S₁, T p.1 p.2) + (∑ p ∈ S₂, T p.1 p.2) = 0
  have hbij : ∑ p ∈ S₁, T p.1 p.2 = ∑ p ∈ S₂, -(T p.1 p.2) := by
    refine Finset.sum_nbij'
      (fun p => if h : p.1.val ≤ p.2.val then
        (p.2.succ, ⟨p.1.val, Nat.lt_of_le_of_lt h p.2.isLt⟩)
      else p)
      (fun q => if h : q.2.val < q.1.val then
        (q.2.castSucc, ⟨q.1.val - 1, by omega⟩)
      else q)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have h : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
      simp only [dif_pos h, S₂, Finset.mem_filter, S, Finset.mem_univ, true_and]
      show ¬ (p.2.val + 1 ≤ p.1.val)
      omega
    · intro q hq
      have h : q.2.val < q.1.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hq).2
      simp only [dif_pos h, S₁, Finset.mem_filter, S, Finset.mem_univ, true_and]
      show q.2.val ≤ q.1.val - 1
      omega
    · intro p hp
      have h : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
      have h2 : p.1.val < p.2.succ.val := Nat.lt_succ_of_le h
      simp only [dif_pos h, dif_pos h2]
      ext <;> simp
    · intro q hq
      have h : q.2.val < q.1.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hq).2
      have h2 : q.2.castSucc.val ≤ q.1.val - 1 := by simp; omega
      simp only [dif_pos h, dif_pos h2]
      ext
      · simp; omega
      · simp
    · intro p hp
      have h : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
      simp only [dif_pos h, T]
      have hcomp : (fun m => x (p.1.succAbove (p.2.succAbove m))) =
          (fun m => x (p.2.succ.succAbove
            ((⟨p.1.val, Nat.lt_of_le_of_lt h p.2.isLt⟩ : Fin (n + 2)).succAbove m))) := by
        funext m
        exact congrArg x (succAbove_succAbove_le p.1 p.2 h m)
      rw [hcomp, Fin.val_succ, neg_one_pow_succ]
      ring
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

private theorem pureTensor_insertOne {G k : Type} [CommRing k] {n : ℕ}
    (i : Fin (n + 2)) (f : Fin (n + 1) → G → k) (x : Fin (n + 2) → G) :
    pureTensor (insertOne i f) x = pureTensor f (fun j => x (i.succAbove j)) := by
  simp only [pureTensor, insertOne]
  rw [Fin.prod_univ_succAbove _ i]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private theorem dHom_pureTensor {G k : Type} [CommRing k] {n : ℕ}
    (f : Fin (n + 1) → G → k) (x : Fin (n + 2) → G) :
    dHom (pureTensor f) x =
      ∑ i : Fin (n + 2), ((-1 : k) ^ i.val) * pureTensor (insertOne i f) x := by
  simp only [dHom, pureTensor_insertOne]

private theorem dHom_isGInv {G k : Type} [Group G] [CommRing k] {n : ℕ}
    {F : (Fin (n + 1) → G) → k} (hF : IsGInv F) :
    IsGInv (dHom F) := by
  intro g x
  simp only [dHom]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hF g (fun j => x (i.succAbove j))]

private theorem dHom_isAlgTensor {G k : Type} [Group G] [CommRing k]
    (A : HopfCoordRing G k) {n : ℕ} {F : (Fin (n + 1) → G) → k}
    (hF : IsAlgTensor A.mem (n + 1) F) :
    IsAlgTensor A.mem (n + 2) (dHom F) := by
  rcases hF with ⟨L, hL, rfl⟩
  induction L with
  | nil =>
    have h0 := isAlgTensor_zero A.mem (n + 2)
    convert h0 using 1
    funext x
    simp [dHom, evalTensorList]
  | cons p L ih =>
    have htail := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
    have hhead : IsAlgTensor A.mem (n + 2)
        (fun x => ∑ i : Fin (n + 2), ((-1 : k) ^ i.val) * (p.1 * pureTensor (insertOne i p.2) x)) := by
      apply isAlgTensor_fin_sum
      intro i
      apply isAlgTensor_smul
      apply isAlgTensor_smul
      apply isAlgTensor_pure
      intro j
      refine Fin.succAboveCases i ?_ ?_ j
      · simpa [insertOne] using A.one_mem
      · intro m
        simpa [insertOne] using hL p List.mem_cons_self m
    have hsum := isAlgTensor_add hhead htail
    convert hsum using 1
    funext x
    simp only [dHom, evalTensorList_cons, pureTensor_insertOne, mul_add, Finset.sum_add_distrib]

private theorem dHom_acyclic_unrestricted {G k : Type} [Group G] [CommRing k]
    (A : HopfCoordRing G k) {n : ℕ} {F : (Fin (n + 2) → G) → k}
    (hF : IsAlgTensor A.mem (n + 2) F) (hcoc : dHom F = fun _ => 0) :
    ∃ H : (Fin (n + 1) → G) → k, IsAlgTensor A.mem (n + 1) H ∧ dHom H = F := by
  let H : (Fin (n + 1) → G) → k := fun x => F (Fin.cons 1 x)
  refine ⟨H, ?_, ?_⟩
  · rcases hF with ⟨L, hL, rfl⟩
    clear hcoc
    induction L with
    | nil =>
      simpa [H, evalTensorList] using isAlgTensor_zero A.mem (n + 1)
    | cons p L ih =>
      have hhead : IsAlgTensor A.mem (n + 1)
          (fun x => (p.1 * p.2 0 1) * pureTensor (fun j => p.2 j.succ) x) :=
        isAlgTensor_smul _ (isAlgTensor_pure _ (fun j => hL p List.mem_cons_self j.succ))
      have htail := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
      have hsum := isAlgTensor_add hhead htail
      convert hsum using 1
      funext x
      simp only [H, evalTensorList_cons, pureTensor, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
      ring
  · funext x
    have h0 := congrFun hcoc (Fin.cons 1 x)
    rw [dHom, Fin.sum_univ_succ] at h0
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.cons_succ] at h0
    have hsucc : ∀ i : Fin (n + 2),
        (fun j : Fin (n + 2) => (Fin.cons (α := fun _ => G) (1 : G) x) (i.succ.succAbove j)) =
          Fin.cons (α := fun _ => G) 1 (fun j : Fin (n + 1) => x (i.succAbove j)) := by
      intro i
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [Fin.succAbove_ne_zero_zero]
      · intro m
        simp [Fin.succ_succAbove_succ]
    simp only [hsucc, Fin.val_succ, neg_one_pow_succ, neg_mul, Finset.sum_neg_distrib] at h0
    change ∑ i : Fin (n + 2), ((-1 : k) ^ i.val) * F (Fin.cons 1 (fun j => x (i.succAbove j))) = F x
    rw [← sub_eq_add_neg] at h0
    exact (sub_eq_zero.mp h0).symm

/-! ## Section 3: Canonical Isomorphism with Inhomogeneous Hochschild Complex (Part 2) -/

private theorem partialProd_zero {G : Type} [Group G] {n : ℕ} (g : Fin n → G) :
    partialProd g 0 = 1 := by
  cases n <;> rfl

private theorem partialProd_succ {G : Type} [Group G] {n : ℕ}
    (g : Fin n → G) (j : Fin n) :
    partialProd g j.succ = partialProd g j.castSucc * g j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ ?_ j
    · change Fin.cases 1 (fun j => g 0 * partialProd (fun m => g m.succ) j) (0 : Fin (n + 1)).succ =
          partialProd g 0 * g 0
      rw [Fin.cases_succ, partialProd_zero, partialProd_zero, mul_one, one_mul]
    · intro m
      simp only [partialProd, Fin.cases_succ, Fin.castSucc_succ]
      rw [ih (fun r => g r.succ) m, mul_assoc]

private theorem isAlgTensor_comp_partialProd {G k : Type} [Group G] [CommRing k]
    (A : HopfCoordRing G k) {n : ℕ} {f : G → k} (hf : A.mem f) (m : Fin (n + 1)) :
    IsAlgTensor A.mem n (fun g => f (partialProd g m)) := by
  induction n generalizing f with
  | zero =>
    simpa [partialProd] using isAlgTensor_const A 0 (f 1)
  | succ n ih =>
    refine Fin.cases ?_ ?_ m
    · simpa [partialProd] using isAlgTensor_const A (n + 1) (f 1)
    · intro j
      simp only [partialProd, Fin.cases_succ]
      exact isAlgTensor_comp_mul A hf
        (fun g => g 0)
        (fun g => partialProd (fun r => g r.succ) j)
        (fun u hu => isAlgTensor_coord A 0 hu)
        (fun v hv => isAlgTensor_comp_succ A (ih hv j))

private theorem homToInh_isAlgTensor {G k : Type} [Group G] [CommRing k]
    (A : HopfCoordRing G k) {n : ℕ} {F : (Fin (n + 1) → G) → k}
    (hF : IsAlgTensor A.mem (n + 1) F) :
    IsAlgTensor A.mem n (homToInh F) := by
  rcases hF with ⟨L, hL, rfl⟩
  induction L with
  | nil =>
    convert isAlgTensor_zero A.mem n using 1
    funext _; rfl
  | cons p L ih =>
    have hhead : IsAlgTensor A.mem n
        (fun g => p.1 * ∏ j : Fin (n + 1), p.2 j (partialProd g j)) :=
      isAlgTensor_smul p.1
        (isAlgTensor_fin_prod A _ (fun j =>
          isAlgTensor_comp_partialProd A (hL p List.mem_cons_self j) j))
    have htail := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
    have hsum := isAlgTensor_add hhead htail
    convert hsum using 1
    funext g; rfl

private theorem inhToHom_isGInv {G k : Type} [Group G] {n : ℕ}
    (c : (Fin n → G) → k) :
    IsGInv (inhToHom c) := by
  intro g x
  simp only [inhToHom]
  congr 1
  funext j
  simp [mul_inv_rev, mul_assoc]

private theorem inhToHom_isAlgTensor {G k : Type} [Group G] [CommRing k]
    (A : HopfCoordRing G k) {n : ℕ} {c : (Fin n → G) → k}
    (hc : IsAlgTensor A.mem n c) :
    IsAlgTensor A.mem (n + 1) (inhToHom c) := by
  rcases hc with ⟨L, hL, rfl⟩
  induction L with
  | nil =>
    convert isAlgTensor_zero A.mem (n + 1) using 1
    funext _; rfl
  | cons p L ih =>
    have hhead : IsAlgTensor A.mem (n + 1)
        (fun x => p.1 * ∏ j : Fin n, p.2 j ((x j.castSucc)⁻¹ * x j.succ)) := by
      apply isAlgTensor_smul
      apply isAlgTensor_fin_prod A
      intro j
      exact isAlgTensor_comp_mul A (hL p List.mem_cons_self j)
        (fun x => (x j.castSucc)⁻¹)
        (fun x => x j.succ)
        (fun u hu => isAlgTensor_coord A j.castSucc (A.antipode_mem hu))
        (fun v hv => isAlgTensor_coord A j.succ hv)
    have htail := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
    have hsum := isAlgTensor_add hhead htail
    convert hsum using 1
    funext x; rfl

private theorem homToInh_inhToHom {G k : Type} [Group G] {n : ℕ}
    (c : (Fin n → G) → k) :
    homToInh (inhToHom c) = c := by
  funext g
  simp only [homToInh, inhToHom]
  congr 1
  funext j
  rw [partialProd_succ, inv_mul_cancel_left]

private theorem partialProd_ratios {G : Type} [Group G] {n : ℕ}
    (x : Fin (n + 1) → G) (m : Fin (n + 1)) :
    partialProd (fun j : Fin n => (x j.castSucc)⁻¹ * x j.succ) m = (x 0)⁻¹ * x m := by
  induction m using Fin.induction with
  | zero =>
    rw [partialProd_zero, inv_mul_cancel]
  | succ j ih =>
    rw [partialProd_succ, ih, mul_assoc, mul_inv_cancel_left]

private theorem inhToHom_homToInh {G k : Type} [Group G] {n : ℕ}
    {F : (Fin (n + 1) → G) → k} (hF : IsGInv F) :
    inhToHom (homToInh F) = F := by
  funext x
  simp only [inhToHom, homToInh]
  have h : partialProd (fun j : Fin n => (x j.castSucc)⁻¹ * x j.succ) =
      fun m => (x 0)⁻¹ * x m := funext (partialProd_ratios x)
  rw [h, hF (x 0)⁻¹ x]

private theorem partialProd_succAbove_zero {G : Type} [Group G] {n : ℕ}
    (g : Fin (n + 1) → G) (m : Fin (n + 1)) :
    partialProd g ((0 : Fin (n + 2)).succAbove m) =
      g 0 * partialProd (fun r => g r.succ) m := by
  simp [partialProd]

private theorem partialProd_succAbove_last {G : Type} [Group G] {n : ℕ}
    (g : Fin (n + 1) → G) (m : Fin (n + 1)) :
    partialProd g ((Fin.last (n + 1)).succAbove m) =
      partialProd (fun r => g r.castSucc) m := by
  rw [Fin.succAbove_last]
  induction m using Fin.induction with
  | zero => simp [partialProd_zero]
  | succ j ih =>
    rw [Fin.castSucc_succ, partialProd_succ, partialProd_succ, ih]

private theorem partialProd_succAbove_mid {G : Type} [Group G] {n : ℕ}
    (j : Fin n) (g : Fin (n + 1) → G) (m : Fin (n + 1)) :
    partialProd g (j.castSucc.succ.succAbove m) = partialProd (mergeFace j g) m := by
  induction m using Fin.induction with
  | zero =>
    have h0 : j.castSucc.succ.succAbove (0 : Fin (n + 1)) = 0 :=
      Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)
    rw [h0, partialProd_zero, partialProd_zero]
  | succ r ih =>
    rw [partialProd_succ, ← ih]
    by_cases hr : r.val < j.val
    · have h1 : j.castSucc.succ.succAbove r.castSucc = r.castSucc.castSucc := by
        ext; simp only [Fin.succAbove]; split_ifs; all_goals (simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; try omega)
      have h2 : j.castSucc.succ.succAbove r.succ = r.castSucc.succ := by
        ext; simp only [Fin.succAbove]; split_ifs; all_goals (simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; try omega)
      have hm : mergeFace j g r = g r.castSucc := by
        simp [mergeFace, hr]
      rw [h1, h2, hm, partialProd_succ]
    · by_cases heq : r.val = j.val
      · have hrj : r = j := Fin.ext heq
        subst hrj
        have h1 : r.castSucc.succ.succAbove r.castSucc = r.castSucc.castSucc := by
          ext; simp only [Fin.succAbove]; split_ifs; all_goals (simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; try omega)
        have h2 : r.castSucc.succ.succAbove r.succ = r.succ.succ := by
          ext; simp only [Fin.succAbove]; split_ifs; all_goals (simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; try omega)
        have hm : mergeFace r g r = g r.castSucc * g r.succ := by
          simp [mergeFace]
        rw [h1, h2, hm, partialProd_succ, Fin.castSucc_succ, partialProd_succ, mul_assoc]
      · have hgt : j.val < r.val := by omega
        have h1 : j.castSucc.succ.succAbove r.castSucc = r.succ.castSucc := by
          ext; simp only [Fin.succAbove]; split_ifs; all_goals (simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; try omega)
        have h2 : j.castSucc.succ.succAbove r.succ = r.succ.succ := by
          ext; simp only [Fin.succAbove]; split_ifs; all_goals (simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; try omega)
        have hm : mergeFace j g r = g r.succ := by
          simp [mergeFace, hr, heq]
        rw [h1, h2, hm, partialProd_succ]

private theorem homToInh_dHom {G k : Type} [Group G] [CommRing k] {n : ℕ}
    {F : (Fin (n + 1) → G) → k} (hF : IsGInv F) :
    homToInh (dHom F) = dInh (homToInh F) := by
  funext g
  simp only [homToInh, dHom, dInh]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : (-1 : k) ^ (0 : Fin (n + 2)).val *
      F (fun j => partialProd g ((0 : Fin (n + 2)).succAbove j)) =
      F (partialProd (fun m => g m.succ)) := by
    have hfun : (fun j => partialProd g ((0 : Fin (n + 2)).succAbove j)) =
        (fun j => g 0 * partialProd (fun m => g m.succ) j) :=
      funext (partialProd_succAbove_zero g)
    rw [hfun, hF (g 0) (partialProd (fun m => g m.succ))]
    simp
  have hlast : (-1 : k) ^ (Fin.last n).succ.val *
      F (fun j => partialProd g ((Fin.last n).succ.succAbove j)) =
      (-1 : k) ^ (n + 1) * F (partialProd (fun m => g m.castSucc)) := by
    have hlast_eq : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
    rw [hlast_eq]
    have hfun : (fun j => partialProd g ((Fin.last (n + 1)).succAbove j)) =
        partialProd (fun m => g m.castSucc) := funext (partialProd_succAbove_last g)
    rw [hfun]
    simp
  have hmid : ∑ j : Fin n,
      (-1 : k) ^ j.castSucc.succ.val *
        F (fun m => partialProd g (j.castSucc.succ.succAbove m)) =
      ∑ j : Fin n, (-1 : k) ^ (j.val + 1) * F (partialProd (mergeFace j g)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfun : (fun m => partialProd g (j.castSucc.succ.succAbove m)) =
        partialProd (mergeFace j g) := funext (partialProd_succAbove_mid j g)
    rw [hfun]
    simp
  rw [h0, hmid, hlast, add_assoc]

private theorem inhToHom_dInh {G k : Type} [Group G] [CommRing k] {n : ℕ}
    (c : (Fin n → G) → k) :
    inhToHom (dInh c) = dHom (inhToHom c) := by
  have hinv : IsGInv (inhToHom c) := inhToHom_isGInv c
  have h1 : dInh c = homToInh (dHom (inhToHom c)) := by
    rw [homToInh_dHom hinv, homToInh_inhToHom]
  rw [h1, inhToHom_homToInh (dHom_isGInv hinv)]

/-! ## Section 4: Univariate Polynomial Calculus (Shared by `𝔾_m` and `𝔾_a`) -/

private def polyAdd {k : Type} [CommRing k] : List k → List k → List k
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

private theorem evalPoly_add {k : Type} [CommRing k] (cs ds : List k) (x : Multiplicative k) :
    evalPoly (polyAdd cs ds) x = evalPoly cs x + evalPoly ds x := by
  induction cs generalizing ds with
  | nil => simp [polyAdd, evalPoly]
  | cons a cs ih =>
    cases ds with
    | nil => simp [polyAdd, evalPoly]
    | cons b ds =>
      simp only [polyAdd, evalPoly, ih]
      ring

private def polySmul {k : Type} [CommRing k] (c : k) (cs : List k) : List k :=
  cs.map (fun a => c * a)

private theorem evalPoly_smul {k : Type} [CommRing k] (c : k) (cs : List k) (x : Multiplicative k) :
    evalPoly (polySmul c cs) x = c * evalPoly cs x := by
  induction cs with
  | nil => simp [polySmul, evalPoly]
  | cons a cs ih =>
    simp only [polySmul, List.map_cons, evalPoly] at ih ⊢
    rw [ih]
    ring

private def polyMul {k : Type} [CommRing k] : List k → List k → List k
  | [], _ => []
  | a :: cs, ds => polyAdd (polySmul a ds) (0 :: polyMul cs ds)

private theorem evalPoly_mul {k : Type} [CommRing k] (cs ds : List k) (x : Multiplicative k) :
    evalPoly (polyMul cs ds) x = evalPoly cs x * evalPoly ds x := by
  induction cs with
  | nil => simp [polyMul, evalPoly]
  | cons a cs ih =>
    simp only [polyMul, evalPoly_add, evalPoly_smul, evalPoly, ih]
    ring

private def polyShift {k : Type} [CommRing k] (y : k) : List k → List k
  | [] => []
  | a :: cs => polyAdd [a] (polyMul [y, 1] (polyShift y cs))

private theorem evalPoly_shift {k : Type} [CommRing k] (y : k) (cs : List k) (x : Multiplicative k) :
    evalPoly (polyShift y cs) x = evalPoly cs (Multiplicative.ofAdd (Multiplicative.toAdd x + y)) := by
  induction cs with
  | nil => simp [polyShift, evalPoly]
  | cons a cs ih =>
    simp only [polyShift, evalPoly_add, evalPoly_mul, evalPoly, ih, toAdd_ofAdd]
    ring

private def polyNeg {k : Type} [CommRing k] : List k → List k
  | [] => []
  | a :: cs => a :: polySmul (-1 : k) (polyNeg cs)

private theorem evalPoly_neg {k : Type} [CommRing k] (cs : List k) (x : Multiplicative k) :
    evalPoly (polyNeg cs) x = evalPoly cs x⁻¹ := by
  induction cs with
  | nil => simp [polyNeg, evalPoly]
  | cons a cs ih =>
    simp only [polyNeg, evalPoly, evalPoly_smul, ih, toAdd_inv]
    ring

private theorem evalPoly_append {k : Type} [CommRing k] (cs ds : List k) (x : Multiplicative k) :
    evalPoly (cs ++ ds) x = evalPoly cs x + (Multiplicative.toAdd x) ^ cs.length * evalPoly ds x := by
  induction cs with
  | nil => simp [evalPoly]
  | cons a cs ih =>
    simp only [List.cons_append, evalPoly, ih, List.length_cons, pow_succ']
    ring

private theorem evalPoly_replicate_zero {k : Type} [CommRing k] (m : ℕ) (x : Multiplicative k) :
    evalPoly (List.replicate m (0 : k)) x = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, evalPoly, ih]

private theorem poly_vanish_of_nat_succ {k : Type} [Field k] [CharZero k] :
    ∀ (d : ℕ) (cs : List k), cs.length ≤ d →
      (∀ n : ℕ, evalPoly cs (Multiplicative.ofAdd ((n + 1 : ℕ) : k)) = 0) →
      ∀ c ∈ cs, c = 0 := by
  intro d
  induction d with
  | zero =>
    intro cs hlen _ c hc
    cases cs with
    | nil => cases hc
    | cons _ _ => simp at hlen
  | succ d ih =>
    intro cs hlen hzero
    cases cs with
    | nil => intro c hc; cases hc
    | cons a cs' =>
      cases hlast : cs'.reverse with
      | nil =>
        have hcs' : cs' = [] := by
          have := congrArg List.reverse hlast
          simpa using this
        subst hcs'
        have ha := hzero 0
        simp only [evalPoly, mul_zero, add_zero] at ha
        intro c hc
        rcases List.mem_singleton.mp hc with rfl
        exact ha
      | cons top revRest =>
        have hcs'_eq : cs' = revRest.reverse ++ [top] := by
          have := congrArg List.reverse hlast
          simpa using this
        have hlen_rev : (a :: revRest.reverse).length ≤ d := by
          have h1 : cs'.length = revRest.reverse.length + 1 := by
            rw [hcs'_eq, List.length_append]; simp
          simp only [List.length_cons] at hlen ⊢
          omega
        -- Forward difference ΔP(t) = P(t + 1) - P(t) has degree ≤ d with leading term (len * top) * t^d
        -- Compute explicit representation of ΔP(t) = (P(t+1) - P(t))
        -- Instead of computing polyShift's length, compute Δ(a :: cs') directly!
        let m := revRest.reverse.length + 1
        have hm_pos : (m : k) ≠ 0 := by
          have : m ≠ 0 := by omega
          exact Nat.cast_ne_zero.mpr this
        -- Write P(t) = Q(t) + top * t^m where Q = a :: revRest.reverse has length m ≤ d
        have hP_split : ∀ t : k,
            evalPoly (a :: cs') (Multiplicative.ofAdd t) =
              evalPoly (a :: revRest.reverse) (Multiplicative.ofAdd t) + top * t ^ m := by
          intro t
          have heq : (a :: cs') = (a :: revRest.reverse) ++ [top] := by
            simp [hcs'_eq]
          rw [heq, evalPoly_append]
          simp [evalPoly, m, mul_comm]
        -- Build explicit polynomial for (t + 1)^m - t^m of length ≤ m
        have hex_diff_pow : ∀ r : ℕ, ∃ ds : List k, ds.length ≤ r ∧
            (∀ t : k, evalPoly ds (Multiplicative.ofAdd t) = (t + 1) ^ r - t ^ r) ∧
            (∀ r' : ℕ, r = r' + 1 → ∃ rest : List k, ds = rest ++ [(r : k)] ∧ rest.length = r') := by
          intro r
          induction r with
          | zero =>
            refine ⟨[], le_refl 0, fun t => by simp [evalPoly], fun r' h => by omega⟩
          | succ r' ihr =>
            cases r' with
            | zero =>
              refine ⟨[1], le_refl 1, fun t => by simp [evalPoly], fun r0 h => ?_⟩
              have hr0 : r0 = 0 := by omega
              subst hr0
              exact ⟨[], by simp, rfl⟩
            | succ r'' =>
              rcases ihr with ⟨ds, hds_len, hds_eval, hds_top⟩
              rcases hds_top r'' rfl with ⟨rest, rfl, hrest_len⟩
              -- (t + 1)^(r'' + 2) - t^(r'' + 2) = t * ((t + 1)^(r'' + 1) - t^(r'' + 1)) + (t + 1)^(r'' + 1)
              -- = ((t + 1)^(r'' + 1) - t^(r'' + 1)) * (t + 1) + t^(r'' + 1)
              let term1 := 0 :: (rest ++ [((r'' + 1 : ℕ) : k)])
              let term2 := rest ++ [((r'' + 1 : ℕ) : k)]
              let term3 := List.replicate (r'' + 1) (0 : k) ++ [(1 : k)]
              let ds_new := polyAdd (polyAdd term1 term2) term3
              have hlen_add : ∀ (u v : List k), (polyAdd u v).length = max u.length v.length := by
                intro u
                induction u with
                | nil => intro v; simp [polyAdd]
                | cons x u ihu =>
                  intro v
                  cases v with
                  | nil => simp [polyAdd]
                  | cons y v =>
                    simp only [polyAdd, List.length_cons, ihu]
                    omega
              have hlen_t1 : term1.length = r'' + 2 := by
                simp [term1, List.length_append, hrest_len]
              have hlen_t2 : term2.length = r'' + 1 := by
                simp [term2, List.length_append, hrest_len]
              have hlen_t3 : term3.length = r'' + 2 := by
                simp [term3, List.length_append]
              have hlen_new : ds_new.length = r'' + 2 := by
                simp only [ds_new, hlen_add, hlen_t1, hlen_t2, hlen_t3]
                omega
              have heval_new : ∀ t : k,
                  evalPoly ds_new (Multiplicative.ofAdd t) = (t + 1) ^ (r'' + 2) - t ^ (r'' + 2) := by
                intro t
                simp only [ds_new, evalPoly_add]
                have ht1 : evalPoly term1 (Multiplicative.ofAdd t) =
                    t * ((t + 1) ^ (r'' + 1) - t ^ (r'' + 1)) := by
                  simp only [term1, evalPoly, toAdd_ofAdd, hds_eval t]
                  ring
                have ht2 : evalPoly term2 (Multiplicative.ofAdd t) =
                    (t + 1) ^ (r'' + 1) - t ^ (r'' + 1) := hds_eval t
                have ht3 : evalPoly term3 (Multiplicative.ofAdd t) = t ^ (r'' + 1) := by
                  simp [term3, evalPoly_append, evalPoly_replicate_zero, evalPoly]
                rw [ht1, ht2, ht3]
                rw [pow_succ, pow_succ]
                ring
              -- Check the last coefficient of ds_new is (r'' + 2 : k)
              have hlast_add : ∀ (u v : List k) (a b : k), u.length = v.length →
                  polyAdd (u ++ [a]) (v ++ [b]) = polyAdd u v ++ [a + b] := by
                intro u
                induction u with
                | nil =>
                  intro v a b hlv
                  cases v with
                  | nil => rfl
                  | cons _ _ => simp at hlv
                | cons x u ihu =>
                  intro v a b hlv
                  cases v with
                  | nil => simp at hlv
                  | cons y v =>
                    simp only [List.length_cons] at hlv
                    simp [List.cons_append, polyAdd, ihu v a b (by omega)]
              have hlast_add_shorter : ∀ (u v : List k) (a : k), v.length ≤ u.length →
                  polyAdd (u ++ [a]) v = polyAdd u v ++ [a] := by
                intro u
                induction u with
                | nil =>
                  intro v a hlv
                  cases v with
                  | nil => rfl
                  | cons _ _ => simp at hlv
                | cons x u ihu =>
                  intro v a hlv
                  cases v with
                  | nil => simp [polyAdd]
                  | cons y v =>
                    simp only [List.length_cons] at hlv
                    simp [List.cons_append, polyAdd, ihu v a (by omega)]
              have ht1_split : term1 = (0 :: rest) ++ [((r'' + 1 : ℕ) : k)] := rfl
              have hlen_0rest : (0 :: rest).length = r'' + 1 := by simp [hrest_len]
              have h12 : polyAdd term1 term2 =
                  polyAdd (0 :: rest) term2 ++ [((r'' + 1 : ℕ) : k)] := by
                rw [ht1_split]
                exact hlast_add_shorter (0 :: rest) term2 _ (by omega)
              have hlen_12 : (polyAdd (0 :: rest) term2).length = r'' + 1 := by
                rw [hlen_add, hlen_0rest, hlen_t2]; omega
              have hds_split : ds_new =
                  polyAdd (polyAdd (0 :: rest) term2) (List.replicate (r'' + 1) 0) ++
                    [(((r'' + 2 : ℕ) : k))] := by
                simp only [ds_new, h12, term3]
                rw [hlast_add _ _ _ _ (by simp [hlen_12])]
                congr 1
                congr 1
                push_cast
                ring
              refine ⟨ds_new, by omega, heval_new, fun r''' h => ?_⟩
              have hr''' : r''' = r'' + 1 := by omega
              subst hr'''
              refine ⟨polyAdd (polyAdd (0 :: rest) term2) (List.replicate (r'' + 1) 0), hds_split, ?_⟩
              rw [hlen_add, hlen_12, List.length_replicate]; omega
        -- Also express Q(t + 1) - Q(t) as a polynomial of length ≤ m - 1 = revRest.reverse.length
        have hex_diff_gen : ∀ (qs : List k), ∃ ds : List k, ds.length + 1 ≤ max qs.length 1 ∧
            ∀ t : k, evalPoly ds (Multiplicative.ofAdd t) =
              evalPoly qs (Multiplicative.ofAdd (t + 1)) - evalPoly qs (Multiplicative.ofAdd t) := by
          intro qs
          induction qs using List.reverseRecOn with
          | nil =>
            exact ⟨[], by simp, fun t => by simp [evalPoly]⟩
          | append_singleton qs b ihq =>
            rcases ihq with ⟨ds₁, hlen₁, heval₁⟩
            rcases hex_diff_pow qs.length with ⟨ds₂, hlen₂, heval₂, _⟩
            refine ⟨polyAdd ds₁ (polySmul b ds₂), ?_, ?_⟩
            · have hlen_add : ∀ (u v : List k), (polyAdd u v).length = max u.length v.length := by
                intro u; induction u with
                | nil => intro v; simp [polyAdd]
                | cons x u ihu =>
                  intro v; cases v with
                  | nil => simp [polyAdd]
                  | cons y v => simp only [polyAdd, List.length_cons, ihu]; omega
              rw [hlen_add]
              simp only [polySmul, List.length_map, List.length_append, List.length_singleton]
              omega
            · intro t
              rw [evalPoly_add, evalPoly_smul, heval₁ t, heval₂ t,
                evalPoly_append, evalPoly_append]
              simp only [evalPoly, toAdd_ofAdd, mul_zero, add_zero]
              ring
        rcases hex_diff_gen (a :: revRest.reverse) with ⟨dsQ, hlenQ, hevalQ⟩
        rcases hex_diff_pow m with ⟨dsM, _, hevalM, htopM⟩
        rcases htopM revRest.reverse.length rfl with ⟨restM, hdsM_eq, hlen_restM⟩
        let diffPoly := polyAdd dsQ (polySmul top dsM)
        have hdiff_zero : ∀ n : ℕ, evalPoly diffPoly (Multiplicative.ofAdd ((n + 1 : ℕ) : k)) = 0 := by
          intro n
          simp only [diffPoly, evalPoly_add, evalPoly_smul, hevalQ, hevalM]
          have h1 := hzero n
          have h2 := hzero (n + 1)
          rw [hP_split] at h1 h2
          have hcast : (((n + 1 + 1 : ℕ) : k)) = (((n + 1 : ℕ) : k)) + 1 := by
            push_cast; ring
          rw [hcast] at h2
          calc (evalPoly (a :: revRest.reverse) (Multiplicative.ofAdd (((n + 1 : ℕ) : k) + 1)) -
                evalPoly (a :: revRest.reverse) (Multiplicative.ofAdd ((n + 1 : ℕ) : k))) +
              top * ((((n + 1 : ℕ) : k) + 1) ^ m - ((n + 1 : ℕ) : k) ^ m)
              = (evalPoly (a :: revRest.reverse) (Multiplicative.ofAdd (((n + 1 : ℕ) : k) + 1)) +
                  top * (((n + 1 : ℕ) : k) + 1) ^ m) -
                (evalPoly (a :: revRest.reverse) (Multiplicative.ofAdd ((n + 1 : ℕ) : k)) +
                  top * ((n + 1 : ℕ) : k) ^ m) := by ring
            _ = 0 - 0 := by rw [h2, h1]
            _ = 0 := sub_self 0
        have hlen_add : ∀ (u v : List k), (polyAdd u v).length = max u.length v.length := by
          intro u; induction u with
          | nil => intro v; simp [polyAdd]
          | cons x u ihu =>
            intro v; cases v with
            | nil => simp [polyAdd]
            | cons y v => simp only [polyAdd, List.length_cons, ihu]; omega
        have hdiff_len : diffPoly.length ≤ d := by
          simp only [diffPoly, hlen_add, polySmul, List.length_map, hdsM_eq,
            List.length_append, List.length_singleton, hlen_restM]
          simp only [List.length_cons] at hlenQ hlen_rev
          omega
        have hall_diff := ih diffPoly hdiff_len hdiff_zero
        -- The last entry of diffPoly is top * (m : k)
        have htop_mem : top * (m : k) ∈ diffPoly := by
          have hlast_add_shorter_r : ∀ (u v : List k) (b : k), u.length ≤ v.length →
              polyAdd u (v ++ [b]) = polyAdd u v ++ [b] := by
            intro u; induction u with
            | nil => intro v b _; simp [polyAdd]
            | cons x u ihu =>
              intro v b huv
              cases v with
              | nil => simp at huv
              | cons y v =>
                simp only [List.length_cons] at huv
                simp [List.cons_append, polyAdd, ihu v b (by omega)]
          have hsmul_eq : polySmul top dsM = polySmul top restM ++ [top * (m : k)] := by
            simp [polySmul, hdsM_eq]
          have hlenQ_le : dsQ.length ≤ (polySmul top restM).length := by
            simp only [polySmul, List.length_map, hlen_restM]
            simp only [List.length_cons] at hlenQ
            omega
          have hdp : diffPoly = polyAdd dsQ (polySmul top restM) ++ [top * (m : k)] := by
            simp only [diffPoly, hsmul_eq]
            exact hlast_add_shorter_r dsQ (polySmul top restM) _ hlenQ_le
          rw [hdp]
          simp
        have htop_mul : top * (m : k) = 0 := hall_diff _ htop_mem
        have htop_zero : top = 0 := (mul_eq_zero.mp htop_mul).resolve_right hm_pos
        have hQ_zero : ∀ n : ℕ,
            evalPoly (a :: revRest.reverse) (Multiplicative.ofAdd ((n + 1 : ℕ) : k)) = 0 := by
          intro n
          have h1 := hzero n
          rw [hP_split, htop_zero, zero_mul, add_zero] at h1
          exact h1
        have hall_Q := ih (a :: revRest.reverse) hlen_rev hQ_zero
        intro c hc
        have hc' : c ∈ (a :: revRest.reverse) ++ [top] := by
          simpa [hcs'_eq] using hc
        rcases List.mem_append.mp hc' with hcQ | hcT
        · exact hall_Q c hcQ
        · rcases List.mem_singleton.mp hcT with rfl
          exact htop_zero

private def polyDeriv {k : Type} [CommRing k] : List k → List k
  | [] => []
  | _ :: cs => polyDerivAux 1 cs
where
  polyDerivAux : ℕ → List k → List k
    | _, [] => []
    | m, a :: cs => ((m : k) * a) :: polyDerivAux (m + 1) cs

private theorem evalPoly_derivAux_shift {k : Type} [CommRing k] (m : ℕ) (cs : List k)
    (x : Multiplicative k) :
    evalPoly (polyDeriv.polyDerivAux (m + 1) cs) x =
      evalPoly (polyDeriv.polyDerivAux m cs) x + evalPoly cs x := by
  induction cs generalizing m with
  | nil => simp [polyDeriv.polyDerivAux, evalPoly]
  | cons a cs ih =>
    simp only [polyDeriv.polyDerivAux, evalPoly, ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem evalPoly_deriv_cons {k : Type} [CommRing k] (a : k) (cs : List k)
    (x : Multiplicative k) :
    evalPoly (polyDeriv (a :: cs)) x =
      evalPoly cs x + Multiplicative.toAdd x * evalPoly (polyDeriv cs) x := by
  cases cs with
  | nil => simp [polyDeriv, polyDeriv.polyDerivAux, evalPoly]
  | cons b cs' =>
    simp only [polyDeriv, polyDeriv.polyDerivAux, evalPoly, evalPoly_derivAux_shift]
    ring

private theorem evalPoly_deriv_add {k : Type} [CommRing k] (cs ds : List k)
    (x : Multiplicative k) :
    evalPoly (polyDeriv (polyAdd cs ds)) x =
      evalPoly (polyDeriv cs) x + evalPoly (polyDeriv ds) x := by
  induction cs generalizing ds with
  | nil => simp [polyAdd, polyDeriv, evalPoly]
  | cons a cs ih =>
    cases ds with
    | nil => simp [polyAdd, polyDeriv, evalPoly]
    | cons b ds =>
      simp only [polyAdd, evalPoly_deriv_cons, evalPoly_add, ih]
      ring

private theorem evalPoly_deriv_smul {k : Type} [CommRing k] (c : k) (cs : List k)
    (x : Multiplicative k) :
    evalPoly (polyDeriv (polySmul c cs)) x = c * evalPoly (polyDeriv cs) x := by
  induction cs with
  | nil => simp [polySmul, polyDeriv, evalPoly]
  | cons a cs ih =>
    simp only [polySmul, List.map_cons, evalPoly_deriv_cons] at ih ⊢
    rw [ih, ← polySmul, evalPoly_smul]
    ring

private theorem evalPoly_deriv_mul {k : Type} [CommRing k] (cs ds : List k)
    (x : Multiplicative k) :
    evalPoly (polyDeriv (polyMul cs ds)) x =
      evalPoly (polyDeriv cs) x * evalPoly ds x +
        evalPoly cs x * evalPoly (polyDeriv ds) x := by
  induction cs with
  | nil => simp [polyMul, polyDeriv, evalPoly]
  | cons a cs ih =>
    simp only [polyMul, evalPoly_deriv_add, evalPoly_deriv_smul, evalPoly_deriv_cons,
      evalPoly_mul, evalPoly, ih]
    ring

private theorem evalPoly_deriv_shift {k : Type} [CommRing k] (y : k) (cs : List k)
    (x : Multiplicative k) :
    evalPoly (polyDeriv (polyShift y cs)) x =
      evalPoly (polyDeriv cs) (Multiplicative.ofAdd (Multiplicative.toAdd x + y)) := by
  induction cs with
  | nil => simp [polyShift, polyDeriv, evalPoly]
  | cons a cs ih =>
    have hda : evalPoly (polyDeriv [a]) x = 0 := by simp [polyDeriv, polyDeriv.polyDerivAux, evalPoly]
    have hdy : evalPoly (polyDeriv [y, 1]) x = 1 := by simp [polyDeriv, polyDeriv.polyDerivAux, evalPoly]
    have hey : evalPoly [y, 1] x = y + Multiplicative.toAdd x := by simp [evalPoly]
    rw [polyShift, evalPoly_deriv_add, evalPoly_deriv_mul, evalPoly_shift, ih,
      hda, hdy, hey, evalPoly_deriv_cons, toAdd_ofAdd]
    ring

private def polyInteg {k : Type} [Field k] (cs : List k) : List k :=
  0 :: polyIntegAux 1 cs
where
  polyIntegAux : ℕ → List k → List k
    | _, [] => []
    | m, a :: cs => (a / (m : k)) :: polyIntegAux (m + 1) cs

private theorem polyDeriv_polyIntegAux {k : Type} [Field k] [CharZero k] (m : ℕ) (hm : m ≠ 0)
    (cs : List k) :
    polyDeriv.polyDerivAux m (polyInteg.polyIntegAux m cs) = cs := by
  induction cs generalizing m with
  | nil => rfl
  | cons a cs ih =>
    simp only [polyInteg.polyIntegAux, polyDeriv.polyDerivAux]
    have hmz : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [mul_div_cancel₀ a hmz, ih (m + 1) (Nat.succ_ne_zero m)]

private theorem polyDeriv_polyInteg {k : Type} [Field k] [CharZero k] (cs : List k) :
    polyDeriv (polyInteg cs) = cs :=
  polyDeriv_polyIntegAux 1 one_ne_zero cs

private theorem evalPoly_const_of_deriv_zero {k : Type} [Field k] [CharZero k] (cs : List k)
    (hderiv : ∀ x : Multiplicative k, evalPoly (polyDeriv cs) x = 0) :
    ∀ x : Multiplicative k, evalPoly cs x = evalPoly cs 1 := by
  cases cs with
  | nil => intro x; rfl
  | cons a cs' =>
    have hall := poly_vanish_of_nat_succ (polyDeriv (a :: cs')).length (polyDeriv (a :: cs'))
      (le_refl _) (fun n => hderiv (Multiplicative.ofAdd ((n + 1 : ℕ) : k)))
    have hcs'_zero : ∀ (m : ℕ) (ds : List k), m ≠ 0 →
        (∀ c ∈ polyDeriv.polyDerivAux m ds, c = 0) →
        ∀ c ∈ ds, c = 0 := by
      intro m ds
      induction ds generalizing m with
      | nil => intro _ _ c hc; cases hc
      | cons b ds ih =>
        intro hm hmem c hc
        rcases List.mem_cons.mp hc with rfl | hcd
        · have hbm : (m : k) * c = 0 := hmem _ List.mem_cons_self
          exact (mul_eq_zero.mp hbm).resolve_left (Nat.cast_ne_zero.mpr hm)
        · exact ih (m + 1) (Nat.succ_ne_zero m)
            (fun d hd => hmem d (List.mem_cons_of_mem _ hd)) c hcd
    have hzero' : ∀ c ∈ cs', c = 0 := hcs'_zero 1 cs' one_ne_zero hall
    have heval_zero : ∀ (ds : List k), (∀ c ∈ ds, c = 0) → ∀ x : Multiplicative k, evalPoly ds x = 0 := by
      intro ds hds x
      induction ds with
      | nil => rfl
      | cons b ds ih =>
        simp [evalPoly, hds b List.mem_cons_self, ih (fun c hc => hds c (List.mem_cons_of_mem b hc))]
    intro x
    simp [evalPoly, heval_zero cs' hzero' x, heval_zero cs' hzero' 1]

private theorem evalPoly_deriv_eq_of_eval_eq {k : Type} [Field k] [CharZero k]
    (cs ds : List k) (heq : ∀ x : Multiplicative k, evalPoly cs x = evalPoly ds x) :
    ∀ x : Multiplicative k, evalPoly (polyDeriv cs) x = evalPoly (polyDeriv ds) x := by
  have hdiff : ∀ n : ℕ,
      evalPoly (polyAdd cs (polySmul (-1 : k) ds)) (Multiplicative.ofAdd ((n + 1 : ℕ) : k)) = 0 := by
    intro n
    rw [evalPoly_add, evalPoly_smul, heq]
    ring
  have hall := poly_vanish_of_nat_succ _ _ (le_refl _) hdiff
  have hderiv_zero : ∀ x : Multiplicative k,
      evalPoly (polyDeriv (polyAdd cs (polySmul (-1 : k) ds))) x = 0 := by
    intro x
    have haux : ∀ (m : ℕ) (es : List k), (∀ c ∈ es, c = 0) →
        evalPoly (polyDeriv.polyDerivAux m es) x = 0 := by
      intro m es
      induction es generalizing m with
      | nil => intro _; rfl
      | cons a es ih =>
        intro hes
        simp [polyDeriv.polyDerivAux, evalPoly, hes a List.mem_cons_self,
          ih (m + 1) (fun c hc => hes c (List.mem_cons_of_mem a hc))]
    cases h : polyAdd cs (polySmul (-1 : k) ds) with
    | nil => rfl
    | cons a es =>
      rw [h] at hall
      exact haux 1 es (fun c hc => hall c (List.mem_cons_of_mem a hc))
  intro x
  have h0 := hderiv_zero x
  rw [evalPoly_deriv_add, evalPoly_deriv_smul] at h0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)

/-! ## Section 5: Complete Cohomology of `𝔾_m = kˣ` (Part 3) -/

private def laurentConstTerm {k : Type} [Field k] (L : List (k × ℤ)) : k :=
  (L.map (fun p => if p.2 = 0 then p.1 else 0)).sum

private theorem laurentConstTerm_append {k : Type} [Field k] (L₁ L₂ : List (k × ℤ)) :
    laurentConstTerm (L₁ ++ L₂) = laurentConstTerm L₁ + laurentConstTerm L₂ := by
  simp [laurentConstTerm, List.map_append, List.sum_append]

private theorem laurentConstTerm_smul {k : Type} [Field k] (c : k) (L : List (k × ℤ)) :
    laurentConstTerm (L.map (fun p => (c * p.1, p.2))) = c * laurentConstTerm L := by
  induction L with
  | nil => simp [laurentConstTerm]
  | cons p L ih =>
    simp only [laurentConstTerm, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs <;> ring

private theorem evalLaurent_append {k : Type} [Field k] (L₁ L₂ : List (k × ℤ)) (x : kˣ) :
    evalLaurent (L₁ ++ L₂) x = evalLaurent L₁ x + evalLaurent L₂ x := by
  simp [evalLaurent, List.map_append, List.sum_append]

private theorem evalLaurent_smul {k : Type} [Field k] (c : k) (L : List (k × ℤ)) (x : kˣ) :
    evalLaurent (L.map (fun p => (c * p.1, p.2))) x = c * evalLaurent L x := by
  induction L with
  | nil => simp [evalLaurent]
  | cons p L ih =>
    simp only [evalLaurent, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private def laurentMinExp {k : Type} (L : List (k × ℤ)) : ℕ :=
  (L.map (fun p => (-p.2).toNat)).foldr max 0

private theorem laurentMinExp_le {k : Type} (L : List (k × ℤ)) :
    ∀ p ∈ L, 0 ≤ p.2 + (laurentMinExp L : ℤ) := by
  induction L with
  | nil => intro p hp; cases hp
  | cons q L ih =>
    intro p hp
    simp only [laurentMinExp, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | hpL
    · have h1 : (-p.2).toNat ≤ max (-p.2).toNat (laurentMinExp L) := le_max_left _ _
      omega
    · have h1 := ih p hpL
      have h2 : laurentMinExp L ≤ max (-q.2).toNat (laurentMinExp L) := le_max_right _ _
      simp only [laurentMinExp] at h1 h2
      omega

private def laurentToPoly {k : Type} [Field k] (M : ℕ) : List (k × ℤ) → List k
  | [] => []
  | (c, e) :: L =>
    polyAdd (List.replicate (e + M).toNat 0 ++ [c]) (laurentToPoly M L)

private theorem evalPoly_laurentToPoly {k : Type} [Field k] (M : ℕ) (L : List (k × ℤ))
    (hM : ∀ p ∈ L, 0 ≤ p.2 + (M : ℤ)) (x : kˣ) :
    evalPoly (laurentToPoly M L) (Multiplicative.ofAdd (x : k)) =
      ((x : k) ^ M) * evalLaurent L x := by
  induction L with
  | nil => simp [laurentToPoly, evalPoly, evalLaurent]
  | cons p L ih =>
    rcases p with ⟨c, e⟩
    have he : 0 ≤ e + (M : ℤ) := hM (c, e) List.mem_cons_self
    have htail := ih (fun q hq => hM q (List.mem_cons_of_mem _ hq))
    simp only [laurentToPoly, evalPoly_add, evalPoly_append, evalPoly_replicate_zero,
      evalPoly, toAdd_ofAdd, mul_zero, add_zero, zero_add, htail,
      evalLaurent, List.map_cons, List.sum_cons, List.length_replicate]
    have hpow : (x : k) ^ (e + (M : ℤ)).toNat = (x : k) ^ M * (x : k) ^ e := by
      have hcast : (((e + (M : ℤ)).toNat : ℤ)) = e + (M : ℤ) := Int.toNat_of_nonneg he
      rw [← zpow_natCast (x : k) (e + (M : ℤ)).toNat, hcast, add_comm,
        zpow_add₀ (Units.ne_zero x), zpow_natCast]
    rw [hpow]
    ring

private def listGetDZero {k : Type} [CommRing k] : List k → ℕ → k
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: cs, m + 1 => listGetDZero cs m

private theorem listGetDZero_add {k : Type} [CommRing k] (cs ds : List k) (m : ℕ) :
    listGetDZero (polyAdd cs ds) m = listGetDZero cs m + listGetDZero ds m := by
  induction cs generalizing ds m with
  | nil => simp [polyAdd, listGetDZero]
  | cons a cs ih =>
    cases ds with
    | nil => simp [polyAdd, listGetDZero]
    | cons b ds =>
      cases m with
      | zero => rfl
      | succ m => exact ih ds m

private theorem listGetDZero_monomial {k : Type} [CommRing k] (r m : ℕ) (c : k) :
    listGetDZero (List.replicate r 0 ++ [c]) m = if r = m then c else 0 := by
  induction r generalizing m with
  | zero =>
    cases m with
    | zero => simp [listGetDZero]
    | succ m => simp [listGetDZero]
  | succ r ih =>
    cases m with
    | zero => simp [List.replicate_succ, listGetDZero]
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, listGetDZero, ih m, Nat.succ.injEq]

private theorem listGetDZero_laurentToPoly {k : Type} [Field k] (M : ℕ) (L : List (k × ℤ))
    (hM : ∀ p ∈ L, 0 ≤ p.2 + (M : ℤ)) :
    listGetDZero (laurentToPoly M L) M = laurentConstTerm L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨c, e⟩
    have he : 0 ≤ e + (M : ℤ) := hM (c, e) List.mem_cons_self
    simp only [laurentToPoly, listGetDZero_add, listGetDZero_monomial,
      ih (fun q hq => hM q (List.mem_cons_of_mem _ hq)),
      laurentConstTerm, List.map_cons, List.sum_cons]
    have hiff : (e + (M : ℤ)).toNat = M ↔ e = 0 := by omega
    by_cases h : e = 0
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private theorem laurentConstTerm_eq_zero_of_eval_zero {k : Type} [Field k] [CharZero k]
    (L : List (k × ℤ)) (hzero : ∀ x : kˣ, evalLaurent L x = 0) :
    laurentConstTerm L = 0 := by
  let M := laurentMinExp L
  have hM : ∀ p ∈ L, 0 ≤ p.2 + (M : ℤ) := laurentMinExp_le L
  have hnat : ∀ n : ℕ, evalPoly (laurentToPoly M L) (Multiplicative.ofAdd ((n + 1 : ℕ) : k)) = 0 := by
    intro n
    have hne : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    let u : kˣ := Units.mk0 ((n + 1 : ℕ) : k) hne
    have h := evalPoly_laurentToPoly M L hM u
    rw [hzero u, mul_zero] at h
    exact h
  have hall := poly_vanish_of_nat_succ _ _ (le_refl _) hnat
  have hget : ∀ (cs : List k) (m : ℕ), (∀ c ∈ cs, c = 0) → listGetDZero cs m = 0 := by
    intro cs
    induction cs with
    | nil => intro _ _; rfl
    | cons a cs ih =>
      intro m hcs
      cases m with
      | zero => exact hcs a List.mem_cons_self
      | succ m => exact ih m (fun c hc => hcs c (List.mem_cons_of_mem a hc))
  rw [← listGetDZero_laurentToPoly M L hM]
  exact hget _ M hall

private theorem laurentConstTerm_eq_of_eval_eq {k : Type} [Field k] [CharZero k]
    (L₁ L₂ : List (k × ℤ)) (heq : ∀ x : kˣ, evalLaurent L₁ x = evalLaurent L₂ x) :
    laurentConstTerm L₁ = laurentConstTerm L₂ := by
  have h0 := laurentConstTerm_eq_zero_of_eval_zero (L₁ ++ L₂.map (fun p => (-p.1, p.2))) (by
    intro x
    rw [evalLaurent_append]
    have hneg : evalLaurent (L₂.map (fun p => (-p.1, p.2))) x = -evalLaurent L₂ x := by
      have := evalLaurent_smul (-1 : k) L₂ x
      simpa using this
    rw [hneg, heq x, add_neg_cancel])
  rw [laurentConstTerm_append] at h0
  have hneg : laurentConstTerm (L₂.map (fun p => (-p.1, p.2))) = -laurentConstTerm L₂ := by
    have := laurentConstTerm_smul (-1 : k) L₂
    simpa using this
  rw [hneg] at h0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)

private theorem laurentConstTerm_translate {k : Type} [Field k] [CharZero k]
    (g : kˣ) (L : List (k × ℤ)) :
    laurentConstTerm (L.map (fun p => (p.1 * (g : k) ^ p.2, p.2))) = laurentConstTerm L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [laurentConstTerm, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases h : p.2 = 0
    · simp [h]
    · simp [h]

private theorem evalLaurent_translate {k : Type} [Field k] (g : kˣ) (L : List (k × ℤ)) (x : kˣ) :
    evalLaurent (L.map (fun p => (p.1 * (g : k) ^ p.2, p.2))) x = evalLaurent L (g * x) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [evalLaurent, List.map_cons, List.sum_cons, Units.val_mul] at ih ⊢
    rw [ih, mul_zpow]
    ring

private def laurentHopfCoordRing (k : Type) [Field k] : HopfCoordRing kˣ k where
  mem := IsLaurentFn
  one_mem := ⟨[(1, 0)], funext fun _ => by simp [evalLaurent]⟩
  add_mem := by
    rintro f g ⟨L₁, rfl⟩ ⟨L₂, rfl⟩
    exact ⟨L₁ ++ L₂, funext fun x => (evalLaurent_append L₁ L₂ x).symm⟩
  mul_mem := by
    rintro f g ⟨L₁, rfl⟩ ⟨L₂, rfl⟩
    refine ⟨L₁.flatMap (fun p => L₂.map (fun q => (p.1 * q.1, p.2 + q.2))), ?_⟩
    funext x
    induction L₁ with
    | nil => simp [evalLaurent]
    | cons p L₁ ih =>
      have hhead : evalLaurent (L₂.map (fun q => (p.1 * q.1, p.2 + q.2))) x =
          (p.1 * (x : k) ^ p.2) * evalLaurent L₂ x := by
        clear ih L₁
        induction L₂ with
        | nil => simp [evalLaurent]
        | cons q L₂ ih₂ =>
          simp only [evalLaurent, List.map_cons, List.sum_cons] at ih₂ ⊢
          rw [ih₂, zpow_add₀ (Units.ne_zero x)]
          ring
      rw [List.flatMap_cons, evalLaurent_append, hhead, ← ih]
      simp only [evalLaurent, List.map_cons, List.sum_cons]
      ring
  smul_mem := by
    rintro c f ⟨L, rfl⟩
    exact ⟨L.map (fun p => (c * p.1, p.2)), funext fun x => (evalLaurent_smul c L x).symm⟩
  comul_mem := by
    rintro f ⟨L, rfl⟩
    induction L with
    | nil =>
      simpa [evalLaurent] using isAlgTensor_zero (IsLaurentFn (k := k)) 2
    | cons p L ih =>
      have hterm : IsAlgTensor (IsLaurentFn (k := k)) 2
          (fun x => p.1 * pureTensor (fun (_ : Fin 2) (t : kˣ) => (t : k) ^ p.2) x) := by
        apply isAlgTensor_smul
        apply isAlgTensor_pure
        intro _
        exact ⟨[(1, p.2)], funext fun t => by simp [evalLaurent]⟩
      have hsum := isAlgTensor_add hterm ih
      convert hsum using 1
      funext x
      simp only [evalLaurent, List.map_cons, List.sum_cons, pureTensor, Fin.prod_univ_two,
        Units.val_mul, mul_zpow]
  antipode_mem := by
    rintro f ⟨L, rfl⟩
    refine ⟨L.map (fun p => (p.1, -p.2)), funext fun x => ?_⟩
    induction L with
    | nil => simp [evalLaurent]
    | cons p L ih =>
      simp only [evalLaurent, List.map_cons, List.sum_cons, Units.val_inv_eq_inv_val] at ih ⊢
      rw [ih, inv_zpow, zpow_neg]

private theorem gm_h0 {k : Type} [Field k] (F : (Fin 1 → kˣ) → k) :
    (IsGInv F ∧ IsAlgTensor IsLaurentFn 1 F) ↔ (∃ c : k, F = fun _ => c) := by
  constructor
  · rintro ⟨hinv, _⟩
    refine ⟨F (fun _ => 1), funext fun x => ?_⟩
    have h := hinv (x 0)⁻¹ x
    have hfun : (fun j : Fin 1 => (x 0)⁻¹ * x j) = fun _ => 1 := by
      funext j
      rw [Fin.eq_zero j, inv_mul_cancel]
    rw [hfun] at h
    exact h.symm
  · rintro ⟨c, rfl⟩
    exact ⟨fun _ _ => rfl, isAlgTensor_const (laurentHopfCoordRing k) 1 c⟩

private theorem gm_h_ge_1 {k : Type} [Field k] [CharZero k] (n : ℕ)
    (F : (Fin (n + 2) → kˣ) → k) (hinv : IsGInv F)
    (halg : IsAlgTensor IsLaurentFn (n + 2) F) (hcoc : dHom F = fun _ => 0) :
    ∃ H : (Fin (n + 1) → kˣ) → k,
      IsGInv H ∧ IsAlgTensor IsLaurentFn (n + 1) H ∧ dHom H = F := by
  rcases halg with ⟨L, hL, rfl⟩
  -- For each term p ∈ L, extract a Laurent list for its 0-th coordinate p.2 0
  have hex_rep : ∀ L' : List (k × (Fin (n + 2) → kˣ → k)),
      (∀ p ∈ L', ∀ j : Fin (n + 2), IsLaurentFn (p.2 j)) →
      ∃ M : List (k × List (k × ℤ) × (Fin (n + 1) → kˣ → k)),
        (∀ q ∈ M, ∀ j : Fin (n + 1), IsLaurentFn (q.2.2 j)) ∧
        (∀ (y : kˣ) (x : Fin (n + 1) → kˣ),
          evalTensorList L' (Fin.cons y x) =
            (M.map (fun q => q.1 * evalLaurent q.2.1 y * pureTensor q.2.2 x)).sum) := by
    intro L'
    induction L' with
    | nil =>
      intro _
      exact ⟨[], fun _ h => (by cases h), fun _ _ => rfl⟩
    | cons p L' ih =>
      intro hL'
      rcases hL' p List.mem_cons_self 0 with ⟨Lp, hLp⟩
      rcases ih (fun q hq => hL' q (List.mem_cons_of_mem p hq)) with ⟨M, hM, hMeq⟩
      refine ⟨(p.1, Lp, fun j => p.2 j.succ) :: M, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqM
        · exact fun j => hL' p List.mem_cons_self j.succ
        · exact hM q hqM
      · intro y x
        simp only [evalTensorList_cons, List.map_cons, List.sum_cons, hMeq y x,
          pureTensor, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hLp]
        ring
  rcases hex_rep L hL with ⟨M, hM, hMeq⟩
  -- Define H by applying the Haar integral (laurentConstTerm) to the 0-th factor
  let H : (Fin (n + 1) → kˣ) → k := fun x =>
    (M.map (fun q => (q.1 * laurentConstTerm q.2.1) * pureTensor q.2.2 x)).sum
  -- For any fixed x, build the Laurent list representing y ↦ F(y, x)
  let sliceList : (Fin (n + 1) → kˣ) → List (k × ℤ) := fun x =>
    M.flatMap (fun q => q.2.1.map (fun r => ((q.1 * pureTensor q.2.2 x) * r.1, r.2)))
  have hslice_eval : ∀ (x : Fin (n + 1) → kˣ) (y : kˣ),
      evalLaurent (sliceList x) y = evalTensorList L (Fin.cons y x) := by
    intro x y
    rw [hMeq y x]
    clear hMeq hM hinv hcoc hL L
    induction M with
    | nil => rfl
    | cons q M ih =>
      simp only [sliceList, List.flatMap_cons, evalLaurent_append, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, evalLaurent_smul]
      ring
  have hslice_const : ∀ x : Fin (n + 1) → kˣ,
      laurentConstTerm (sliceList x) = H x := by
    intro x
    clear hslice_eval hMeq hM hinv hcoc hL L
    induction M with
    | nil => rfl
    | cons q M ih =>
      simp only [sliceList, H, List.flatMap_cons, laurentConstTerm_append,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, laurentConstTerm_smul]
      ring
  refine ⟨H, ?_, ?_, ?_⟩
  · -- G-invariance of H via translation invariance of laurentConstTerm
    intro g x
    rw [← hslice_const (fun j => g * x j), ← hslice_const x]
    rw [← laurentConstTerm_translate g⁻¹ (sliceList x)]
    apply laurentConstTerm_eq_of_eval_eq
    intro y
    rw [evalLaurent_translate, hslice_eval, hslice_eval]
    have hfun : Fin.cons (α := fun _ => kˣ) y (fun j => g * x j) =
        fun m => g * (Fin.cons (α := fun _ => kˣ) (g⁻¹ * y) x m) := by
      funext m
      refine Fin.cases ?_ ?_ m
      · simp
      · intro j; simp
    rw [hfun, hinv g]
  · -- Algebraic tensor membership of H
    refine ⟨M.map (fun q => (q.1 * laurentConstTerm q.2.1, q.2.2)), ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact hM q hq
    · funext x
      simp [H, evalTensorList, List.map_map, Function.comp_def]
  · -- dHom H = F by applying laurentConstTerm in y to dHom F (y, x) = 0
    funext x
    let rhsList : List (k × ℤ) :=
      (List.finRange (n + 2)).flatMap (fun i =>
        (sliceList (fun j => x (i.succAbove j))).map
          (fun r => (((-1 : k) ^ i.val) * r.1, r.2)))
    have hrhs_eval : ∀ y : kˣ,
        evalLaurent rhsList y =
          ∑ i : Fin (n + 2), ((-1 : k) ^ i.val) *
            evalTensorList L (Fin.cons y (fun j => x (i.succAbove j))) := by
      intro y
      have hfold : ∀ (l : List (Fin (n + 2))),
          evalLaurent (l.flatMap (fun i =>
            (sliceList (fun j => x (i.succAbove j))).map
              (fun r => (((-1 : k) ^ i.val) * r.1, r.2)))) y =
          (l.map (fun i => ((-1 : k) ^ i.val) *
            evalTensorList L (Fin.cons y (fun j => x (i.succAbove j))))).sum := by
        intro l
        induction l with
        | nil => rfl
        | cons i l ihl =>
          simp only [List.flatMap_cons, evalLaurent_append, evalLaurent_smul,
            hslice_eval, List.map_cons, List.sum_cons, ihl]
      rw [hfold (List.finRange (n + 2)), Fin.sum_univ_def]
    have hrhs_const : laurentConstTerm rhsList = dHom H x := by
      have hfold : ∀ (l : List (Fin (n + 2))),
          laurentConstTerm (l.flatMap (fun i =>
            (sliceList (fun j => x (i.succAbove j))).map
              (fun r => (((-1 : k) ^ i.val) * r.1, r.2)))) =
          (l.map (fun i => ((-1 : k) ^ i.val) * H (fun j => x (i.succAbove j)))).sum := by
        intro l
        induction l with
        | nil => rfl
        | cons i l ihl =>
          simp only [List.flatMap_cons, laurentConstTerm_append, laurentConstTerm_smul,
            hslice_const, List.map_cons, List.sum_cons, ihl]
      rw [hfold (List.finRange (n + 2))]
      simp only [dHom, Fin.sum_univ_def]
    have hconst_eval : ∀ y : kˣ,
        evalLaurent [(evalTensorList L x, 0)] y = evalLaurent rhsList y := by
      intro y
      rw [hrhs_eval y]
      have h0 := congrFun hcoc (Fin.cons y x)
      rw [dHom, Fin.sum_univ_succ] at h0
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.cons_succ] at h0
      have hsucc : ∀ i : Fin (n + 2),
          (fun j : Fin (n + 2) => (Fin.cons (α := fun _ => kˣ) y x) (i.succ.succAbove j)) =
            Fin.cons (α := fun _ => kˣ) y (fun j : Fin (n + 1) => x (i.succAbove j)) := by
        intro i; funext j
        refine Fin.cases ?_ ?_ j
        · simp [Fin.succAbove_ne_zero_zero]
        · intro m; simp [Fin.succ_succAbove_succ]
      simp only [hsucc, Fin.val_succ, neg_one_pow_succ, neg_mul, Finset.sum_neg_distrib] at h0
      rw [← sub_eq_add_neg] at h0
      have heq := sub_eq_zero.mp h0
      simpa [evalLaurent] using heq
    have hc := laurentConstTerm_eq_of_eval_eq [(evalTensorList L x, 0)] rhsList hconst_eval
    rw [hrhs_const] at hc
    simpa [laurentConstTerm] using hc.symm

/-! ## Section 6: Complete Cohomology of `𝔾_a = Multiplicative k` (Part 4) -/

private def gaHopfCoordRing (k : Type) [CommRing k] : HopfCoordRing (Multiplicative k) k where
  mem := IsPolyFn
  one_mem := ⟨[1], funext fun _ => by simp [evalPoly]⟩
  add_mem := by
    rintro f g ⟨cs, rfl⟩ ⟨ds, rfl⟩
    exact ⟨polyAdd cs ds, funext fun x => (evalPoly_add cs ds x).symm⟩
  mul_mem := by
    rintro f g ⟨cs, rfl⟩ ⟨ds, rfl⟩
    exact ⟨polyMul cs ds, funext fun x => (evalPoly_mul cs ds x).symm⟩
  smul_mem := by
    rintro c f ⟨cs, rfl⟩
    exact ⟨polySmul c cs, funext fun x => (evalPoly_smul c cs x).symm⟩
  comul_mem := by
    rintro f ⟨cs, rfl⟩
    induction cs with
    | nil =>
      simpa [evalPoly] using isAlgTensor_zero (IsPolyFn (k := k)) 2
    | cons a cs ih =>
      have ha : IsAlgTensor (IsPolyFn (k := k)) 2 (fun _ => a) := by
        have h1 : IsAlgTensor (IsPolyFn (k := k)) 2
            (fun x => a * pureTensor (fun (_ : Fin 2) (_ : Multiplicative k) => (1 : k)) x) :=
          isAlgTensor_smul a (isAlgTensor_pure _ (fun _ => ⟨[1], funext fun _ => by simp [evalPoly]⟩))
        convert h1 using 1
        funext x; simp [pureTensor]
      -- Multiply (x 0 + x 1) by evalPoly cs (x 0 * x 1) using polynomial closure directly
      have hmul_step : ∀ (g : (Fin 2 → Multiplicative k) → k),
          IsAlgTensor (IsPolyFn (k := k)) 2 g →
          IsAlgTensor (IsPolyFn (k := k)) 2
            (fun x => (Multiplicative.toAdd (x 0) + Multiplicative.toAdd (x 1)) * g x) := by
        rintro g ⟨L, hL, rfl⟩
        induction L with
        | nil =>
          have h0 := isAlgTensor_zero (IsPolyFn (k := k)) 2
          convert h0 using 1
          funext x; simp [evalTensorList]
        | cons p L ihL =>
          rcases hL p List.mem_cons_self 0 with ⟨c0, hc0⟩
          rcases hL p List.mem_cons_self 1 with ⟨c1, hc1⟩
          have h0_term : IsAlgTensor (IsPolyFn (k := k)) 2
              (fun x => p.1 * pureTensor ![fun t => Multiplicative.toAdd t * p.2 0 t, p.2 1] x) := by
            apply isAlgTensor_smul
            apply isAlgTensor_pure
            intro j
            refine Fin.cases ?_ (fun i => by rw [Fin.eq_zero i]; exact ⟨c1, hc1⟩) j
            exact ⟨0 :: c0, funext fun t => by simp [evalPoly, hc0]⟩
          have h1_term : IsAlgTensor (IsPolyFn (k := k)) 2
              (fun x => p.1 * pureTensor ![p.2 0, fun t => Multiplicative.toAdd t * p.2 1 t] x) := by
            apply isAlgTensor_smul
            apply isAlgTensor_pure
            intro j
            refine Fin.cases ?_ (fun i => by rw [Fin.eq_zero i]; exact ⟨0 :: c1, funext fun t => by simp [evalPoly, hc1]⟩) j
            exact ⟨c0, hc0⟩
          have htail := ihL (fun q hq => hL q (List.mem_cons_of_mem p hq))
          have hsum := isAlgTensor_add (isAlgTensor_add h0_term h1_term) htail
          convert hsum using 1
          funext x
          simp only [evalTensorList_cons, pureTensor, Fin.prod_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
      have hres := isAlgTensor_add ha (hmul_step _ ih)
      convert hres using 1
      funext x
      simp only [evalPoly, toAdd_mul]
  antipode_mem := by
    rintro f ⟨cs, rfl⟩
    exact ⟨polyNeg cs, funext fun x => (evalPoly_neg cs x).symm⟩

private theorem ga_h0 {k : Type} [CommRing k] (F : (Fin 1 → Multiplicative k) → k) :
    (IsGInv F ∧ IsAlgTensor IsPolyFn 1 F) ↔ (∃ c : k, F = fun _ => c) := by
  constructor
  · rintro ⟨hinv, _⟩
    refine ⟨F (fun _ => 1), funext fun x => ?_⟩
    have h := hinv (x 0)⁻¹ x
    have hfun : (fun j : Fin 1 => (x 0)⁻¹ * x j) = fun _ => 1 := by
      funext j; rw [Fin.eq_zero j, inv_mul_cancel]
    rw [hfun] at h
    exact h.symm
  · rintro ⟨c, rfl⟩
    exact ⟨fun _ _ => rfl, isAlgTensor_const (gaHopfCoordRing k) 1 c⟩

private theorem ga_canonical_cocycle_props {k : Type} [Field k] [CharZero k] :
    IsGInv (gaCanonicalCocycle (k := k)) ∧
    IsAlgTensor IsPolyFn 2 (gaCanonicalCocycle (k := k)) ∧
    dHom (gaCanonicalCocycle (k := k)) = (fun _ => 0) ∧
    (¬ ∃ H : (Fin 1 → Multiplicative k) → k,
      IsGInv H ∧ dHom H = gaCanonicalCocycle (k := k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g x
    simp only [gaCanonicalCocycle, toAdd_mul]
    ring
  · have h1 : IsAlgTensor (IsPolyFn (k := k)) 2
        (pureTensor ![fun _ => (1 : k), fun t => Multiplicative.toAdd t]) := by
      apply isAlgTensor_pure
      intro j
      refine Fin.cases ?_ (fun i => by rw [Fin.eq_zero i]; exact ⟨[0, 1], funext fun t => by simp [evalPoly]⟩) j
      exact ⟨[1], funext fun _ => by simp [evalPoly]⟩
    have h0 : IsAlgTensor (IsPolyFn (k := k)) 2
        (pureTensor ![fun t => Multiplicative.toAdd t, fun _ => (1 : k)]) := by
      apply isAlgTensor_pure
      intro j
      refine Fin.cases ?_ (fun i => by rw [Fin.eq_zero i]; exact ⟨[1], funext fun _ => by simp [evalPoly]⟩) j
      exact ⟨[0, 1], funext fun t => by simp [evalPoly]⟩
    have hsub := isAlgTensor_sub h1 h0
    convert hsub using 1
    funext x
    simp [gaCanonicalCocycle, pureTensor, Fin.prod_univ_two]
  · funext x
    change ∑ i : Fin 3, ((-1 : k) ^ i.val) * gaCanonicalCocycle (fun j => x (i.succAbove j)) = 0
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, pow_one, gaCanonicalCocycle]
    have h0 : (0 : Fin 3).succAbove 0 = 1 := rfl
    have h1 : (0 : Fin 3).succAbove 1 = 2 := rfl
    have h2 : (1 : Fin 3).succAbove 0 = 0 := rfl
    have h3 : (1 : Fin 3).succAbove 1 = 2 := rfl
    have h4 : (2 : Fin 3).succAbove 0 = 0 := rfl
    have h5 : (2 : Fin 3).succAbove 1 = 1 := rfl
    rw [h0, h1, h2, h3, h4, h5]
    ring
  · rintro ⟨H, hinv, hd⟩
    have hzero : dHom H = fun _ => 0 := by
      funext x
      change ∑ i : Fin 2, ((-1 : k) ^ i.val) * H (fun j => x (i.succAbove j)) = 0
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
      have ha : H (fun j => x ((0 : Fin 2).succAbove j)) = H (fun _ => 1) := by
        have := hinv (x 1)⁻¹ (fun j => x ((0 : Fin 2).succAbove j))
        have hfun : (fun j : Fin 1 => (x 1)⁻¹ * x ((0 : Fin 2).succAbove j)) = fun _ => 1 := by
          funext j; rw [Fin.eq_zero j]; exact inv_mul_cancel (x 1)
        rw [hfun] at this; exact this.symm
      have hb : H (fun j => x ((1 : Fin 2).succAbove j)) = H (fun _ => 1) := by
        have := hinv (x 0)⁻¹ (fun j => x ((1 : Fin 2).succAbove j))
        have hfun : (fun j : Fin 1 => (x 0)⁻¹ * x ((1 : Fin 2).succAbove j)) = fun _ => 1 := by
          funext j; rw [Fin.eq_zero j]; exact inv_mul_cancel (x 0)
        rw [hfun] at this; exact this.symm
      rw [ha, hb]
      ring
    have heval := congrFun (hzero.symm.trans hd) ![Multiplicative.ofAdd (0 : k), Multiplicative.ofAdd (1 : k)]
    simp [gaCanonicalCocycle] at heval

private theorem ga_h1_classify {k : Type} [Field k] [CharZero k]
    (F : (Fin 2 → Multiplicative k) → k) (hinv : IsGInv F)
    (halg : IsAlgTensor IsPolyFn 2 F) (hcoc : dHom F = fun _ => 0) :
    ∃! c : k, F = fun x => c * gaCanonicalCocycle x := by
  have hp_alg : IsAlgTensor IsPolyFn 1 (homToInh F) :=
    homToInh_isAlgTensor (gaHopfCoordRing k) halg
  have hp_coc : dInh (homToInh F) = fun _ => 0 := by
    rw [← homToInh_dHom hinv, hcoc]
    rfl
  -- Collapse 1-tensor to a single univariate polynomial cs
  have hex_poly : ∃ cs : List k, ∀ t : Multiplicative k,
      homToInh F (fun _ => t) = evalPoly cs t := by
    rcases hp_alg with ⟨L, hL, hEq⟩
    have hL_poly : ∀ L' : List (k × (Fin 1 → Multiplicative k → k)),
        (∀ p ∈ L', ∀ j : Fin 1, IsPolyFn (p.2 j)) →
        ∃ cs : List k, ∀ t : Multiplicative k,
          evalTensorList L' (fun _ => t) = evalPoly cs t := by
      intro L'
      induction L' with
      | nil => intro _; exact ⟨[], fun _ => rfl⟩
      | cons p L' ih =>
        intro hL'
        rcases hL' p List.mem_cons_self 0 with ⟨cp, hcp⟩
        rcases ih (fun q hq => hL' q (List.mem_cons_of_mem p hq)) with ⟨cs, hcs⟩
        refine ⟨polyAdd (polySmul p.1 cp) cs, fun t => ?_⟩
        simp [evalTensorList_cons, pureTensor, hcp, hcs, evalPoly_add, evalPoly_smul]
    rcases hL_poly L hL with ⟨cs, hcs⟩
    exact ⟨cs, fun t => by rw [hEq]; exact hcs t⟩
  rcases hex_poly with ⟨cs, hcs⟩
  have hadd_eq : ∀ u v : Multiplicative k,
      evalPoly cs (u * v) = evalPoly cs u + evalPoly cs v := by
    intro u v
    have h0 := congrFun hp_coc ![u, v]
    simp only [dInh, Fin.sum_univ_one, Fin.val_zero] at h0
    have ha : (fun m : Fin 1 => (![u, v] : Fin 2 → Multiplicative k) m.succ) = fun _ => v := by
      funext m; rw [Fin.eq_zero m]; rfl
    have hb : mergeFace (0 : Fin 1) ![u, v] = fun _ => u * v := by
      funext m; rw [Fin.eq_zero m]; simp [mergeFace]
    have hc : (fun m : Fin 1 => (![u, v] : Fin 2 → Multiplicative k) m.castSucc) = fun _ => u := by
      funext m; rw [Fin.eq_zero m]; rfl
    rw [ha, hb, hc, hcs, hcs, hcs] at h0
    have heq := eq_of_sub_eq_zero (by
      calc evalPoly cs (u * v) - (evalPoly cs u + evalPoly cs v)
          = -(evalPoly cs v + (-1 : k) ^ (0 + 1) * evalPoly cs (u * v) + (-1 : k) ^ (1 + 1) * evalPoly cs u) := by ring
        _ = 0 := by rw [h0, neg_zero])
    exact heq
  have hzero0 : evalPoly cs 1 = 0 := by
    have h := hadd_eq 1 1
    simp only [mul_one] at h
    exact eq_of_sub_eq_zero (by
      calc evalPoly cs 1 - 0 = (evalPoly cs 1 + evalPoly cs 1) - evalPoly cs 1 := by ring
        _ = evalPoly cs 1 - evalPoly cs 1 := by rw [← h]
        _ = 0 := sub_self _)
  -- Differentiate y ↦ evalPoly cs (x + y) = evalPoly cs x + evalPoly cs y at y = 0
  let c : k := evalPoly (polyDeriv cs) 1
  have hderiv_const : ∀ x : Multiplicative k, evalPoly (polyDeriv cs) x = c := by
    intro x
    have hshift_eq : ∀ y : Multiplicative k,
        evalPoly (polyShift (Multiplicative.toAdd x) cs) y =
          evalPoly (polyAdd [evalPoly cs x] cs) y := by
      intro y
      rw [evalPoly_shift, evalPoly_add]
      have hmul : Multiplicative.ofAdd (Multiplicative.toAdd y + Multiplicative.toAdd x) = x * y := by
        rw [add_comm]
        rfl
      rw [hmul, hadd_eq x y]
      simp [evalPoly]
    have hd := evalPoly_deriv_eq_of_eval_eq _ _ hshift_eq 1
    rw [evalPoly_deriv_shift, evalPoly_deriv_add] at hd
    have hx_eq : Multiplicative.ofAdd (Multiplicative.toAdd (1 : Multiplicative k) +
        Multiplicative.toAdd x) = x := by
      simp
    rw [hx_eq] at hd
    have hz : evalPoly (polyDeriv [evalPoly cs x]) 1 = 0 := by
      simp [polyDeriv, polyDeriv.polyDerivAux, evalPoly]
    rw [hz, zero_add] at hd
    exact hd
  have hlin : ∀ t : Multiplicative k, evalPoly cs t = c * Multiplicative.toAdd t := by
    have hdiff_deriv : ∀ t : Multiplicative k,
        evalPoly (polyDeriv (polyAdd cs [0, -c])) t = 0 := by
      intro t
      rw [evalPoly_deriv_add, hderiv_const t]
      simp [polyDeriv, polyDeriv.polyDerivAux, evalPoly]
    have hconst := evalPoly_const_of_deriv_zero _ hdiff_deriv
    intro t
    have ht := hconst t
    rw [evalPoly_add, evalPoly_add, hzero0] at ht
    simp only [evalPoly, toAdd_one, mul_zero, zero_mul, add_zero, zero_add] at ht
    calc evalPoly cs t = (evalPoly cs t + Multiplicative.toAdd t * -c) + c * Multiplicative.toAdd t := by ring
      _ = 0 + c * Multiplicative.toAdd t := by rw [ht]
      _ = c * Multiplicative.toAdd t := zero_add _
  refine ⟨c, ?_, ?_⟩
  · have hback := inhToHom_homToInh hinv
    rw [← hback]
    funext x
    simp only [inhToHom, gaCanonicalCocycle]
    have hfun : (fun j : Fin 1 => (x j.castSucc)⁻¹ * x j.succ) = fun _ => (x 0)⁻¹ * x 1 := by
      funext j; rw [Fin.eq_zero j]; rfl
    rw [hfun, hcs, hlin, toAdd_mul, toAdd_inv]
    ring
  · intro c' hc'
    have h1 := congrFun hc' ![Multiplicative.ofAdd (0 : k), Multiplicative.ofAdd (1 : k)]
    have h2 : F ![Multiplicative.ofAdd (0 : k), Multiplicative.ofAdd (1 : k)] = c := by
      have hback := inhToHom_homToInh hinv
      rw [← hback]
      simp only [inhToHom]
      have hfun : (fun j : Fin 1 =>
          ((![Multiplicative.ofAdd (0 : k), Multiplicative.ofAdd (1 : k)] : Fin 2 → Multiplicative k)
            j.castSucc)⁻¹ *
          (![Multiplicative.ofAdd (0 : k), Multiplicative.ofAdd (1 : k)] : Fin 2 → Multiplicative k)
            j.succ) = fun _ => Multiplicative.ofAdd (1 : k) := by
        funext j; rw [Fin.eq_zero j]; simp
      rw [hfun, hcs, hlin]
      simp
    rw [h2] at h1
    simpa [gaCanonicalCocycle] using h1.symm

/-! ### Higher-Degree Vanishing `H^{n+2}_alg(𝔾_a, k) = 0` via Formal Partial Antiderivative -/

private theorem ga_h_ge_2_inh {k : Type} [Field k] [CharZero k] (n : ℕ)
    (p : (Fin (n + 2) → Multiplicative k) → k)
    (halg : IsAlgTensor IsPolyFn (n + 2) p) (hcoc : dInh p = fun _ => 0) :
    ∃ q : (Fin (n + 1) → Multiplicative k) → k,
      IsAlgTensor IsPolyFn (n + 1) q ∧ dInh q = p := by
  -- Extract polynomial lists for the last coordinate of each pure tensor in p
  rcases halg with ⟨L, hL, rfl⟩
  have hex_rep : ∀ L' : List (k × (Fin (n + 2) → Multiplicative k → k)),
      (∀ t ∈ L', ∀ j : Fin (n + 2), IsPolyFn (t.2 j)) →
      ∃ M : List (k × (Fin (n + 1) → Multiplicative k → k) × List k),
        (∀ u ∈ M, ∀ j : Fin (n + 1), IsPolyFn (u.2.1 j)) ∧
        (∀ x : Fin (n + 2) → Multiplicative k,
          evalTensorList L' x =
            (M.map (fun u => u.1 * pureTensor u.2.1 (fun j => x j.castSucc) *
              evalPoly u.2.2 (x (Fin.last (n + 1))))).sum) := by
    intro L'
    induction L' with
    | nil => intro _; exact ⟨[], fun _ h => (by cases h), fun _ => rfl⟩
    | cons t L' ih =>
      intro hL'
      rcases hL' t List.mem_cons_self (Fin.last (n + 1)) with ⟨ct, hct⟩
      rcases ih (fun s hs => hL' s (List.mem_cons_of_mem t hs)) with ⟨M, hM, hMeq⟩
      refine ⟨(t.1, fun j => t.2 j.castSucc, ct) :: M, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | huM
        · exact fun j => hL' t List.mem_cons_self j.castSucc
        · exact hM u huM
      · intro x
        simp only [evalTensorList_cons, List.map_cons, List.sum_cons, hMeq x,
          pureTensor, Fin.prod_univ_castSucc, hct]
        ring
  rcases hex_rep L hL with ⟨M, hM, hMeq⟩
  -- Define ∂_{last} p (evaluated on Fin (n + 2) → Multiplicative k)
  let dp : (Fin (n + 2) → Multiplicative k) → k := fun x =>
    (M.map (fun u => u.1 * pureTensor u.2.1 (fun j => x j.castSucc) *
      evalPoly (polyDeriv u.2.2) (x (Fin.last (n + 1))))).sum
  -- Define q₀(u_0, ..., u_n) = ∂_{last} p (u_0, ..., u_n, 0)
  let q₀ : (Fin (n + 1) → Multiplicative k) → k := fun u =>
    (M.map (fun w => (w.1 * evalPoly (polyDeriv w.2.2) 1) * pureTensor w.2.1 u)).sum
  -- Extract polynomial list for the last coordinate (Fin.last n) of each term of q₀
  have hex_rep_q : ∀ M' : List (k × (Fin (n + 1) → Multiplicative k → k) × List k),
      (∀ w ∈ M', ∀ j : Fin (n + 1), IsPolyFn (w.2.1 j)) →
      ∃ N : List (k × (Fin n → Multiplicative k → k) × List k),
        (∀ v ∈ N, ∀ j : Fin n, IsPolyFn (v.2.1 j)) ∧
        (∀ u : Fin (n + 1) → Multiplicative k,
          (M'.map (fun w => (w.1 * evalPoly (polyDeriv w.2.2) 1) * pureTensor w.2.1 u)).sum =
            (N.map (fun v => v.1 * pureTensor v.2.1 (fun j => u j.castSucc) *
              evalPoly v.2.2 (u (Fin.last n)))).sum) := by
    intro M'
    induction M' with
    | nil => intro _; exact ⟨[], fun _ h => (by cases h), fun _ => rfl⟩
    | cons w M' ih =>
      intro hM'
      rcases hM' w List.mem_cons_self (Fin.last n) with ⟨cw, hcw⟩
      rcases ih (fun s hs => hM' s (List.mem_cons_of_mem w hs)) with ⟨N, hN, hNeq⟩
      refine ⟨(w.1 * evalPoly (polyDeriv w.2.2) 1, fun j => w.2.1 j.castSucc, cw) :: N, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hvN
        · exact fun j => hM' w List.mem_cons_self j.castSucc
        · exact hN v hvN
      · intro u
        simp only [List.map_cons, List.sum_cons, hNeq u]
        simp only [pureTensor, Fin.prod_univ_castSucc, hcw]
        ring
  rcases hex_rep_q M hM with ⟨N, hN, hNeq⟩
  -- Define formal antiderivative Q(u_0, ..., u_n) = (-1)^(n+1) ∫_0^{u_n} q₀(u_0, ..., u_{n-1}, t) dt
  let Q : (Fin (n + 1) → Multiplicative k) → k := fun u =>
    ((-1 : k) ^ (n + 1)) *
      (N.map (fun v => v.1 * pureTensor v.2.1 (fun j => u j.castSucc) *
        evalPoly (polyInteg v.2.2) (u (Fin.last n)))).sum
  have hQ_alg : IsAlgTensor IsPolyFn (n + 1) Q := by
    apply isAlgTensor_smul
    have haux : ∀ N' : List (k × (Fin n → Multiplicative k → k) × List k),
        (∀ v ∈ N', ∀ j : Fin n, IsPolyFn (v.2.1 j)) →
        IsAlgTensor IsPolyFn (n + 1) (fun u =>
          (N'.map (fun v => v.1 * pureTensor v.2.1 (fun j => u j.castSucc) *
            evalPoly (polyInteg v.2.2) (u (Fin.last n)))).sum) := by
      intro N'
      induction N' with
      | nil =>
        intro _
        simpa using isAlgTensor_zero (IsPolyFn (k := k)) (n + 1)
      | cons v N' ih =>
        intro hN'
        have hhead : IsAlgTensor (IsPolyFn (k := k)) (n + 1)
            (fun u => v.1 * pureTensor
              (Fin.snoc (α := fun _ => Multiplicative k → k) v.2.1 (evalPoly (polyInteg v.2.2))) u) := by
          apply isAlgTensor_smul
          apply isAlgTensor_pure
          intro j
          refine Fin.lastCases ?_ ?_ j
          · exact ⟨polyInteg v.2.2, funext fun t => by simp [Fin.snoc_last]⟩
          · intro i
            simpa [Fin.snoc_castSucc] using hN' v List.mem_cons_self i
        have htail := ih (fun w hw => hN' w (List.mem_cons_of_mem v hw))
        have hsum := isAlgTensor_add hhead htail
        convert hsum using 1
        funext u
        simp only [List.map_cons, List.sum_cons, pureTensor, Fin.prod_univ_castSucc,
          Fin.snoc_last, Fin.snoc_castSucc]
        ring
    exact haux N hN
  -- Helper: for any x : Fin (n + 2) → Multiplicative k, build polynomial in the last variable
  -- of dInh (evalTensorList L) (Fin.snoc x y) = 0, differentiate at y = 0!
  have hdp_eq : ∀ x : Fin (n + 2) → Multiplicative k,
      ((-1 : k) ^ (n + 1)) * dp x =
        q₀ (fun m => x m.succ) +
          ∑ j : Fin (n + 1), ((-1 : k) ^ (j.val + 1)) * q₀ (mergeFace j x) := by
    intro x
    -- Build polynomial P(y) = dInh (evalTensorList L) (Fin.snoc x y) which vanishes for all y!
    let sliceP : (Fin (n + 1) → Multiplicative k) → List k := fun u =>
      M.foldr (fun w acc => polyAdd (polySmul (w.1 * pureTensor w.2.1 u) w.2.2) acc) []
    have hsliceP_eval : ∀ (u : Fin (n + 1) → Multiplicative k) (y : Multiplicative k),
        evalPoly (sliceP u) y = evalTensorList L (Fin.snoc u y) := by
      intro u y
      rw [hMeq (Fin.snoc u y)]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have haux : ∀ M' : List (k × (Fin (n + 1) → Multiplicative k → k) × List k),
          evalPoly (M'.foldr (fun w acc => polyAdd (polySmul (w.1 * pureTensor w.2.1 u) w.2.2) acc) []) y =
          (M'.map (fun w => w.1 * pureTensor w.2.1 u * evalPoly w.2.2 y)).sum := by
        intro M'; induction M' with
        | nil => rfl
        | cons w M' ih =>
          simp only [List.foldr_cons, evalPoly_add, evalPoly_smul, List.map_cons, List.sum_cons, ih]
      exact haux M
    have hsliceP_deriv : ∀ (u : Fin (n + 1) → Multiplicative k) (y : Multiplicative k),
        evalPoly (polyDeriv (sliceP u)) y = dp (Fin.snoc u y) := by
      intro u y
      simp only [dp, Fin.snoc_castSucc, Fin.snoc_last]
      have haux : ∀ M' : List (k × (Fin (n + 1) → Multiplicative k → k) × List k),
          evalPoly (polyDeriv (M'.foldr (fun w acc => polyAdd (polySmul (w.1 * pureTensor w.2.1 u) w.2.2) acc) [])) y =
          (M'.map (fun w => w.1 * pureTensor w.2.1 u * evalPoly (polyDeriv w.2.2) y)).sum := by
        intro M'; induction M' with
        | nil => rfl
        | cons w M' ih =>
          simp only [List.foldr_cons, evalPoly_deriv_add, evalPoly_deriv_smul, List.map_cons, List.sum_cons, ih]
      exact haux M
    have hsliceP_deriv_one : ∀ u : Fin (n + 1) → Multiplicative k,
        evalPoly (polyDeriv (sliceP u)) 1 = q₀ u := by
      intro u
      rw [hsliceP_deriv u 1]
      simp only [dp, q₀, Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      apply List.map_congr_left
      intro w _
      ring
    -- Express each term of dInh (evalTensorList L) (Fin.snoc x y) as a polynomial in y
    let term0 : List k := sliceP (fun m => x m.succ)
    let termMid : List k :=
      (List.finRange (n + 1)).foldr (fun j acc =>
        polyAdd (polySmul ((-1 : k) ^ (j.val + 1)) (sliceP (mergeFace j x))) acc) []
    let termMergeLast : List k :=
      polySmul ((-1 : k) ^ (n + 2))
        (polyShift (Multiplicative.toAdd (x (Fin.last (n + 1))))
          (sliceP (fun j => x j.castSucc)))
    let termLast : List k :=
      [((-1 : k) ^ (n + 3)) * evalTensorList L x]
    let totalP : List k := polyAdd (polyAdd term0 termMid) (polyAdd termMergeLast termLast)
    have htotalP_zero : ∀ y : Multiplicative k, evalPoly totalP y = 0 := by
      intro y
      have h0 := congrFun hcoc (Fin.snoc x y)
      rw [dInh, Fin.sum_univ_castSucc] at h0
      have ha : (fun m : Fin (n + 2) => (Fin.snoc (α := fun _ => Multiplicative k) x y) m.succ) =
          Fin.snoc (α := fun _ => Multiplicative k) (fun m : Fin (n + 1) => x m.succ) y := by
        funext m
        refine Fin.lastCases ?_ ?_ m
        · simp [Fin.snoc_last]
        · intro r; simp only [Fin.snoc_castSucc]; rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
      have hmid_eq : ∀ j : Fin (n + 1),
          mergeFace j.castSucc (Fin.snoc x y) = Fin.snoc (mergeFace j x) y := by
        intro j; funext m
        refine Fin.lastCases ?_ ?_ m
        · simp only [mergeFace, Fin.val_last, Fin.val_castSucc, Fin.snoc_last]
          have h1 : ¬ (n + 1 < j.val) := by omega
          have h2 : ¬ (n + 1 = j.val) := by omega
          rw [if_neg h1, if_neg h2]
          have hsucc_last : (Fin.last (n + 1)).succ = Fin.last (n + 2) := by ext; simp
          rw [hsucc_last, Fin.snoc_last]
        · intro r
          simp only [mergeFace, Fin.val_castSucc, Fin.snoc_castSucc]
          by_cases h1 : r.val < j.val
          · rw [if_pos h1, if_pos h1]
          · by_cases h2 : r.val = j.val
            · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2,
                ← Fin.castSucc_succ, Fin.snoc_castSucc]
            · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2,
                ← Fin.castSucc_succ, Fin.snoc_castSucc]
      have hlast_merge : mergeFace (Fin.last (n + 1)) (Fin.snoc x y) =
          Fin.snoc (fun j => x j.castSucc) (x (Fin.last (n + 1)) * y) := by
        funext m
        refine Fin.lastCases ?_ ?_ m
        · simp only [mergeFace, Fin.val_last, lt_self_iff_false, ↓reduceIte, Fin.snoc_last]
          have hs : (Fin.last (n + 1)).succ = Fin.last (n + 2) := by ext; simp
          rw [Fin.snoc_castSucc, hs, Fin.snoc_last]
        · intro r
          simp only [mergeFace, Fin.val_castSucc, Fin.val_last, r.isLt, ↓reduceIte,
            Fin.snoc_castSucc]
      have htrail : (fun m : Fin (n + 2) => (Fin.snoc (α := fun _ => Multiplicative k) x y) m.castSucc) = x := by
        funext m; exact Fin.snoc_castSucc _ _ _
      have hmid_eval : evalPoly termMid y =
          ∑ j : Fin (n + 1), ((-1 : k) ^ (j.val + 1)) *
            evalTensorList L (Fin.snoc (mergeFace j x) y) := by
        have hfold : ∀ l : List (Fin (n + 1)),
            evalPoly (l.foldr (fun j acc =>
              polyAdd (polySmul ((-1 : k) ^ (j.val + 1)) (sliceP (mergeFace j x))) acc) []) y =
            (l.map (fun j => ((-1 : k) ^ (j.val + 1)) *
              evalTensorList L (Fin.snoc (mergeFace j x) y))).sum := by
          intro l; induction l with
          | nil => rfl
          | cons j l ihl =>
            simp only [List.foldr_cons, evalPoly_add, evalPoly_smul, hsliceP_eval,
              List.map_cons, List.sum_cons, ihl]
        rw [hfold (List.finRange (n + 1)), Fin.sum_univ_def]
      simp only [totalP, evalPoly_add, term0, termMergeLast, termLast, evalPoly_smul,
        evalPoly_shift, hsliceP_eval, hmid_eval, evalPoly, mul_zero, add_zero]
      have hmul_comm : Multiplicative.ofAdd (Multiplicative.toAdd y +
          Multiplicative.toAdd (x (Fin.last (n + 1)))) = x (Fin.last (n + 1)) * y := by
        rw [add_comm]; rfl
      rw [hmul_comm]
      rw [ha, hlast_merge, htrail] at h0
      have hmid_rw : (∑ j : Fin (n + 1),
          (-1 : k) ^ (j.castSucc.val + 1) *
            evalTensorList L (mergeFace j.castSucc (Fin.snoc x y))) =
          ∑ j : Fin (n + 1),
          (-1 : k) ^ (j.val + 1) *
            evalTensorList L (Fin.snoc (mergeFace j x) y) :=
        Finset.sum_congr rfl fun j _ => by rw [hmid_eq j]; rfl
      rw [hmid_rw] at h0
      simpa [add_assoc] using h0
    -- Differentiate totalP at y = 1 (additive 0)
    have hderiv0 := evalPoly_deriv_eq_of_eval_eq totalP [] htotalP_zero 1
    have hnil0 : evalPoly (polyDeriv ([] : List k)) (1 : Multiplicative k) = 0 := rfl
    rw [hnil0] at hderiv0
    simp only [totalP, evalPoly_deriv_add, term0, termMergeLast, termLast,
      evalPoly_deriv_smul, evalPoly_deriv_shift, hsliceP_deriv_one] at hderiv0
    have hmid_deriv : evalPoly (polyDeriv termMid) 1 =
        ∑ j : Fin (n + 1), ((-1 : k) ^ (j.val + 1)) * q₀ (mergeFace j x) := by
      have hfold : ∀ l : List (Fin (n + 1)),
          evalPoly (polyDeriv (l.foldr (fun j acc =>
            polyAdd (polySmul ((-1 : k) ^ (j.val + 1)) (sliceP (mergeFace j x))) acc) [])) 1 =
          (l.map (fun j => ((-1 : k) ^ (j.val + 1)) * q₀ (mergeFace j x))).sum := by
        intro l; induction l with
        | nil => rfl
        | cons j l ihl =>
          simp only [List.foldr_cons, evalPoly_deriv_add, evalPoly_deriv_smul,
            hsliceP_deriv_one, List.map_cons, List.sum_cons, ihl]
      rw [hfold (List.finRange (n + 1)), Fin.sum_univ_def]
    have hsnoc_x : Fin.snoc (fun j => x j.castSucc) (x (Fin.last (n + 1))) = x := by
      funext m
      refine Fin.lastCases ?_ ?_ m
      · simp [Fin.snoc_last]
      · intro r; simp [Fin.snoc_castSucc]
    have hml_deriv : evalPoly (polyDeriv (sliceP (fun j => x j.castSucc)))
        (Multiplicative.ofAdd (Multiplicative.toAdd (1 : Multiplicative k) +
          Multiplicative.toAdd (x (Fin.last (n + 1))))) = dp x := by
      have h1 : Multiplicative.ofAdd (Multiplicative.toAdd (1 : Multiplicative k) +
          Multiplicative.toAdd (x (Fin.last (n + 1)))) = x (Fin.last (n + 1)) := by simp
      rw [h1, hsliceP_deriv, hsnoc_x]
    rw [hmid_deriv, hml_deriv] at hderiv0
    have htr_deriv : evalPoly (polyDeriv [((-1 : k) ^ (n + 3)) * evalTensorList L x]) 1 = 0 := by
      simp [polyDeriv, polyDeriv.polyDerivAux, evalPoly]
    rw [htr_deriv, add_zero] at hderiv0
    have hsign : (-1 : k) ^ (n + 2) = -((-1 : k) ^ (n + 1)) := neg_one_pow_succ (n + 1)
    rw [hsign] at hderiv0
    have := eq_of_sub_eq_zero (by
      calc ((-1 : k) ^ (n + 1)) * dp x -
            (q₀ (fun m => x m.succ) +
              ∑ j : Fin (n + 1), ((-1 : k) ^ (j.val + 1)) * q₀ (mergeFace j x))
          = -((q₀ (fun m => x m.succ) +
              ∑ j : Fin (n + 1), ((-1 : k) ^ (j.val + 1)) * q₀ (mergeFace j x)) +
              -((-1 : k) ^ (n + 1)) * dp x) := by ring
        _ = 0 := by rw [hderiv0, neg_zero])
    exact this
  -- Now set r = evalTensorList L - dInh Q and show r(x) = r(Fin.snoc (x ∘ castSucc) 1)
  let r : (Fin (n + 2) → Multiplicative k) → k := fun x => evalTensorList L x - dInh Q x
  have hr_indep : ∀ (u : Fin (n + 1) → Multiplicative k) (y : Multiplicative k),
      r (Fin.snoc u y) = r (Fin.snoc u 1) := by
    intro u
    -- Build explicit polynomial in y for r (Fin.snoc u y) and show its derivative is 0!
    let sliceP_u : List k :=
      M.foldr (fun w acc => polyAdd (polySmul (w.1 * pureTensor w.2.1 u) w.2.2) acc) []
    have hP_eval : ∀ y : Multiplicative k,
        evalPoly sliceP_u y = evalTensorList L (Fin.snoc u y) := by
      intro y
      rw [hMeq (Fin.snoc u y)]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have haux : ∀ M' : List (k × (Fin (n + 1) → Multiplicative k → k) × List k),
          evalPoly (M'.foldr (fun w acc => polyAdd (polySmul (w.1 * pureTensor w.2.1 u) w.2.2) acc) []) y =
          (M'.map (fun w => w.1 * pureTensor w.2.1 u * evalPoly w.2.2 y)).sum := by
        intro M'; induction M' with
        | nil => rfl
        | cons w M' ih =>
          simp only [List.foldr_cons, evalPoly_add, evalPoly_smul, List.map_cons, List.sum_cons, ih]
      exact haux M
    have hP_deriv : ∀ y : Multiplicative k,
        evalPoly (polyDeriv sliceP_u) y = dp (Fin.snoc u y) := by
      intro y
      simp only [dp, Fin.snoc_castSucc, Fin.snoc_last]
      have haux : ∀ M' : List (k × (Fin (n + 1) → Multiplicative k → k) × List k),
          evalPoly (polyDeriv (M'.foldr (fun w acc => polyAdd (polySmul (w.1 * pureTensor w.2.1 u) w.2.2) acc) [])) y =
          (M'.map (fun w => w.1 * pureTensor w.2.1 u * evalPoly (polyDeriv w.2.2) y)).sum := by
        intro M'; induction M' with
        | nil => rfl
        | cons w M' ih =>
          simp only [List.foldr_cons, evalPoly_deriv_add, evalPoly_deriv_smul, List.map_cons, List.sum_cons, ih]
      exact haux M
    -- Build polynomial in y for Q (Fin.snoc v y) for any v : Fin n → Multiplicative k
    let sliceQ : (Fin n → Multiplicative k) → List k := fun v =>
      polySmul ((-1 : k) ^ (n + 1))
        (N.foldr (fun w acc =>
          polyAdd (polySmul (w.1 * pureTensor w.2.1 v) (polyInteg w.2.2)) acc) [])
    have hQ_eval : ∀ (v : Fin n → Multiplicative k) (y : Multiplicative k),
        evalPoly (sliceQ v) y = Q (Fin.snoc v y) := by
      intro v y
      simp only [sliceQ, Q, evalPoly_smul, Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      have haux : ∀ N' : List (k × (Fin n → Multiplicative k → k) × List k),
          evalPoly (N'.foldr (fun w acc => polyAdd (polySmul (w.1 * pureTensor w.2.1 v) (polyInteg w.2.2)) acc) []) y =
          (N'.map (fun w => w.1 * pureTensor w.2.1 v * evalPoly (polyInteg w.2.2) y)).sum := by
        intro N'; induction N' with
        | nil => rfl
        | cons w N' ih =>
          simp only [List.foldr_cons, evalPoly_add, evalPoly_smul, List.map_cons, List.sum_cons, ih]
      exact haux N
    have hQ_deriv : ∀ (v : Fin n → Multiplicative k) (y : Multiplicative k),
        evalPoly (polyDeriv (sliceQ v)) y = ((-1 : k) ^ (n + 1)) * q₀ (Fin.snoc v y) := by
      intro v y
      simp only [sliceQ, evalPoly_deriv_smul]
      congr 1
      simp only [q₀]
      rw [hNeq (Fin.snoc v y)]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have haux : ∀ N' : List (k × (Fin n → Multiplicative k → k) × List k),
          evalPoly (polyDeriv (N'.foldr (fun w acc => polyAdd (polySmul (w.1 * pureTensor w.2.1 v) (polyInteg w.2.2)) acc) [])) y =
          (N'.map (fun w => w.1 * pureTensor w.2.1 v * evalPoly w.2.2 y)).sum := by
        intro N'; induction N' with
        | nil => rfl
        | cons w N' ih =>
          simp only [List.foldr_cons, evalPoly_deriv_add, evalPoly_deriv_smul,
            polyDeriv_polyInteg, List.map_cons, List.sum_cons, ih]
      exact haux N
    -- Build polynomial for dInh Q (Fin.snoc u y)
    let qTerm0 : List k := sliceQ (fun m => u m.succ)
    let qTermMid : List k :=
      (List.finRange n).foldr (fun j acc =>
        polyAdd (polySmul ((-1 : k) ^ (j.val + 1)) (sliceQ (mergeFace j u))) acc) []
    let qTermMergeLast : List k :=
      polySmul ((-1 : k) ^ (n + 1))
        (polyShift (Multiplicative.toAdd (u (Fin.last n))) (sliceQ (fun j => u j.castSucc)))
    let qTermLast : List k := [((-1 : k) ^ (n + 2)) * Q u]
    let dInhQ_poly : List k :=
      polyAdd (polyAdd qTerm0 qTermMid) (polyAdd qTermMergeLast qTermLast)
    have hdInhQ_eval : ∀ y : Multiplicative k,
        evalPoly dInhQ_poly y = dInh Q (Fin.snoc u y) := by
      intro y
      simp only [dInh, Fin.sum_univ_castSucc]
      have ha : (fun m : Fin (n + 1) => (Fin.snoc (α := fun _ => Multiplicative k) u y) m.succ) =
          Fin.snoc (α := fun _ => Multiplicative k) (fun m : Fin n => u m.succ) y := by
        funext m; refine Fin.lastCases ?_ ?_ m
        · simp [Fin.snoc_last]
        · intro r'; simp only [Fin.snoc_castSucc]; rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
      have hmid_eq : ∀ j : Fin n,
          mergeFace j.castSucc (Fin.snoc u y) = Fin.snoc (mergeFace j u) y := by
        intro j; funext m; refine Fin.lastCases ?_ ?_ m
        · simp only [mergeFace, Fin.val_last, Fin.val_castSucc, Fin.snoc_last]
          have h1 : ¬ (n < j.val) := by omega
          have h2 : ¬ (n = j.val) := by omega
          rw [if_neg h1, if_neg h2]
          have hs : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          rw [hs, Fin.snoc_last]
        · intro r'
          simp only [mergeFace, Fin.val_castSucc, Fin.snoc_castSucc]
          by_cases h1 : r'.val < j.val
          · rw [if_pos h1, if_pos h1]
          · by_cases h2 : r'.val = j.val
            · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2,
                ← Fin.castSucc_succ, Fin.snoc_castSucc]
            · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2,
                ← Fin.castSucc_succ, Fin.snoc_castSucc]
      have hlast_merge : mergeFace (Fin.last n) (Fin.snoc u y) =
          Fin.snoc (fun j => u j.castSucc) (u (Fin.last n) * y) := by
        funext m; refine Fin.lastCases ?_ ?_ m
        · simp only [mergeFace, Fin.val_last, lt_self_iff_false, ↓reduceIte, Fin.snoc_last]
          have hs : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          rw [Fin.snoc_castSucc, hs, Fin.snoc_last]
        · intro r'
          simp only [mergeFace, Fin.val_castSucc, Fin.val_last, r'.isLt, ↓reduceIte,
            Fin.snoc_castSucc]
      have htrail : (fun m : Fin (n + 1) => (Fin.snoc (α := fun _ => Multiplicative k) u y) m.castSucc) = u := by
        funext m; exact Fin.snoc_castSucc _ _ _
      have hmid_eval : evalPoly qTermMid y =
          ∑ j : Fin n, ((-1 : k) ^ (j.val + 1)) * Q (Fin.snoc (mergeFace j u) y) := by
        have hfold : ∀ l : List (Fin n),
            evalPoly (l.foldr (fun j acc =>
              polyAdd (polySmul ((-1 : k) ^ (j.val + 1)) (sliceQ (mergeFace j u))) acc) []) y =
            (l.map (fun j => ((-1 : k) ^ (j.val + 1)) * Q (Fin.snoc (mergeFace j u) y))).sum := by
          intro l; induction l with
          | nil => rfl
          | cons j l ihl =>
            simp only [List.foldr_cons, evalPoly_add, evalPoly_smul, hQ_eval,
              List.map_cons, List.sum_cons, ihl]
        rw [hfold (List.finRange n), Fin.sum_univ_def]
      simp only [dInhQ_poly, evalPoly_add, qTerm0, qTermMergeLast, qTermLast, evalPoly_smul,
        evalPoly_shift, hQ_eval, hmid_eval, evalPoly, mul_zero, add_zero]
      have hmul_comm : Multiplicative.ofAdd (Multiplicative.toAdd y +
          Multiplicative.toAdd (u (Fin.last n))) = u (Fin.last n) * y := by
        rw [add_comm]; rfl
      rw [hmul_comm, ha, hlast_merge, htrail]
      have hmid_rw : (∑ j : Fin n,
          (-1 : k) ^ (j.castSucc.val + 1) * Q (mergeFace j.castSucc (Fin.snoc u y))) =
          ∑ j : Fin n, (-1 : k) ^ (j.val + 1) * Q (Fin.snoc (mergeFace j u) y) :=
        Finset.sum_congr rfl fun j _ => by rw [hmid_eq j]; rfl
      rw [hmid_rw]
      simp [add_assoc]
    have hdInhQ_deriv : ∀ y : Multiplicative k,
        evalPoly (polyDeriv dInhQ_poly) y = dp (Fin.snoc u y) := by
      intro y
      have hmid_deriv : evalPoly (polyDeriv qTermMid) y =
          ∑ j : Fin n, ((-1 : k) ^ (j.val + 1)) *
            (((-1 : k) ^ (n + 1)) * q₀ (Fin.snoc (mergeFace j u) y)) := by
        have hfold : ∀ l : List (Fin n),
            evalPoly (polyDeriv (l.foldr (fun j acc =>
              polyAdd (polySmul ((-1 : k) ^ (j.val + 1)) (sliceQ (mergeFace j u))) acc) [])) y =
            (l.map (fun j => ((-1 : k) ^ (j.val + 1)) *
              (((-1 : k) ^ (n + 1)) * q₀ (Fin.snoc (mergeFace j u) y)))).sum := by
          intro l; induction l with
          | nil => rfl
          | cons j l ihl =>
            simp only [List.foldr_cons, evalPoly_deriv_add, evalPoly_deriv_smul,
              hQ_deriv, List.map_cons, List.sum_cons, ihl]
        rw [hfold (List.finRange n), Fin.sum_univ_def]
      have htr_deriv : evalPoly (polyDeriv qTermLast) y = 0 := by
        simp [qTermLast, polyDeriv, polyDeriv.polyDerivAux, evalPoly]
      simp only [dInhQ_poly, evalPoly_deriv_add, qTerm0, qTermMergeLast,
        evalPoly_deriv_smul, evalPoly_deriv_shift, hQ_deriv, hmid_deriv, htr_deriv, add_zero]
      have hmul_comm : Multiplicative.ofAdd (Multiplicative.toAdd y +
          Multiplicative.toAdd (u (Fin.last n))) = u (Fin.last n) * y := by
        rw [add_comm]; rfl
      rw [hmul_comm]
      -- Match against hdp_eq (Fin.snoc u y)
      have hd := hdp_eq (Fin.snoc u y)
      have ha : (fun m : Fin (n + 1) => (Fin.snoc (α := fun _ => Multiplicative k) u y) m.succ) =
          Fin.snoc (α := fun _ => Multiplicative k) (fun m : Fin n => u m.succ) y := by
        funext m; refine Fin.lastCases ?_ ?_ m
        · simp [Fin.snoc_last]
        · intro r'; simp only [Fin.snoc_castSucc]; rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
      have hmid_eq : ∀ j : Fin n,
          mergeFace j.castSucc (Fin.snoc u y) = Fin.snoc (mergeFace j u) y := by
        intro j; funext m; refine Fin.lastCases ?_ ?_ m
        · simp only [mergeFace, Fin.val_last, Fin.val_castSucc, Fin.snoc_last]
          have h1 : ¬ (n < j.val) := by omega
          have h2 : ¬ (n = j.val) := by omega
          rw [if_neg h1, if_neg h2]
          have hs : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          rw [hs, Fin.snoc_last]
        · intro r'
          simp only [mergeFace, Fin.val_castSucc, Fin.snoc_castSucc]
          by_cases h1 : r'.val < j.val
          · rw [if_pos h1, if_pos h1]
          · by_cases h2 : r'.val = j.val
            · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2,
                ← Fin.castSucc_succ, Fin.snoc_castSucc]
            · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2,
                ← Fin.castSucc_succ, Fin.snoc_castSucc]
      have hlast_merge : mergeFace (Fin.last n) (Fin.snoc u y) =
          Fin.snoc (fun j => u j.castSucc) (u (Fin.last n) * y) := by
        funext m; refine Fin.lastCases ?_ ?_ m
        · simp only [mergeFace, Fin.val_last, lt_self_iff_false, ↓reduceIte, Fin.snoc_last]
          have hs : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          rw [Fin.snoc_castSucc, hs, Fin.snoc_last]
        · intro r'
          simp only [mergeFace, Fin.val_castSucc, Fin.val_last, r'.isLt, ↓reduceIte,
            Fin.snoc_castSucc]
      rw [Fin.sum_univ_castSucc, ha, hlast_merge] at hd
      have hmid_rw : (∑ j : Fin n,
          (-1 : k) ^ (j.castSucc.val + 1) * q₀ (mergeFace j.castSucc (Fin.snoc u y))) =
          ∑ j : Fin n, (-1 : k) ^ (j.val + 1) * q₀ (Fin.snoc (mergeFace j u) y) :=
        Finset.sum_congr rfl fun j _ => by rw [hmid_eq j]; rfl
      rw [hmid_rw] at hd
      have hsq : ((-1 : k) ^ (n + 1)) * ((-1 : k) ^ (n + 1)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      have hsum_pull : (∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
          ((-1 : k) ^ (n + 1) * q₀ (Fin.snoc (mergeFace j u) y))) =
          ((-1 : k) ^ (n + 1)) *
            ∑ j : Fin n, (-1 : k) ^ (j.val + 1) * q₀ (Fin.snoc (mergeFace j u) y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_pull]
      calc (-1 : k) ^ (n + 1) * q₀ (Fin.snoc (fun m => u m.succ) y) +
            (-1 : k) ^ (n + 1) *
              ∑ j : Fin n, (-1 : k) ^ (j.val + 1) * q₀ (Fin.snoc (mergeFace j u) y) +
            (-1 : k) ^ (n + 1) *
              ((-1 : k) ^ (n + 1) * q₀ (Fin.snoc (fun j => u j.castSucc) (u (Fin.last n) * y)))
          = ((-1 : k) ^ (n + 1)) *
              (q₀ (Fin.snoc (fun m => u m.succ) y) +
                ((∑ j : Fin n, (-1 : k) ^ (j.val + 1) * q₀ (Fin.snoc (mergeFace j u) y)) +
                (-1 : k) ^ (Fin.last n).val.succ *
                  q₀ (Fin.snoc (fun j => u j.castSucc) (u (Fin.last n) * y)))) := by
            simp only [Fin.val_last, Nat.succ_eq_add_one]; ring
        _ = ((-1 : k) ^ (n + 1)) * (((-1 : k) ^ (n + 1)) * dp (Fin.snoc u y)) := by rw [← hd]
        _ = (((-1 : k) ^ (n + 1)) * ((-1 : k) ^ (n + 1))) * dp (Fin.snoc u y) := by ring
        _ = dp (Fin.snoc u y) := by rw [hsq, one_mul]
    -- Therefore polyAdd sliceP_u (polySmul (-1) dInhQ_poly) has zero derivative everywhere!
    let rPoly := polyAdd sliceP_u (polySmul (-1 : k) dInhQ_poly)
    have hrPoly_deriv : ∀ y : Multiplicative k, evalPoly (polyDeriv rPoly) y = 0 := by
      intro y
      simp only [rPoly, evalPoly_deriv_add, evalPoly_deriv_smul, hP_deriv, hdInhQ_deriv]
      ring
    have hconst := evalPoly_const_of_deriv_zero rPoly hrPoly_deriv
    intro y
    have hy := hconst y
    simp only [rPoly, evalPoly_add, evalPoly_smul, hP_eval, hdInhQ_eval] at hy
    simpa [r, sub_eq_add_neg] using hy
  -- Define s(u) = r(Fin.snoc u 1), which is in IsAlgTensor IsPolyFn (n + 1)
  let s : (Fin (n + 1) → Multiplicative k) → k := fun u => r (Fin.snoc u 1)
  have hr_eq_s : ∀ x : Fin (n + 2) → Multiplicative k, r x = s (fun j => x j.castSucc) := by
    intro x
    have hx : x = Fin.snoc (fun j => x j.castSucc) (x (Fin.last (n + 1))) := by
      funext m; refine Fin.lastCases ?_ ?_ m
      · simp [Fin.snoc_last]
      · intro j; simp [Fin.snoc_castSucc]
    conv_lhs => rw [hx]
    exact hr_indep (fun j => x j.castSucc) (x (Fin.last (n + 1)))
  -- Prove dInh r = 0
  have hr_coc : dInh r = fun _ => 0 := by
    have hdQ_coc : dInh (dInh Q) = fun _ => 0 := by
      have h1 : dInh (dInh Q) = homToInh (dHom (dHom (inhToHom Q))) := by
        rw [homToInh_dHom (dHom_isGInv (inhToHom_isGInv Q)),
          homToInh_dHom (inhToHom_isGInv Q), homToInh_inhToHom]
      rw [h1, dHom_dHom]
      rfl
    funext x
    have hlin : dInh r x = dInh (evalTensorList L) x - dInh (dInh Q) x := by
      simp only [dInh, r, Finset.sum_sub_distrib, mul_sub]
      ring
    rw [hlin, congrFun hcoc x, congrFun hdQ_coc x, sub_self]
  -- Evaluate dInh r (Fin.snoc x 1) = 0 to deduce dInh s = (-1)^(n+2) • r!
  have hs_cobound : dInh (fun u => ((-1 : k) ^ (n + 2)) * s u) = r := by
    funext x
    have h0 := congrFun hr_coc (Fin.snoc x 1)
    rw [dInh, Fin.sum_univ_castSucc] at h0
    have h1 : r (fun m => (Fin.snoc (α := fun _ => Multiplicative k) x 1) m.succ) = s (fun m => x m.succ) := by
      rw [hr_eq_s]
      congr 1; funext j; rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
    have hmid : ∀ j : Fin (n + 1),
        r (mergeFace j.castSucc (Fin.snoc x 1)) = s (mergeFace j x) := by
      intro j
      rw [hr_eq_s]
      congr 1; funext m
      simp only [mergeFace, Fin.val_castSucc]
      by_cases h1 : m.val < j.val
      · rw [if_pos h1, if_pos h1, Fin.snoc_castSucc]
      · by_cases h2 : m.val = j.val
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2,
            Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2,
            ← Fin.castSucc_succ, Fin.snoc_castSucc]
    have hml : r (mergeFace (Fin.last (n + 1)) (Fin.snoc x 1)) = s (fun j => x j.castSucc) := by
      rw [hr_eq_s]
      congr 1; funext m
      simp only [mergeFace, Fin.val_castSucc, Fin.val_last, m.isLt, ↓reduceIte, Fin.snoc_castSucc]
    have htr : r (fun m => (Fin.snoc (α := fun _ => Multiplicative k) x 1) m.castSucc) = s (fun j => x j.castSucc) := by
      rw [hr_eq_s]
      congr 1; funext m; simp [Fin.snoc_castSucc]
    rw [h1, hml, htr] at h0
    have hmid_rw : (∑ j : Fin (n + 1),
        (-1 : k) ^ (j.castSucc.val + 1) * r (mergeFace j.castSucc (Fin.snoc x 1))) =
        ∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) * s (mergeFace j x) :=
      Finset.sum_congr rfl fun j _ => by rw [hmid j]; rfl
    rw [hmid_rw] at h0
    have hcancel : (-1 : k) ^ (Fin.last (n + 1)).val.succ * s (fun j => x j.castSucc) +
        (-1 : k) ^ (n + 3) * s (fun j => x j.castSucc) = 0 := by
      simp only [Fin.val_last]
      exact neg_one_pow_add_cancel (n + 2) _
    have hfirst_zero : s (fun m => x m.succ) +
        ∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) * s (mergeFace j x) = 0 := by
      calc s (fun m => x m.succ) +
            ∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) * s (mergeFace j x)
          = (s (fun m => x m.succ) +
              ((∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) * s (mergeFace j x)) +
              (-1 : k) ^ (Fin.last (n + 1)).val.succ * s (fun j => x j.castSucc)) +
              (-1 : k) ^ (n + 3) * s (fun j => x j.castSucc)) -
            ((-1 : k) ^ (Fin.last (n + 1)).val.succ * s (fun j => x j.castSucc) +
              (-1 : k) ^ (n + 3) * s (fun j => x j.castSucc)) := by ring
        _ = 0 - 0 := by rw [h0, hcancel]
        _ = 0 := sub_self 0
    have hsq : ((-1 : k) ^ (n + 2)) * ((-1 : k) ^ (n + 2)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    simp only [dInh]
    have hpull : (∑ j : Fin (n + 1),
        (-1 : k) ^ (j.val + 1) * ((-1 : k) ^ (n + 2) * s (mergeFace j x))) =
        ((-1 : k) ^ (n + 2)) *
          ∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) * s (mergeFace j x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hpull]
    calc (-1 : k) ^ (n + 2) * s (fun m => x m.succ) +
          (-1 : k) ^ (n + 2) *
            ∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) * s (mergeFace j x) +
          (-1 : k) ^ (n + 2) * ((-1 : k) ^ (n + 2) * s (fun j => x j.castSucc))
        = (-1 : k) ^ (n + 2) *
            (s (fun m => x m.succ) +
              ∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) * s (mergeFace j x)) +
          (((-1 : k) ^ (n + 2)) * ((-1 : k) ^ (n + 2))) * s (fun j => x j.castSucc) := by ring
      _ = 0 + 1 * s (fun j => x j.castSucc) := by rw [hfirst_zero, mul_zero, hsq]
      _ = r x := by rw [zero_add, one_mul, hr_eq_s]
  -- Show s ∈ IsAlgTensor IsPolyFn (n + 1)
  have hs_alg : IsAlgTensor IsPolyFn (n + 1) s := by
    have hdQ_alg : IsAlgTensor IsPolyFn (n + 2) (dInh Q) := by
      have h1 : dInh Q = homToInh (dHom (inhToHom Q)) := by
        rw [homToInh_dHom (inhToHom_isGInv Q), homToInh_inhToHom]
      rw [h1]
      exact homToInh_isAlgTensor (gaHopfCoordRing k)
        (dHom_isAlgTensor (gaHopfCoordRing k)
          (inhToHom_isAlgTensor (gaHopfCoordRing k) hQ_alg))
    have hr_alg : IsAlgTensor IsPolyFn (n + 2) r :=
      isAlgTensor_sub ⟨L, hL, rfl⟩ hdQ_alg
    rcases hr_alg with ⟨Lr, hLr, hEqr⟩
    have hsnoc_alg : ∀ L' : List (k × (Fin (n + 2) → Multiplicative k → k)),
        (∀ t ∈ L', ∀ j : Fin (n + 2), IsPolyFn (t.2 j)) →
        IsAlgTensor IsPolyFn (n + 1) (fun u => evalTensorList L' (Fin.snoc u 1)) := by
      intro L'
      induction L' with
      | nil =>
        intro _
        simpa [evalTensorList] using isAlgTensor_zero (IsPolyFn (k := k)) (n + 1)
      | cons t L' ih =>
        intro hL'
        have hhead : IsAlgTensor IsPolyFn (n + 1)
            (fun u => (t.1 * t.2 (Fin.last (n + 1)) 1) *
              pureTensor (fun j => t.2 j.castSucc) u) :=
          isAlgTensor_smul _ (isAlgTensor_pure _ (fun j => hL' t List.mem_cons_self j.castSucc))
        have htail := ih (fun w hw => hL' w (List.mem_cons_of_mem t hw))
        have hsum := isAlgTensor_add hhead htail
        convert hsum using 1
        funext u
        simp only [evalTensorList_cons, pureTensor, Fin.prod_univ_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last]
        ring
    have hres := hsnoc_alg Lr hLr
    convert hres using 1
    funext u
    simp [s, hEqr]
  refine ⟨fun u => Q u + ((-1 : k) ^ (n + 2)) * s u,
    isAlgTensor_add hQ_alg (isAlgTensor_smul _ hs_alg), ?_⟩
  funext x
  have hlin : dInh (fun u => Q u + ((-1 : k) ^ (n + 2)) * s u) x =
      dInh Q x + dInh (fun u => ((-1 : k) ^ (n + 2)) * s u) x := by
    simp only [dInh, mul_add, Finset.sum_add_distrib]
    ring
  rw [hlin, hs_cobound]
  simp [r]

private theorem ga_h_ge_2 {k : Type} [Field k] [CharZero k] (n : ℕ)
    (F : (Fin (n + 3) → Multiplicative k) → k) (hinv : IsGInv F)
    (halg : IsAlgTensor IsPolyFn (n + 3) F) (hcoc : dHom F = fun _ => 0) :
    ∃ H : (Fin (n + 2) → Multiplicative k) → k,
      IsGInv H ∧ IsAlgTensor IsPolyFn (n + 2) H ∧ dHom H = F := by
  have hp_alg : IsAlgTensor IsPolyFn (n + 2) (homToInh F) :=
    homToInh_isAlgTensor (gaHopfCoordRing k) halg
  have hp_coc : dInh (homToInh F) = fun _ => 0 := by
    rw [← homToInh_dHom hinv, hcoc]
    rfl
  rcases ga_h_ge_2_inh n (homToInh F) hp_alg hp_coc with ⟨q, hq_alg, hq_cob⟩
  refine ⟨inhToHom q, inhToHom_isGInv q,
    inhToHom_isAlgTensor (gaHopfCoordRing k) hq_alg, ?_⟩
  rw [← inhToHom_dInh, hq_cob, inhToHom_homToInh hinv]

end OMA.S_mo_85772

open OMA.S_mo_85772 in
theorem OMA.solution : type_of% @OMA.S_mo_85772.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G k _ _ A n
    exact ⟨fun F => dHom_dHom F,
      fun f x => dHom_pureTensor f x,
      fun F hF => dHom_isGInv hF,
      fun F hF => dHom_isAlgTensor A hF,
      fun F hF hcoc => dHom_acyclic_unrestricted A hF hcoc⟩
  · intro G k _ _ A n
    exact ⟨fun F hF => homToInh_isAlgTensor A hF,
      fun c hc => ⟨inhToHom_isGInv c, inhToHom_isAlgTensor A hc⟩,
      fun c => homToInh_inhToHom c,
      fun F hF => inhToHom_homToInh hF,
      fun F hF => homToInh_dHom hF,
      fun c => inhToHom_dInh c⟩
  · intro k _ _
    exact ⟨⟨laurentHopfCoordRing k, rfl⟩,
      fun F => gm_h0 F,
      fun n F hinv halg hcoc => gm_h_ge_1 n F hinv halg hcoc⟩
  · intro k _ _
    exact ⟨⟨gaHopfCoordRing k, rfl⟩,
      fun F => ga_h0 F,
      ga_canonical_cocycle_props,
      fun F hinv halg hcoc => ga_h1_classify F hinv halg hcoc,
      fun n F hinv halg hcoc => ga_h_ge_2 n F hinv halg hcoc⟩
