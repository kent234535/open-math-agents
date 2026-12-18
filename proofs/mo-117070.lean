import OMAStatements.S_mo_117070

namespace OMA

open OMA.S_mo_117070

/-! ### Section 1: Basic Combinatorial, Sign, and `TensorIndObj` Helpers -/

private theorem degSign_mul_self (m : ℕ) : degSign m * degSign m = 1 := by
  unfold degSign
  split_ifs <;> norm_num

private theorem degSign_add (a b : ℕ) : degSign (a + b) = degSign a * degSign b := by
  unfold degSign
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]

private theorem degSign_succ (a : ℕ) : degSign (a + 1) = -degSign a := by
  rw [degSign_add]; unfold degSign; simp

private theorem castObj_refl {k : Type} [CommRing k] {G : Type} [Group G]
    (C : GChainComplex k G) (n : ℕ) (x : (C.obj n).carrier) :
    castObj C rfl x = x := rfl

private theorem castObj_add {k : Type} [CommRing k] {G : Type} [Group G]
    (C : GChainComplex k G) {n₁ n₂ : ℕ} (h : n₁ = n₂) (x y : (C.obj n₁).carrier) :
    castObj C h (x + y) = castObj C h x + castObj C h y := by
  subst h; rfl

private theorem castObj_smul {k : Type} [CommRing k] {G : Type} [Group G]
    (C : GChainComplex k G) {n₁ n₂ : ℕ} (h : n₁ = n₂) (r : k) (x : (C.obj n₁).carrier) :
    castObj C h (r • x) = r • castObj C h x := by
  subst h; rfl

private theorem castObj_act {k : Type} [CommRing k] {G : Type} [Group G]
    (C : GChainComplex k G) {n₁ n₂ : ℕ} (h : n₁ = n₂) (g : G) (x : (C.obj n₁).carrier) :
    castObj C h ((C.obj n₁).act g x) = (C.obj n₂).act g (castObj C h x) := by
  subst h; rfl

private theorem castObj_zero {k : Type} [CommRing k] {G : Type} [Group G]
    (C : GChainComplex k G) {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    castObj C h (0 : (C.obj n₁).carrier) = 0 := by
  subst h; rfl

private theorem castObj_trans {k : Type} [CommRing k] {G : Type} [Group G]
    (C : GChainComplex k G) {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃)
    (x : (C.obj n₁).carrier) :
    castObj C h₂ (castObj C h₁ x) = castObj C (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private theorem list_prod_map_perm {α M : Type} [CommMonoid M]
    (l : List α) (f : α → α) (hf : Function.Bijective f)
    (hnd : l.Nodup) (hmem : ∀ x, x ∈ l) (g : α → M) :
    (l.map fun i => g (f i)).prod = (l.map g).prod := by
  have hperm : (l.map f).Perm l := by
    refine (List.perm_ext_iff_of_nodup (hnd.map hf.1) hnd).mpr fun x => ?_
    simp only [List.mem_map, hmem, iff_true]
    rcases hf.2 x with ⟨y, hy⟩
    exact ⟨y, trivial, hy⟩
  change (l.map (g ∘ f)).prod = (l.map g).prod
  rw [← List.map_map]
  exact (hperm.map g).prod_eq

private theorem list_sum_add_comm_perm {α M : Type} [AddCommMonoid M]
    (l : List α) (f : α → α) (hf : Function.Bijective f)
    (hnd : l.Nodup) (hmem : ∀ x, x ∈ l) (g : α → M) :
    (l.map fun i => g (f i)).sum = (l.map g).sum := by
  have hperm : (l.map f).Perm l := by
    refine (List.perm_ext_iff_of_nodup (hnd.map hf.1) hnd).mpr fun x => ?_
    simp only [List.mem_map, hmem, iff_true]
    rcases hf.2 x with ⟨y, hy⟩
    exact ⟨y, trivial, hy⟩
  change (l.map (g ∘ f)).sum = (l.map g).sum
  rw [← List.map_map]
  exact (hperm.map g).sum_eq

private theorem list_prod_mul {α M : Type} [CommMonoid M]
    (l : List α) (f g : α → M) :
    (l.map fun x => f x * g x).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [mul_assoc, ← mul_assoc (g x), mul_comm (g x), mul_assoc, ← mul_assoc]

private theorem list_sum_add {α M : Type} [AddCommMonoid M]
    (l : List α) (f g : α → M) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [add_assoc, ← add_assoc (g x), add_comm (g x), add_assoc, ← add_assoc]

private theorem list_sum_zero {α M : Type} [AddCommMonoid M] (l : List α) :
    (l.map fun _ => (0 : M)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp

private theorem list_sum_smul {α k M : Type} [CommRing k] [AddCommGroup M] [Module k M]
    (l : List α) (c : k) (f : α → M) :
    (l.map fun x => c • f x).sum = c • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, smul_add]

private theorem list_sum_map_comm {α β M : Type} [AddCommMonoid M]
    (l₁ : List α) (l₂ : List β) (f : α → β → M) :
    (l₁.map fun a => (l₂.map fun b => f a b).sum).sum =
    (l₂.map fun b => (l₁.map fun a => f a b).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← list_sum_add]

private theorem list_sum_eq_single {α M : Type} [AddCommMonoid M] [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (a : α) (ha : a ∈ l) (f : α → M)
    (h0 : ∀ x ∈ l, x ≠ a → f x = 0) :
    (l.map f).sum = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · have hrest : (xs.map f).sum = 0 := by
        have hcongr : xs.map f = xs.map (fun _ => (0 : M)) :=
          List.map_congr_left fun y hy => h0 y (List.mem_cons_of_mem _ hy) (fun h => hnd.1 (h ▸ hy))
        rw [hcongr, list_sum_zero]
      rw [hrest, add_zero]
    · have hx0 : f x = 0 := h0 x List.mem_cons_self (fun h => hnd.1 (h ▸ hxs))
      rw [hx0, zero_add]
      exact ih hnd.2 hxs (fun y hy hne => h0 y (List.mem_cons_of_mem _ hy) hne)

/-! ### Section 2: `TensorIndObj` Universal Property and Induction -/

private theorem tensorInd_ind {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d m : ℕ}
    {C : GChainComplex k (HSub H)} {P : TensorIndObj C d m → Prop}
    (hzero : P 0)
    (hpure : ∀ t : TensorTuple C d m, P (tensorPure t))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : k) x, P x → P (r • x))
    (x : TensorIndObj C d m) : P x := by
  refine Quot.ind (fun e => ?_) x
  induction e with
  | zero => exact hzero
  | pure t => exact hpure t
  | add e₁ e₂ ih₁ ih₂ => exact hadd (Quot.mk _ e₁) (Quot.mk _ e₂) ih₁ ih₂
  | smul r e ih => exact hsmul r (Quot.mk _ e) ih

private theorem tensorLift_pure {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d m : ℕ}
    {C : GChainComplex k (HSub H)} {M : Type} [AddCommGroup M] [Module k M]
    (f : TensorTuple C d m → M)
    (hadd) (hsmul) (t : TensorTuple C d m) :
    tensorLift f hadd hsmul (tensorPure t) = f t := rfl

private theorem tensorLift_zero {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d m : ℕ}
    {C : GChainComplex k (HSub H)} {M : Type} [AddCommGroup M] [Module k M]
    (f : TensorTuple C d m → M) (hadd) (hsmul) :
    tensorLift f hadd hsmul 0 = 0 := rfl

private theorem tensorLift_add {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d m : ℕ}
    {C : GChainComplex k (HSub H)} {M : Type} [AddCommGroup M] [Module k M]
    (f : TensorTuple C d m → M) (hadd) (hsmul) (x y : TensorIndObj C d m) :
    tensorLift f hadd hsmul (x + y) =
      tensorLift f hadd hsmul x + tensorLift f hadd hsmul y := by
  induction x using Quot.ind with | _ e₁ =>
  induction y using Quot.ind with | _ e₂ => rfl

private theorem tensorLift_smul {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d m : ℕ}
    {C : GChainComplex k (HSub H)} {M : Type} [AddCommGroup M] [Module k M]
    (f : TensorTuple C d m → M) (hadd) (hsmul) (r : k) (x : TensorIndObj C d m) :
    tensorLift f hadd hsmul (r • x) = r • tensorLift f hadd hsmul x := by
  induction x using Quot.ind with | _ e => rfl

private theorem tensorLift_list_sum {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d m : ℕ}
    {C : GChainComplex k (HSub H)} {M : Type} [AddCommGroup M] [Module k M]
    (f : TensorTuple C d m → M) (hadd) (hsmul) {α : Type} (l : List α)
    (g : α → TensorIndObj C d m) :
    tensorLift f hadd hsmul (l.map g).sum = (l.map fun a => tensorLift f hadd hsmul (g a)).sum := by
  induction l with
  | nil => exact tensorLift_zero f hadd hsmul
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, tensorLift_add, ih]

private theorem tensorPure_add {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d m : ℕ}
    {C : GChainComplex k (HSub H)} (a : Fin d → ℕ) (ha : ((List.finRange d).map a).sum = m)
    (v : ∀ j : Fin d, (C.obj (a j)).carrier) (i : Fin d) (x y : (C.obj (a i)).carrier) :
    tensorPure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i (x + y)⟩ =
      tensorPure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i x⟩ +
      tensorPure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i y⟩ :=
  Quot.sound (.pure_add a ha v i x y)

private theorem tensorPure_smul {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d m : ℕ}
    {C : GChainComplex k (HSub H)} (a : Fin d → ℕ) (ha : ((List.finRange d).map a).sum = m)
    (v : ∀ j : Fin d, (C.obj (a j)).carrier) (i : Fin d) (r : k) (x : (C.obj (a i)).carrier) :
    tensorPure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i (r • x)⟩ =
      r • tensorPure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i x⟩ :=
  Quot.sound (.pure_smul a ha v i r x)

private theorem tensorPure_zero {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d m : ℕ}
    {C : GChainComplex k (HSub H)} (a : Fin d → ℕ) (ha : ((List.finRange d).map a).sum = m)
    (v : ∀ j : Fin d, (C.obj (a j)).carrier) (i : Fin d) :
    tensorPure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i 0⟩ = 0 := by
  have h0 : (0 : (C.obj (a i)).carrier) = (0 : k) • (0 : (C.obj (a i)).carrier) := by simp
  conv_lhs => rw [h0]
  rw [tensorPure_smul, zero_smul]

private theorem tensorPure_sub {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d m : ℕ}
    {C : GChainComplex k (HSub H)} (a : Fin d → ℕ) (ha : ((List.finRange d).map a).sum = m)
    (v : ∀ j : Fin d, (C.obj (a j)).carrier) (i : Fin d) (x y : (C.obj (a i)).carrier) :
    tensorPure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i (x - y)⟩ =
      tensorPure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i x⟩ -
      tensorPure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i y⟩ := by
  have hsub : x - y = x + (-1 : k) • y := by simp [sub_eq_add_neg]
  rw [hsub, tensorPure_add, tensorPure_smul, neg_one_smul, sub_eq_add_neg]

/-! ### Section 3: Transversal Monomial Identities & Koszul Sign Cocycle Laws -/

private theorem trans_perm_one {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    (T : Transversal H d) (i : Fin d) : T.perm 1 i = i := by
  have h := T.decomp 1 i
  rw [one_mul] at h
  exact T.unique_rep (T.perm 1 i) i (T.sub 1 i) h.symm

private theorem trans_sub_one {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    (T : Transversal H d) (i : Fin d) : T.sub 1 i = 1 := by
  have h := T.decomp 1 i
  rw [one_mul, trans_perm_one T i] at h
  apply Subtype.ext
  exact mul_left_cancel (a := T.rep i) (by change T.rep i * (T.sub 1 i).1 = T.rep i * 1; rw [← h, mul_one])

private theorem trans_perm_mul {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    (T : Transversal H d) (g₁ g₂ : G) (i : Fin d) :
    T.perm (g₁ * g₂) i = T.perm g₁ (T.perm g₂ i) := by
  have h1 := T.decomp (g₁ * g₂) i
  have h2 := T.decomp g₂ i
  have h3 := T.decomp g₁ (T.perm g₂ i)
  have hcomb : T.rep (T.perm (g₁ * g₂) i) * (T.sub (g₁ * g₂) i).1 =
      T.rep (T.perm g₁ (T.perm g₂ i)) * ((T.sub g₁ (T.perm g₂ i)).1 * (T.sub g₂ i).1) := by
    rw [← h1, mul_assoc, h2, ← mul_assoc, h3, mul_assoc]
  have hmul : T.rep (T.perm (g₁ * g₂) i) *
      ((T.sub (g₁ * g₂) i).1 * ((T.sub g₁ (T.perm g₂ i)).1 * (T.sub g₂ i).1)⁻¹) =
      T.rep (T.perm g₁ (T.perm g₂ i)) := by
    rw [← mul_assoc, hcomb, mul_assoc, mul_inv_cancel, mul_one]
  exact T.unique_rep _ _ ⟨_, H.mul_mem (T.sub (g₁ * g₂) i).2
    (H.inv_mem (H.mul_mem (T.sub g₁ (T.perm g₂ i)).2 (T.sub g₂ i).2))⟩ hmul

private theorem trans_sub_mul {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    (T : Transversal H d) (g₁ g₂ : G) (i : Fin d) :
    T.sub (g₁ * g₂) i = T.sub g₁ (T.perm g₂ i) * T.sub g₂ i := by
  have h1 := T.decomp (g₁ * g₂) i
  have h2 := T.decomp g₂ i
  have h3 := T.decomp g₁ (T.perm g₂ i)
  have hcomb : T.rep (T.perm (g₁ * g₂) i) * (T.sub (g₁ * g₂) i).1 =
      T.rep (T.perm (g₁ * g₂) i) * ((T.sub g₁ (T.perm g₂ i)).1 * (T.sub g₂ i).1) := by
    rw [← h1, mul_assoc, h2, ← mul_assoc, h3, mul_assoc, trans_perm_mul]
  exact Subtype.ext (mul_left_cancel hcomb)

private theorem trans_perm_inv_left {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    (T : Transversal H d) (g : G) (i : Fin d) : T.perm g⁻¹ (T.perm g i) = i := by
  rw [← trans_perm_mul, inv_mul_cancel, trans_perm_one]

private theorem trans_perm_inv_right {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    (T : Transversal H d) (g : G) (i : Fin d) : T.perm g (T.perm g⁻¹ i) = i := by
  rw [← trans_perm_mul, mul_inv_cancel, trans_perm_one]

private theorem trans_perm_bijective {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    (T : Transversal H d) (g : G) : Function.Bijective (T.perm g) :=
  ⟨fun a b hab => by rw [← trans_perm_inv_left T g a, ← trans_perm_inv_left T g b, hab],
   fun b => ⟨T.perm g⁻¹ b, trans_perm_inv_right T g b⟩⟩

private theorem koszulSign_id {d : ℕ} (a : Fin d → ℕ) : koszulSign id a = 1 := by
  unfold koszulSign
  have h1 : ∀ (l : List (Fin d)),
      (l.map fun i => ((List.finRange d).map fun j =>
        if i.val < j.val ∧ j.val < i.val then degSign (a i * a j) else 1).prod).prod = 1 := by
    intro l; induction l with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.prod_cons, ih, mul_one]
      have h2 : ∀ (m : List (Fin d)),
          (m.map fun j => if i.val < j.val ∧ j.val < i.val then degSign (a i * a j) else 1).prod = 1 := by
        intro m; induction m with
        | nil => rfl
        | cons j js ihj =>
          have hlt : ¬ (i.val < j.val ∧ j.val < i.val) := fun ⟨h1, h2⟩ => Nat.lt_asymm h1 h2
          simp only [List.map_cons, List.prod_cons, hlt, ↓reduceIte, ihj, one_mul]
      exact h2 (List.finRange d)
  exact h1 (List.finRange d)

private theorem koszulSign_mul {d : ℕ} (σ₁ σ₂ σ₂inv : Fin d → Fin d)
    (hbij₁ : Function.Bijective σ₁) (hbij₂ : Function.Bijective σ₂)
    (hinv : ∀ i, σ₂inv (σ₂ i) = i) (a : Fin d → ℕ) :
    koszulSign (σ₁ ∘ σ₂) a = koszulSign σ₁ (fun j => a (σ₂inv j)) * koszulSign σ₂ a := by
  let bit (f : Fin d → Fin d) (b : Fin d → ℕ) (i j : Fin d) : ℤ :=
    if i.val < j.val ∧ (f j).val < (f i).val then degSign (b i * b j) else 1
  have hks : ∀ f b, koszulSign f b =
      ((List.finRange d).map fun i => ((List.finRange d).map fun j => bit f b i j).prod).prod :=
    fun _ _ => rfl
  rw [hks, hks, hks]
  let b₁ : Fin d → ℕ := fun j => a (σ₂inv j)
  have hb₁ : ∀ i, b₁ (σ₂ i) = a i := fun i => congrArg a (hinv i)
  have hpt : ∀ i j : Fin d, i.val < j.val →
      bit (σ₁ ∘ σ₂) a i j =
        bit σ₂ a i j * (bit σ₁ b₁ (σ₂ i) (σ₂ j) * bit σ₁ b₁ (σ₂ j) (σ₂ i)) := by
    intro i j hij
    have hne : σ₂ i ≠ σ₂ j := fun h => absurd (hbij₂.1 h) (Fin.ne_of_lt hij)
    have hne' : σ₁ (σ₂ i) ≠ σ₁ (σ₂ j) := fun h => hne (hbij₁.1 h)
    dsimp only [bit, Function.comp_apply]
    rw [hb₁ i, hb₁ j]
    have hcases : (σ₂ i).val < (σ₂ j).val ∨ (σ₂ j).val < (σ₂ i).val :=
      Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hcases' : (σ₁ (σ₂ i)).val < (σ₁ (σ₂ j)).val ∨ (σ₁ (σ₂ j)).val < (σ₁ (σ₂ i)).val :=
      Nat.lt_or_gt_of_ne (fun h => hne' (Fin.ext h))
    have hsq := degSign_mul_self (a i * a j)
    have hcomm : a j * a i = a i * a j := Nat.mul_comm _ _
    rcases hcases with h1 | h1 <;> rcases hcases' with h2 | h2 <;>
      simp only [hij, h1, h2, Nat.lt_asymm h1, Nat.lt_asymm h2, and_self, and_false, false_and,
        ↓reduceIte, mul_one, one_mul, hcomm, hsq]
  have hpt_all : ∀ i j : Fin d,
      bit (σ₁ ∘ σ₂) a i j =
        bit σ₂ a i j *
          (if i.val < j.val then bit σ₁ b₁ (σ₂ i) (σ₂ j) * bit σ₁ b₁ (σ₂ j) (σ₂ i) else 1) := by
    intro i j
    by_cases hij : i.val < j.val
    · simp only [hij]; exact hpt i j hij
    · simp only [bit, hij, false_and, ↓reduceIte, mul_one]
  let l := List.finRange d
  have hstep1 : (l.map fun i => (l.map fun j => bit (σ₁ ∘ σ₂) a i j).prod).prod =
      (l.map fun i => (l.map fun j => bit σ₂ a i j).prod).prod *
      (l.map fun i => (l.map fun j =>
        if i.val < j.val then bit σ₁ b₁ (σ₂ i) (σ₂ j) * bit σ₁ b₁ (σ₂ j) (σ₂ i) else 1).prod).prod := by
    rw [← list_prod_mul]
    congr 1; refine List.map_congr_left fun i _ => ?_
    rw [← list_prod_mul]; congr 1; refine List.map_congr_left fun j _ => hpt_all i j
  rw [hstep1, mul_comm]
  congr 1
  have hdiag : ∀ x : Fin d, bit σ₁ b₁ x x = 1 := fun x => by simp [bit]
  have hdouble : ∀ (m : List (Fin d)),
      (m.map fun i => (m.map fun j =>
        if i.val < j.val then bit σ₁ b₁ (σ₂ i) (σ₂ j) * bit σ₁ b₁ (σ₂ j) (σ₂ i) else 1).prod).prod =
      (m.map fun i => (m.map fun j => bit σ₁ b₁ (σ₂ i) (σ₂ j)).prod).prod := by
    intro m; induction m with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, Nat.lt_irrefl, ↓reduceIte, one_mul, hdiag]
      rw [list_prod_mul xs, ih]
      have hrest2 : (xs.map fun i => bit σ₁ b₁ (σ₂ i) (σ₂ x) *
          (xs.map fun j => bit σ₁ b₁ (σ₂ i) (σ₂ j)).prod).prod =
        (xs.map fun i => bit σ₁ b₁ (σ₂ i) (σ₂ x)).prod *
        (xs.map fun i => (xs.map fun j => bit σ₁ b₁ (σ₂ i) (σ₂ j)).prod).prod :=
        list_prod_mul xs _ _
      rw [hrest2, ← mul_assoc, ← mul_assoc]
      congr 1
      have hpair : (xs.map fun j =>
            if x.val < j.val then bit σ₁ b₁ (σ₂ x) (σ₂ j) * bit σ₁ b₁ (σ₂ j) (σ₂ x) else 1).prod *
          (xs.map fun i =>
            if i.val < x.val then bit σ₁ b₁ (σ₂ i) (σ₂ x) * bit σ₁ b₁ (σ₂ x) (σ₂ i) else 1).prod =
          (xs.map fun j => bit σ₁ b₁ (σ₂ x) (σ₂ j) * bit σ₁ b₁ (σ₂ j) (σ₂ x)).prod := by
        rw [← list_prod_mul]
        congr 1; refine List.map_congr_left fun y _ => ?_
        rcases lt_trichotomy x.val y.val with hlt | heq | hgt
        · simp [hlt, Nat.lt_asymm hlt]
        · have hyx : y = x := Fin.ext heq.symm
          subst hyx; simp [hdiag]
        · simp [hgt, Nat.lt_asymm hgt, mul_comm]
      rw [hpair, list_prod_mul]
  rw [hdouble l]
  have hreind : ∀ (F : Fin d → ℤ), (l.map fun i => F (σ₂ i)).prod = (l.map F).prod :=
    fun F => list_prod_map_perm l σ₂ hbij₂ (List.nodup_finRange d) List.mem_finRange F
  have hinner : (l.map fun i => (l.map fun j => bit σ₁ b₁ (σ₂ i) (σ₂ j)).prod).prod =
      (l.map fun i => (l.map fun j => bit σ₁ b₁ (σ₂ i) j).prod).prod := by
    congr 1; refine List.map_congr_left fun i _ => hreind (fun j => bit σ₁ b₁ (σ₂ i) j)
  rw [hinner]
  exact hreind (fun i => (l.map fun j => bit σ₁ b₁ i j).prod)

private theorem degSign_prefixDegSum {d : ℕ} (a : Fin d → ℕ) (r : Fin d) :
    degSign (prefixDegSum a r) =
      ((List.finRange d).map fun j => if j.val < r.val then degSign (a j) else 1).prod := by
  unfold prefixDegSum
  have haux : ∀ (l : List (Fin d)),
      degSign ((l.filterMap fun j => if j.val < r.val then some (a j) else none).sum) =
      (l.map fun j => if j.val < r.val then degSign (a j) else 1).prod := by
    intro l; induction l with
    | nil => rfl
    | cons j js ih =>
      by_cases h : j.val < r.val
      · simp only [List.filterMap_cons, h, ↓reduceIte, List.sum_cons, degSign_add,
          List.map_cons, List.prod_cons, ih]
      · simp only [List.filterMap_cons, h, ↓reduceIte, List.map_cons, List.prod_cons, one_mul, ih]
  exact haux (List.finRange d)

private theorem koszulSign_diff_compat {d : ℕ} (σ σinv : Fin d → Fin d)
    (hbij : Function.Bijective σ) (hinv : ∀ i, σinv (σ i) = i)
    (a : Fin d → ℕ) (r : Fin d) (n : ℕ) (hr : a r = n + 1) :
    koszulSign σ a * degSign (prefixDegSum (fun j => a (σinv j)) (σ r)) =
      degSign (prefixDegSum a r) * koszulSign σ (fun j => if j = r then n else a j) := by
  let a' : Fin d → ℕ := fun j => if j = r then n else a j
  have hmul_eq : ∀ u v : ℤ, (u * u = 1) → (v * v = 1) →
      (u * v = 1 → u = v) := by
    intro u v hu _ huv
    calc u = u * 1 := (mul_one u).symm
      _ = u * (u * v) := by rw [huv]
      _ = (u * u) * v := by ring
      _ = v := by rw [hu, one_mul]
  have hks_sq : ∀ (f : Fin d → Fin d) (b : Fin d → ℕ), koszulSign f b * koszulSign f b = 1 := by
    intro f b
    unfold koszulSign
    rw [← list_prod_mul]
    have h1 : ∀ (l : List (Fin d)),
        (l.map fun i =>
          ((List.finRange d).map fun j =>
            if i.val < j.val ∧ (f j).val < (f i).val then degSign (b i * b j) else 1).prod *
          ((List.finRange d).map fun j =>
            if i.val < j.val ∧ (f j).val < (f i).val then degSign (b i * b j) else 1).prod).prod = 1 := by
      intro l; induction l with
      | nil => rfl
      | cons i is ih =>
        simp only [List.map_cons, List.prod_cons, ih, mul_one]
        rw [← list_prod_mul]
        have h2 : ∀ (m : List (Fin d)),
            (m.map fun j =>
              (if i.val < j.val ∧ (f j).val < (f i).val then degSign (b i * b j) else 1) *
              (if i.val < j.val ∧ (f j).val < (f i).val then degSign (b i * b j) else 1)).prod = 1 := by
          intro m; induction m with
          | nil => rfl
          | cons j js ihj =>
            simp only [List.map_cons, List.prod_cons, ihj, mul_one]
            split_ifs
            · exact degSign_mul_self _
            · rfl
        exact h2 (List.finRange d)
    exact h1 (List.finRange d)
  have hratio_ks : koszulSign σ a * koszulSign σ a' =
      ((List.finRange d).map fun j =>
        if (r.val < j.val ∧ (σ j).val < (σ r).val) ∨ (j.val < r.val ∧ (σ r).val < (σ j).val)
        then degSign (a j) else 1).prod := by
    unfold koszulSign
    rw [← list_prod_mul]
    let l := List.finRange d
    have hinner : ∀ i : Fin d,
        (l.map fun j => if i.val < j.val ∧ (σ j).val < (σ i).val then degSign (a i * a j) else 1).prod *
        (l.map fun j => if i.val < j.val ∧ (σ j).val < (σ i).val then degSign (a' i * a' j) else 1).prod =
        (l.map fun j =>
          if i.val < j.val ∧ (σ j).val < (σ i).val then
            if i = r then degSign (a j)
            else if j = r then degSign (a i)
            else 1
          else 1).prod := by
      intro i
      rw [← list_prod_mul]
      congr 1; refine List.map_congr_left fun j _ => ?_
      by_cases hij : i.val < j.val ∧ (σ j).val < (σ i).val
      · simp only [hij]
        by_cases hir : i = r
        · subst hir
          have hjr : j ≠ i := Fin.ne_of_gt hij.1
          simp only [↓reduceIte, a', hjr, hr]
          have hmul : (n + 1) * a j = n * a j + a j := by ring
          rw [hmul, degSign_add]
          calc (degSign (n * a j) * degSign (a j)) * degSign (n * a j)
              = (degSign (n * a j) * degSign (n * a j)) * degSign (a j) := by ring
            _ = degSign (a j) := by rw [degSign_mul_self, one_mul]
        · by_cases hjr : j = r
          · subst hjr
            simp only [hir, ↓reduceIte, a', hr]
            have hmul : a i * (n + 1) = a i * n + a i := by ring
            rw [hmul, degSign_add]
            calc (degSign (a i * n) * degSign (a i)) * degSign (a i * n)
                = (degSign (a i * n) * degSign (a i * n)) * degSign (a i) := by ring
              _ = degSign (a i) := by rw [degSign_mul_self, one_mul]
          · simp only [hir, hjr, ↓reduceIte, a']
            exact degSign_mul_self _
      · simp only [hij, ↓reduceIte, mul_one]
    have h1 : (l.map fun i =>
        (l.map fun j => if i.val < j.val ∧ (σ j).val < (σ i).val then degSign (a i * a j) else 1).prod *
        (l.map fun j => if i.val < j.val ∧ (σ j).val < (σ i).val then degSign (a' i * a' j) else 1).prod).prod =
        (l.map fun i => (l.map fun j =>
          if i.val < j.val ∧ (σ j).val < (σ i).val then
            if i = r then degSign (a j) else if j = r then degSign (a i) else 1
          else 1).prod).prod := by
      congr 1; exact List.map_congr_left fun i _ => hinner i
    rw [h1]
    have hsplit_pair : ∀ i j : Fin d,
        (if i.val < j.val ∧ (σ j).val < (σ i).val then
          if i = r then degSign (a j) else if j = r then degSign (a i) else 1
        else 1) =
        (if i = r ∧ i.val < j.val ∧ (σ j).val < (σ i).val then degSign (a j) else 1) *
        (if j = r ∧ i.val < j.val ∧ (σ j).val < (σ i).val then degSign (a i) else 1) := by
      intro i j
      by_cases hij : i.val < j.val ∧ (σ j).val < (σ i).val
      · by_cases hir : i = r
        · have hjr : j ≠ r := fun h => absurd (hir ▸ h) (Fin.ne_of_gt hij.1)
          simp [hir, hjr]
        · by_cases hjr : j = r
          · simp [hir, hjr]
          · simp [hir, hjr]
      · simp [hij]
    have h2 : (l.map fun i => (l.map fun j =>
          if i.val < j.val ∧ (σ j).val < (σ i).val then
            if i = r then degSign (a j) else if j = r then degSign (a i) else 1
          else 1).prod).prod =
        (l.map fun i => (l.map fun j =>
          if i = r ∧ i.val < j.val ∧ (σ j).val < (σ i).val then degSign (a j) else 1).prod).prod *
        (l.map fun i => (l.map fun j =>
          if j = r ∧ i.val < j.val ∧ (σ j).val < (σ i).val then degSign (a i) else 1).prod).prod := by
      rw [← list_prod_mul]
      congr 1; refine List.map_congr_left fun i _ => ?_
      rw [← list_prod_mul]; congr 1; exact List.map_congr_left fun j _ => hsplit_pair i j
    rw [h2]
    have hsingle_prod : ∀ (f : Fin d → ℤ),
        (l.map fun i => if i = r then f i else 1).prod = f r := by
      intro f
      have haux : ∀ (m : List (Fin d)), m.Nodup → r ∈ m →
          (m.map fun i => if i = r then f i else 1).prod = f r := by
        intro m hnd hmem; induction m with
        | nil => cases hmem
        | cons x xs ih =>
          simp only [List.nodup_cons] at hnd
          simp only [List.map_cons, List.prod_cons]
          rcases List.mem_cons.mp hmem with rfl | hxs
          · simp only [↓reduceIte]
            have h1s : (xs.map fun i => if i = r then f i else 1).prod = 1 := by
              have hc : xs.map (fun i => if i = r then f i else 1) = xs.map (fun _ => (1 : ℤ)) :=
                List.map_congr_left fun y hy => by
                  have hne : y ≠ r := fun h => hnd.1 (h ▸ hy)
                  simp [hne]
              rw [hc]; induction xs with | nil => rfl | cons _ _ _ => simp
            rw [h1s, mul_one]
          · have hne : x ≠ r := fun h => hnd.1 (h ▸ hxs)
            simp only [hne, ↓reduceIte, one_mul]
            exact ih hnd.2 hxs
      exact haux l (List.nodup_finRange d) (List.mem_finRange r)
    have hpart1 : (l.map fun i => (l.map fun j =>
        if i = r ∧ i.val < j.val ∧ (σ j).val < (σ i).val then degSign (a j) else 1).prod).prod =
        (l.map fun j => if r.val < j.val ∧ (σ j).val < (σ r).val then degSign (a j) else 1).prod := by
      have hrew : (l.map fun i => (l.map fun j =>
          if i = r ∧ i.val < j.val ∧ (σ j).val < (σ i).val then degSign (a j) else 1).prod) =
        (l.map fun i => if i = r then (l.map fun j =>
          if r.val < j.val ∧ (σ j).val < (σ r).val then degSign (a j) else 1).prod else 1) := by
        refine List.map_congr_left fun i _ => ?_
        by_cases hir : i = r
        · subst hir; simp
        · simp only [hir, false_and, ↓reduceIte]
          have : ∀ (m : List (Fin d)), (m.map fun _ => (1 : ℤ)).prod = 1 := fun m => by
            induction m with | nil => rfl | cons _ _ _ => simp
          exact this l
      rw [hrew, hsingle_prod]
    have hpart2 : (l.map fun i => (l.map fun j =>
        if j = r ∧ i.val < j.val ∧ (σ j).val < (σ i).val then degSign (a i) else 1).prod).prod =
        (l.map fun i => if i.val < r.val ∧ (σ r).val < (σ i).val then degSign (a i) else 1).prod := by
      congr 1; refine List.map_congr_left fun i _ => ?_
      have hrew : (l.map fun j =>
          if j = r ∧ i.val < j.val ∧ (σ j).val < (σ i).val then degSign (a i) else 1) =
        (l.map fun j => if j = r then
          (if i.val < r.val ∧ (σ r).val < (σ i).val then degSign (a i) else 1) else 1) := by
        refine List.map_congr_left fun j _ => ?_
        by_cases hjr : j = r
        · subst hjr; simp
        · simp [hjr]
      rw [hrew, hsingle_prod]
    rw [hpart1, hpart2, ← list_prod_mul]
    congr 1; refine List.map_congr_left fun j _ => ?_
    by_cases hlt : r.val < j.val
    · have hngt : ¬ (j.val < r.val) := Nat.lt_asymm hlt
      simp [hlt, hngt]
    · by_cases hgt : j.val < r.val
      · simp [hlt, hgt]
      · simp [hlt, hgt]
  have hratio_pref : degSign (prefixDegSum (fun j => a (σinv j)) (σ r)) * degSign (prefixDegSum a r) =
      ((List.finRange d).map fun j =>
        if (r.val < j.val ∧ (σ j).val < (σ r).val) ∨ (j.val < r.val ∧ (σ r).val < (σ j).val)
        then degSign (a j) else 1).prod := by
    rw [degSign_prefixDegSum, degSign_prefixDegSum]
    have hreind : ((List.finRange d).map fun j =>
        if j.val < (σ r).val then degSign (a (σinv j)) else 1).prod =
        ((List.finRange d).map fun j =>
        if (σ j).val < (σ r).val then degSign (a j) else 1).prod := by
      have := list_prod_map_perm (List.finRange d) σ hbij (List.nodup_finRange d)
        List.mem_finRange (fun j => if j.val < (σ r).val then degSign (a (σinv j)) else 1)
      rw [← this]
      congr 1; refine List.map_congr_left fun j _ => ?_
      rw [hinv j]
    rw [hreind, ← list_prod_mul]
    congr 1; refine List.map_congr_left fun j _ => ?_
    rcases lt_trichotomy j.val r.val with hlt | heq | hgt
    · have hne : σ j ≠ σ r := fun h => absurd (hbij.1 h) (Fin.ne_of_lt hlt)
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hs1 | hs2
      · simp [hlt, Nat.lt_asymm hlt, hs1, Nat.lt_asymm hs1, degSign_mul_self]
      · simp [hlt, Nat.lt_asymm hlt, hs2, Nat.lt_asymm hs2]
    · have hjr : j = r := Fin.ext heq
      subst hjr; simp
    · have hne : σ j ≠ σ r := fun h => absurd (hbij.1 h) (Fin.ne_of_gt hgt)
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hs1 | hs2
      · simp [hgt, Nat.lt_asymm hgt, hs1, Nat.lt_asymm hs1]
      · simp [hgt, Nat.lt_asymm hgt, hs2, Nat.lt_asymm hs2]
  have hprod : (koszulSign σ a * degSign (prefixDegSum (fun j => a (σinv j)) (σ r))) *
      (degSign (prefixDegSum a r) * koszulSign σ a') = 1 := by
    calc (koszulSign σ a * degSign (prefixDegSum (fun j => a (σinv j)) (σ r))) *
          (degSign (prefixDegSum a r) * koszulSign σ a')
        = (koszulSign σ a * koszulSign σ a') *
          (degSign (prefixDegSum (fun j => a (σinv j)) (σ r)) * degSign (prefixDegSum a r)) := by ring
      _ = ((List.finRange d).map fun j =>
            if (r.val < j.val ∧ (σ j).val < (σ r).val) ∨ (j.val < r.val ∧ (σ r).val < (σ j).val)
            then degSign (a j) else 1).prod *
          ((List.finRange d).map fun j =>
            if (r.val < j.val ∧ (σ j).val < (σ r).val) ∨ (j.val < r.val ∧ (σ r).val < (σ j).val)
            then degSign (a j) else 1).prod := by rw [hratio_ks, hratio_pref]
      _ = 1 := by
        rw [← list_prod_mul]
        have haux : ∀ (m : List (Fin d)),
            (m.map fun j =>
              (if (r.val < j.val ∧ (σ j).val < (σ r).val) ∨ (j.val < r.val ∧ (σ r).val < (σ j).val)
               then degSign (a j) else 1) *
              (if (r.val < j.val ∧ (σ j).val < (σ r).val) ∨ (j.val < r.val ∧ (σ r).val < (σ j).val)
               then degSign (a j) else 1)).prod = 1 := by
          intro m; induction m with
          | nil => rfl
          | cons j js ih =>
            simp only [List.map_cons, List.prod_cons, ih, mul_one]
            split_ifs
            · exact degSign_mul_self _
            · rfl
        exact haux (List.finRange d)
  have hu : (koszulSign σ a * degSign (prefixDegSum (fun j => a (σinv j)) (σ r))) *
      (koszulSign σ a * degSign (prefixDegSum (fun j => a (σinv j)) (σ r))) = 1 := by
    calc _ = (koszulSign σ a * koszulSign σ a) *
            (degSign (prefixDegSum (fun j => a (σinv j)) (σ r)) *
             degSign (prefixDegSum (fun j => a (σinv j)) (σ r))) := by ring
      _ = 1 := by rw [hks_sq, degSign_mul_self, mul_one]
  have hv : (degSign (prefixDegSum a r) * koszulSign σ a') *
      (degSign (prefixDegSum a r) * koszulSign σ a') = 1 := by
    calc _ = (degSign (prefixDegSum a r) * degSign (prefixDegSum a r)) *
            (koszulSign σ a' * koszulSign σ a') := by ring
      _ = 1 := by rw [degSign_mul_self, hks_sq, mul_one]
  exact hmul_eq _ _ hu hv hprod

/-! ### Section 4: Part 1 — Monomial Tensor Induction as a `kG`-Chain Complex & Degree-`d` Functor -/

private theorem tensorIndAct_add {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} (T : Transversal H d) (C : GChainComplex k (HSub H))
    (m : ℕ) (g : G) (x y : TensorIndObj C d m) :
    tensorIndAct T C m g (x + y) = tensorIndAct T C m g x + tensorIndAct T C m g y := by
  unfold tensorIndAct; exact tensorLift_add _ _ _ x y

private theorem tensorIndAct_smul {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} (T : Transversal H d) (C : GChainComplex k (HSub H))
    (m : ℕ) (g : G) (r : k) (x : TensorIndObj C d m) :
    tensorIndAct T C m g (r • x) = r • tensorIndAct T C m g x := by
  unfold tensorIndAct; exact tensorLift_smul _ _ _ r x

private theorem tensorIndAct_one {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} (T : Transversal H d) (C : GChainComplex k (HSub H))
    (m : ℕ) (x : TensorIndObj C d m) :
    tensorIndAct T C m 1 x = x := by
  refine tensorInd_ind (P := fun x => tensorIndAct T C m 1 x = x) ?_ ?_ ?_ ?_ x
  · unfold tensorIndAct; exact tensorLift_zero _ _ _
  · intro t
    change ((koszulSign (T.perm 1) t.deg : ℤ) : k) • tensorPure _ = tensorPure t
    have hperm : T.perm 1 = id := funext (trans_perm_one T)
    rw [hperm, koszulSign_id, Int.cast_one, one_smul]
    congr 1
    cases t with
    | mk deg sum_eq vec =>
      have hdeg : (fun j => deg (T.perm 1⁻¹ j)) = deg := funext fun j => by
        rw [inv_one, trans_perm_one]
      have htuple : ∀ (a₁ a₂ : Fin d → ℕ) (h₁ : ((List.finRange d).map a₁).sum = m)
          (h₂ : ((List.finRange d).map a₂).sum = m)
          (v₁ : ∀ j, (C.obj (a₁ j)).carrier) (v₂ : ∀ j, (C.obj (a₂ j)).carrier)
          (ha : a₁ = a₂),
          (∀ j, castObj C (congrFun ha j) (v₁ j) = v₂ j) →
          (⟨a₁, h₁, v₁⟩ : TensorTuple C d m) = ⟨a₂, h₂, v₂⟩ := by
        intro a₁ a₂ h₁ h₂ v₁ v₂ ha hv
        subst ha
        have hveq : v₁ = v₂ := funext hv
        subst hveq; rfl
      refine htuple _ _ _ _ _ _ hdeg fun j => ?_
      have hj : T.perm 1⁻¹ j = j := by rw [inv_one, trans_perm_one]
      have hsub : T.sub 1 (T.perm 1⁻¹ j) = 1 := trans_sub_one T _
      rw [hsub, (C.obj _).act_one]
      have hcast : ∀ (j₁ j₂ : Fin d) (e : j₁ = j₂),
          castObj C (congrArg deg e) (vec j₁) = vec j₂ := by
        intro j₁ j₂ e; subst e; rfl
      exact hcast (T.perm 1⁻¹ j) j hj
  · intro u v hu hv; rw [tensorIndAct_add, hu, hv]
  · intro r u hu; rw [tensorIndAct_smul, hu]

private theorem tensorIndAct_mul {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} (T : Transversal H d) (C : GChainComplex k (HSub H))
    (m : ℕ) (g₁ g₂ : G) (x : TensorIndObj C d m) :
    tensorIndAct T C m (g₁ * g₂) x = tensorIndAct T C m g₁ (tensorIndAct T C m g₂ x) := by
  refine tensorInd_ind (P := fun x =>
    tensorIndAct T C m (g₁ * g₂) x = tensorIndAct T C m g₁ (tensorIndAct T C m g₂ x))
    ?_ ?_ ?_ ?_ x
  · simp only [tensorIndAct, tensorLift_zero]
  · intro t
    change ((koszulSign (T.perm (g₁ * g₂)) t.deg : ℤ) : k) • tensorPure _ =
      tensorIndAct T C m g₁ (((koszulSign (T.perm g₂) t.deg : ℤ) : k) • tensorPure _)
    rw [tensorIndAct_smul]
    change ((koszulSign (T.perm (g₁ * g₂)) t.deg : ℤ) : k) • tensorPure _ =
      ((koszulSign (T.perm g₂) t.deg : ℤ) : k) • (((koszulSign (T.perm g₁) _ : ℤ) : k) • tensorPure _)
    rw [smul_smul, ← Int.cast_mul]
    have hperm : T.perm (g₁ * g₂) = T.perm g₁ ∘ T.perm g₂ := funext (trans_perm_mul T g₁ g₂)
    rw [hperm, koszulSign_mul (T.perm g₁) (T.perm g₂) (T.perm g₂⁻¹)
      (trans_perm_bijective T g₁) (trans_perm_bijective T g₂) (trans_perm_inv_left T g₂) t.deg,
      mul_comm (koszulSign (T.perm g₁) _)]
    congr 2
    have htuple : ∀ (a₁ a₂ : Fin d → ℕ) (h₁ : ((List.finRange d).map a₁).sum = m)
        (h₂ : ((List.finRange d).map a₂).sum = m)
        (v₁ : ∀ j, (C.obj (a₁ j)).carrier) (v₂ : ∀ j, (C.obj (a₂ j)).carrier)
        (ha : a₁ = a₂),
        (∀ j, castObj C (congrFun ha j) (v₁ j) = v₂ j) →
        (⟨a₁, h₁, v₁⟩ : TensorTuple C d m) = ⟨a₂, h₂, v₂⟩ := by
      intro a₁ a₂ h₁ h₂ v₁ v₂ ha hv
      subst ha; have : v₁ = v₂ := funext hv; subst this; rfl
    have hdeg : (fun j => t.deg (T.perm (g₁ * g₂)⁻¹ j)) =
        (fun j => t.deg (T.perm g₂⁻¹ (T.perm g₁⁻¹ j))) := funext fun j => by
      rw [mul_inv_rev, trans_perm_mul]
    refine htuple _ _ _ _ _ _ hdeg fun j => ?_
    have hj : T.perm (g₁ * g₂)⁻¹ j = T.perm g₂⁻¹ (T.perm g₁⁻¹ j) := by
      rw [mul_inv_rev, trans_perm_mul]
    have hsub : T.sub (g₁ * g₂) (T.perm g₂⁻¹ (T.perm g₁⁻¹ j)) =
        T.sub g₁ (T.perm g₁⁻¹ j) * T.sub g₂ (T.perm g₂⁻¹ (T.perm g₁⁻¹ j)) := by
      rw [trans_sub_mul, trans_perm_inv_right]
    have hcast_eq : ∀ (j₁ j₂ : Fin d) (e : j₁ = j₂),
        castObj C (congrArg t.deg e)
          ((C.obj (t.deg j₁)).act (T.sub (g₁ * g₂) j₁) (t.vec j₁)) =
        (C.obj (t.deg j₂)).act (T.sub (g₁ * g₂) j₂) (t.vec j₂) := by
      intro j₁ j₂ e; subst e; rfl
    rw [hcast_eq _ _ hj, hsub, (C.obj _).act_mul]
  · intro u v hu hv; rw [tensorIndAct_add, tensorIndAct_add, tensorIndAct_add, hu, hv]
  · intro r u hu; rw [tensorIndAct_smul, tensorIndAct_smul, tensorIndAct_smul, hu]

private theorem tensorIndDiff_add {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} (C : GChainComplex k (HSub H)) (m : ℕ)
    (x y : TensorIndObj C d (m + 1)) :
    tensorIndDiff C m (x + y) = tensorIndDiff C m x + tensorIndDiff C m y := by
  unfold tensorIndDiff; exact tensorLift_add _ _ _ x y

private theorem tensorIndDiff_smul {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} (C : GChainComplex k (HSub H)) (m : ℕ)
    (r : k) (x : TensorIndObj C d (m + 1)) :
    tensorIndDiff C m (r • x) = r • tensorIndDiff C m x := by
  unfold tensorIndDiff; exact tensorLift_smul _ _ _ r x

private theorem tensorIndDiff_act {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} (T : Transversal H d) (C : GChainComplex k (HSub H))
    (m : ℕ) (g : G) (x : TensorIndObj C d (m + 1)) :
    tensorIndDiff C m (tensorIndAct T C (m + 1) g x) =
      tensorIndAct T C m g (tensorIndDiff C m x) := by
  refine tensorInd_ind (P := fun x =>
    tensorIndDiff C m (tensorIndAct T C (m + 1) g x) =
      tensorIndAct T C m g (tensorIndDiff C m x)) ?_ ?_ ?_ ?_ x
  · simp only [tensorIndAct, tensorIndDiff, tensorLift_zero]
  · intro t
    change tensorIndDiff C m (((koszulSign (T.perm g) t.deg : ℤ) : k) • tensorPure _) =
      tensorIndAct T C m g (((List.finRange d).map _).sum)
    rw [tensorIndDiff_smul, tensorIndAct, tensorLift_list_sum]
    change ((koszulSign (T.perm g) t.deg : ℤ) : k) • ((List.finRange d).map _).sum = _
    rw [← list_sum_smul]
    have hreind := list_sum_add_comm_perm (M := TensorIndObj C d m) (List.finRange d) (T.perm g)
      (trans_perm_bijective T g) (List.nodup_finRange d) List.mem_finRange
    rw [← hreind]
    congr 1; refine List.map_congr_left fun r _ => ?_
    dsimp only
    split
    next htr' =>
      have htr : t.deg r = 0 := by rwa [trans_perm_inv_left] at htr'
      split
      next => simp only [smul_zero, tensorLift_zero]
      next n hn => rw [htr] at hn; omega
    next n hn' =>
      have htr : t.deg r = n + 1 := by rwa [trans_perm_inv_left] at hn'
      split
      next h0 => rw [htr] at h0; omega
      next n' hn =>
        have hnn : n' = n := by rw [htr] at hn; omega
        subst n'
        rw [tensorLift_smul]
        change ((koszulSign (T.perm g) t.deg : ℤ) : k) • (((degSign (prefixDegSum _ (T.perm g r)) : ℤ) : k) • tensorPure _) =
          ((degSign (prefixDegSum t.deg r) : ℤ) : k) • (((koszulSign (T.perm g) _ : ℤ) : k) • tensorPure _)
        rw [smul_smul, smul_smul, ← Int.cast_mul, ← Int.cast_mul]
        have hsign := koszulSign_diff_compat (T.perm g) (T.perm g⁻¹)
          (trans_perm_bijective T g) (trans_perm_inv_left T g) t.deg r n htr
        rw [hsign]
        congr 1
        have htuple : ∀ (a₁ a₂ : Fin d → ℕ) (h₁ : ((List.finRange d).map a₁).sum = m)
            (h₂ : ((List.finRange d).map a₂).sum = m)
            (v₁ : ∀ j, (C.obj (a₁ j)).carrier) (v₂ : ∀ j, (C.obj (a₂ j)).carrier)
            (ha : a₁ = a₂),
            (∀ j, castObj C (congrFun ha j) (v₁ j) = v₂ j) →
            (⟨a₁, h₁, v₁⟩ : TensorTuple C d m) = ⟨a₂, h₂, v₂⟩ := by
          intro a₁ a₂ h₁ h₂ v₁ v₂ ha hv
          subst ha; have : v₁ = v₂ := funext hv; subst this; rfl
        have hdeg : (fun j => if j = T.perm g r then n else t.deg (T.perm g⁻¹ j)) =
            (fun j => if T.perm g⁻¹ j = r then n else t.deg (T.perm g⁻¹ j)) := by
          funext j
          by_cases hj : j = T.perm g r
          · subst hj; rw [trans_perm_inv_left]; simp
          · have hj' : T.perm g⁻¹ j ≠ r := fun h => hj (by rw [← h, trans_perm_inv_right])
            simp [hj, hj']
        refine congrArg tensorPure (htuple _ _ _ _ _ _ hdeg fun j => ?_)
        by_cases hj : j = T.perm g r
        · subst hj
          have hj' : T.perm g⁻¹ (T.perm g r) = r := trans_perm_inv_left T g r
          have hsub_eq : T.sub g (T.perm g⁻¹ (T.perm g r)) = T.sub g r := congrArg (T.sub g) hj'
          have hcast_d : ∀ (q : Fin d) (hq : q = r) (h1 : t.deg q = n + 1),
              (C.d n).toFun (castObj C h1 ((C.obj (t.deg q)).act (T.sub g q) (t.vec q))) =
              (C.obj n).act (T.sub g q) ((C.d n).toFun (castObj C h1 (t.vec q))) := by
            intro q hq h1
            rw [castObj_act, ← (C.d n).map_act]
          simp only [↓reduceDIte, hj']
          rw [castObj_trans, castObj_act, (C.d n).map_act, castObj_act]
        · have hj' : T.perm g⁻¹ j ≠ r := fun h => hj (by rw [← h, trans_perm_inv_right])
          simp only [hj, hj', ↓reduceDIte]
          rw [castObj_trans, castObj_act]
  · intro u v hu hv
    rw [tensorIndAct_add, tensorIndDiff_add, tensorIndDiff_add, tensorIndAct_add, hu, hv]
  · intro r u hu
    rw [tensorIndAct_smul, tensorIndDiff_smul, tensorIndDiff_smul, tensorIndAct_smul, hu]

private theorem prefixDegSum_dec_lt {d : ℕ} (a : Fin d → ℕ) (r q : Fin d) (n : ℕ)
    (hr : a r = n + 1) (hqr : q.val < r.val) :
    prefixDegSum (fun j => if j = r then n else a j) q = prefixDegSum a q := by
  unfold prefixDegSum
  congr 1; refine List.filterMap_congr fun j _ => ?_
  by_cases hj : j.val < q.val
  · have hne : j ≠ r := fun h => by subst h; omega
    simp [hj, hne]
  · simp [hj]

private theorem prefixDegSum_dec_gt {d : ℕ} (a : Fin d → ℕ) (r q : Fin d) (n : ℕ)
    (hr : a r = n + 1) (hrq : r.val < q.val) :
    prefixDegSum (fun j => if j = r then n else a j) q + 1 = prefixDegSum a q := by
  unfold prefixDegSum
  have haux : ∀ (l : List (Fin d)), l.Nodup → r ∈ l →
      (l.filterMap fun j => if j.val < q.val then some (if j = r then n else a j) else none).sum + 1 =
      (l.filterMap fun j => if j.val < q.val then some (a j) else none).sum := by
    intro l hnd hmem; induction l with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hxs
      · have hcongr : xs.filterMap (fun j => if j.val < q.val then some (if j = r then n else a j) else none) =
            xs.filterMap (fun j => if j.val < q.val then some (a j) else none) :=
          List.filterMap_congr fun j hj => by
            have hne : j ≠ r := fun h => hnd.1 (h ▸ hj)
            simp [hne]
        simp only [List.filterMap_cons, hrq, ↓reduceIte, List.sum_cons, hr]
        rw [hcongr]
        omega
      · have hne : x ≠ r := fun h => hnd.1 (h ▸ hxs)
        have ih' := ih hnd.2 hxs
        by_cases hx : x.val < q.val
        · simp only [List.filterMap_cons, hx, hne, ↓reduceIte, List.sum_cons]; omega
        · simp only [List.filterMap_cons, hx, ↓reduceIte]; exact ih'
  exact haux (List.finRange d) (List.nodup_finRange d) (List.mem_finRange r)

private theorem tensorIndDiff_sq {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} (C : GChainComplex k (HSub H)) (m : ℕ)
    (x : TensorIndObj C d (m + 2)) :
    tensorIndDiff C m (tensorIndDiff C (m + 1) x) = 0 := by
  refine tensorInd_ind (P := fun x => tensorIndDiff C m (tensorIndDiff C (m + 1) x) = 0)
    ?_ ?_ ?_ ?_ x
  · simp only [tensorIndDiff, tensorLift_zero]
  · intro t
    change tensorIndDiff C m (((List.finRange d).map _).sum) = 0
    rw [tensorIndDiff, tensorLift_list_sum]
    let term2 (r q : Fin d) : TensorIndObj C d m :=
      match hr : t.deg r with
      | 0 => 0
      | n + 1 =>
        let a₁ : Fin d → ℕ := fun j => if j = r then n else t.deg j
        match hq : a₁ q with
        | 0 => 0
        | p + 1 =>
          if hqr : q = r then
            0
          else
            (degSign (prefixDegSum t.deg r) * degSign (prefixDegSum a₁ q)) •
              tensorPure ⟨fun j => if j = q then p else a₁ j, by
                have hdec : ∀ (a : Fin d → ℕ) (s k' : ℕ),
                    ((List.finRange d).map a).sum = s + 1 →
                    ∀ (i : Fin d), a i = k' + 1 →
                    ((List.finRange d).map (fun j => if j = i then k' else a j)).sum = s := by
                  intro a s k' ha i hi
                  have haux : ∀ (l : List (Fin d)), l.Nodup → i ∈ l →
                      (l.map fun j => if j = i then k' else a j).sum + 1 = (l.map a).sum := by
                    intro l hnd hmem; induction l with
                    | nil => cases hmem
                    | cons x xs ih =>
                      simp only [List.nodup_cons] at hnd
                      simp only [List.map_cons, List.sum_cons]
                      rcases List.mem_cons.mp hmem with rfl | hxs
                      · have hnot : ∀ j ∈ xs, (if j = i then k' else a j) = a j := fun j hj => by
                          have hne : j ≠ i := fun h => hnd.1 (h ▸ hj)
                          simp [hne]
                        rw [List.map_congr_left hnot, if_pos rfl, hi]; omega
                      · have hne : x ≠ i := fun h => hnd.1 (h ▸ hxs)
                        simp only [hne, ↓reduceIte]; have := ih hnd.2 hxs; omega
                  have := haux (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i)
                  omega
                exact hdec a₁ m p (hdec t.deg (m + 1) n t.sum_eq r hr) q hq,
                fun j =>
                  if hjq : j = q then
                    castObj C (by simp [hjq]) ((C.d p).toFun (castObj C (by simpa [a₁, hqr] using hq) (t.vec q)))
                  else if hjr : j = r then
                    castObj C (by simp [hjr, Ne.symm hqr, a₁]) ((C.d n).toFun (castObj C hr (t.vec r)))
                  else
                    castObj C (by simp [hjq, hjr, a₁]) (t.vec j)⟩
    trans ((List.finRange d).map fun r => ((List.finRange d).map fun q => term2 r q).sum).sum
    · congr 1; refine List.map_congr_left fun r _ => ?_
      dsimp only
      split
      next htr =>
        rw [tensorLift_zero]
        symm
        have h0 : (List.finRange d).map (fun q => term2 r q) = (List.finRange d).map (fun _ => (0 : TensorIndObj C d m)) :=
          List.map_congr_left fun q _ => by dsimp only [term2]; split; rfl; next n hn => rw [htr] at hn; omega
        rw [h0, list_sum_zero]
      next n htr =>
        rw [tensorLift_smul]
        change ((degSign (prefixDegSum t.deg r) : ℤ) : k) • ((List.finRange d).map _).sum = _
        rw [← list_sum_smul]
        congr 1; refine List.map_congr_left fun q _ => ?_
        dsimp only [term2]
        let a₁ : Fin d → ℕ := fun j => if j = r then n else t.deg j
        split
        next hp0 =>
          rw [smul_zero]; symm
          split
          · rfl
          · next n' hn' =>
            have hnn : n' = n := by rw [htr] at hn'; omega
            subst n'
            split
            · rfl
            · next p hq => rw [hp0] at hq; omega
        next p hp' =>
          symm
          split
          next h0 => rw [htr] at h0; omega
          next n' hn' =>
            have hnn : n' = n := by rw [htr] at hn'; omega
            subst n'
            split
            next hq0 => rw [hp'] at hq0; omega
            next p' hq =>
              have hpp : p' = p := by rw [hp'] at hq; omega
              subst p'
              symm
              by_cases hqr : q = r
              · subst hqr
                simp only [↓reduceDIte]
                have hnp : n = p + 1 := by simpa [a₁] using hq
                have hd2 : (C.d p).toFun (castObj C hp' (castObj C (by simp)
                    ((C.d n).toFun (castObj C htr (t.vec q))))) = 0 := by
                  have hc : castObj C hp' (castObj C (by simp) ((C.d n).toFun (castObj C htr (t.vec q)))) =
                      castObj C hnp ((C.d n).toFun (castObj C htr (t.vec q))) := castObj_trans C _ hp' _
                  rw [hc]
                  subst hnp
                  exact C.d_sq p _
                have hzero_gen : ∀ (w : TensorTuple C d m), w.vec q = 0 → tensorPure w = 0 := by
                  intro w hw
                  have hweq : w = ⟨w.deg, w.sum_eq, depUpdate (M := fun s => (C.obj s).carrier) w.vec q 0⟩ := by
                    cases w with | mk wd ws wv =>
                    congr 1; funext j; by_cases hj : j = q
                    · subst hj; simp only [depUpdate, ↓reduceDIte]; exact hw
                    · simp [depUpdate, hj]
                  rw [hweq]; exact tensorPure_zero _ _ _ q
                rw [hzero_gen _ (by dsimp only; simp only [↓reduceDIte, hd2, castObj_zero]), smul_zero, smul_zero]
              · simp only [hqr, ↓reduceDIte, smul_smul, Int.cast_smul_eq_zsmul]
                congr 2
                have htuple : ∀ (a₂ : Fin d → ℕ) (h₁ h₂ : ((List.finRange d).map a₂).sum = m)
                    (v₁ v₂ : ∀ j, (C.obj (a₂ j)).carrier),
                    (∀ j, v₁ j = v₂ j) →
                    (⟨a₂, h₁, v₁⟩ : TensorTuple C d m) = ⟨a₂, h₂, v₂⟩ := by
                  intro a₂ h₁ h₂ v₁ v₂ hv; have : v₁ = v₂ := funext hv; subst this; rfl
                refine htuple _ _ _ _ _ fun j => ?_
                by_cases hjq : j = q
                · subst hjq; simp only [↓reduceDIte, hqr]
                  congr 1; congr 1
                  have : ∀ (n₁ n₂ : ℕ) (e₁ : n₁ = n₂) (e₂ : n₂ = p + 1) (u : (C.obj n₁).carrier),
                      castObj C e₂ (castObj C e₁ u) = castObj C (e₁.trans e₂) u :=
                    fun _ _ e₁ e₂ u => castObj_trans C e₁ e₂ u
                  exact this _ _ _ _ _
                · by_cases hjr : j = r
                  · subst hjr; simp only [hjq, ↓reduceDIte]
                    exact castObj_trans C _ _ _
                  · simp only [hjq, hjr, ↓reduceDIte]
                    exact castObj_trans C _ _ _
    have hdiag : ∀ x : Fin d, term2 x x = 0 := by
      intro x; dsimp only [term2]
      split
      · rfl
      · split
        · rfl
        · simp
    have hantisym : ∀ r q : Fin d, term2 r q + term2 q r = 0 := by
      intro r q
      by_cases hqr : q = r
      · subst hqr; rw [hdiag, add_zero]
      · have hrq : r ≠ q := fun h => hqr h.symm
        dsimp only [term2]
        split
        next htr =>
          rw [zero_add]
          split
          · rfl
          · next p htq =>
            split
            · rfl
            · next n hn => simp [hrq, htr] at hn
        next n htr =>
          split
          next hq0 =>
            rw [zero_add]
            have htq : t.deg q = 0 := by simpa [hqr] using hq0
            split
            · rfl
            · next p hp => rw [htq] at hp; omega
          next p hq =>
            have htq : t.deg q = p + 1 := by simpa [hqr] using hq
            simp only [hqr, ↓reduceDIte]
            split
            next hq0 => rw [htq] at hq0; omega
            next p' hp' =>
              have hpp : p' = p := by rw [htq] at hp'; omega
              subst p'
              split
              next hr0 => simp [hrq, htr] at hr0
              next n' hn' =>
                have hnn : n' = n := by
                  have : t.deg r = n' + 1 := by simpa [hrq] using hn'
                  omega
                subst n'
                simp only [hrq, ↓reduceDIte]
                have hsign : degSign (prefixDegSum t.deg r) *
                      degSign (prefixDegSum (fun j => if j = r then n else t.deg j) q) =
                    -(degSign (prefixDegSum t.deg q) *
                      degSign (prefixDegSum (fun j => if j = q then p else t.deg j) r)) := by
                  rcases Nat.lt_or_gt_of_ne (fun h => hqr (Fin.ext h)) with hlt | hgt
                  · rw [prefixDegSum_dec_lt t.deg r q n htr hlt]
                    have hgt' := prefixDegSum_dec_gt t.deg q r p htq hlt
                    have hds : degSign (prefixDegSum t.deg r) =
                        -degSign (prefixDegSum (fun j => if j = q then p else t.deg j) r) := by
                      rw [← hgt', degSign_succ]
                    rw [hds]; ring
                  · rw [prefixDegSum_dec_lt t.deg q r p htq hgt]
                    have hgt' := prefixDegSum_dec_gt t.deg r q n htr hgt
                    have hds : degSign (prefixDegSum t.deg q) =
                        -degSign (prefixDegSum (fun j => if j = r then n else t.deg j) q) := by
                      rw [← hgt', degSign_succ]
                    rw [hds]; ring
                rw [hsign, neg_zsmul]
                apply neg_add_eq_zero.mpr
                congr 1; congr 1
                have hdeg : (fun j => if j = q then p else if j = r then n else t.deg j) =
                    (fun j => if j = r then n else if j = q then p else t.deg j) := by
                  funext j
                  by_cases hjq : j = q
                  · subst hjq; simp [hqr]
                  · by_cases hjr : j = r
                    · subst hjr; simp [hrq]
                    · simp [hjq, hjr]
                have htuple : ∀ (a₁ a₂ : Fin d → ℕ) (h₁ : ((List.finRange d).map a₁).sum = m)
                    (h₂ : ((List.finRange d).map a₂).sum = m)
                    (v₁ : ∀ j, (C.obj (a₁ j)).carrier) (v₂ : ∀ j, (C.obj (a₂ j)).carrier)
                    (ha : a₁ = a₂),
                    (∀ j, castObj C (congrFun ha j) (v₁ j) = v₂ j) →
                    (⟨a₁, h₁, v₁⟩ : TensorTuple C d m) = ⟨a₂, h₂, v₂⟩ := by
                  intro a₁ a₂ h₁ h₂ v₁ v₂ ha hv
                  subst ha; have : v₁ = v₂ := funext hv; subst this; rfl
                refine htuple _ _ _ _ _ _ hdeg fun j => ?_
                by_cases hjq : j = q
                · subst hjq; simp only [↓reduceDIte, hqr, castObj_trans]
                · by_cases hjr : j = r
                  · subst hjr; simp only [hjq, ↓reduceDIte, castObj_trans]
                  · simp only [hjq, hjr, ↓reduceDIte, castObj_trans]
    have hsum_zero : ∀ (l : List (Fin d)),
        (l.map fun r => (l.map fun q => term2 r q).sum).sum = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [hdiag x, zero_add, list_sum_add, ih, add_zero, ← list_sum_add]
        have h0 : xs.map (fun y => term2 x y + term2 y x) = xs.map (fun _ => (0 : TensorIndObj C d m)) :=
          List.map_congr_left fun y _ => hantisym x y
        rw [h0, list_sum_zero]
    exact hsum_zero (List.finRange d)
  · intro u v hu hv; rw [tensorIndDiff_add, tensorIndDiff_add, hu, hv, add_zero]
  · intro r u hu; rw [tensorIndDiff_smul, tensorIndDiff_smul, hu, smul_zero]

private theorem tensorIndMap_add {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    (φ : GChainMap C D) (m : ℕ) (x y : TensorIndObj C d m) :
    tensorIndMap (d := d) φ m (x + y) = tensorIndMap (d := d) φ m x + tensorIndMap (d := d) φ m y := by
  unfold tensorIndMap; exact tensorLift_add _ _ _ x y

private theorem tensorIndMap_smul {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    (φ : GChainMap C D) (m : ℕ) (r : k) (x : TensorIndObj C d m) :
    tensorIndMap (d := d) φ m (r • x) = r • tensorIndMap (d := d) φ m x := by
  unfold tensorIndMap; exact tensorLift_smul _ _ _ r x

private theorem tensorIndMap_act {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} (T : Transversal H d) {C D : GChainComplex k (HSub H)}
    (φ : GChainMap C D) (m : ℕ) (g : G) (x : TensorIndObj C d m) :
    tensorIndMap (d := d) φ m (tensorIndAct T C m g x) =
      tensorIndAct T D m g (tensorIndMap (d := d) φ m x) := by
  refine tensorInd_ind (P := fun x =>
    tensorIndMap (d := d) φ m (tensorIndAct T C m g x) =
      tensorIndAct T D m g (tensorIndMap (d := d) φ m x)) ?_ ?_ ?_ ?_ x
  · simp only [tensorIndAct, tensorIndMap, tensorLift_zero]
  · intro t
    change tensorIndMap (d := d) φ m (((koszulSign (T.perm g) t.deg : ℤ) : k) • tensorPure _) =
      ((koszulSign (T.perm g) t.deg : ℤ) : k) • tensorPure _
    rw [tensorIndMap_smul]
    congr 1
    change tensorPure _ = tensorPure _
    congr 1; congr 1; funext j
    exact (φ.f _).map_act _ _
  · intro u v hu hv
    rw [tensorIndAct_add, tensorIndMap_add, tensorIndMap_add, tensorIndAct_add, hu, hv]
  · intro r u hu
    rw [tensorIndAct_smul, tensorIndMap_smul, tensorIndMap_smul, tensorIndAct_smul, hu]

private theorem tensorIndMap_diff {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    (φ : GChainMap C D) (m : ℕ) (x : TensorIndObj C d (m + 1)) :
    tensorIndDiff D m (tensorIndMap (d := d) φ (m + 1) x) =
      tensorIndMap (d := d) φ m (tensorIndDiff C m x) := by
  refine tensorInd_ind (P := fun x =>
    tensorIndDiff D m (tensorIndMap (d := d) φ (m + 1) x) =
      tensorIndMap (d := d) φ m (tensorIndDiff C m x)) ?_ ?_ ?_ ?_ x
  · simp only [tensorIndDiff, tensorIndMap, tensorLift_zero]
  · intro t
    change ((List.finRange d).map _).sum =
      tensorIndMap (d := d) φ m (((List.finRange d).map _).sum)
    rw [tensorIndMap, tensorLift_list_sum]
    congr 1; refine List.map_congr_left fun r _ => ?_
    dsimp only
    split
    next htr => exact (tensorLift_zero _ _ _).symm
    next n htr =>
      rw [tensorLift_smul]
      congr 2
      congr 1; funext j
      by_cases hj : j = r
      · subst hj; simp only [↓reduceDIte]
        have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (u : (C.obj n₁).carrier),
            castObj D h ((φ.f n₁).toFun u) = (φ.f n₂).toFun (castObj C h u) := by
          intro n₁ n₂ h u; subst h; rfl
        have hcast_d : ∀ (u : (C.obj (t.deg j)).carrier),
            (D.d n).toFun (castObj D htr ((φ.f (t.deg j)).toFun u)) =
            (φ.f n).toFun ((C.d n).toFun (castObj C htr u)) := by
          intro u; rw [hcast _ _ htr, φ.comm]
        rw [hcast_d]
        exact hcast n _ _ _
      · simp only [hj, ↓reduceDIte]
        have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (u : (C.obj n₁).carrier),
            castObj D h ((φ.f n₁).toFun u) = (φ.f n₂).toFun (castObj C h u) := by
          intro n₁ n₂ h u; subst h; rfl
        exact hcast _ _ _ _
  · intro u v hu hv
    rw [tensorIndMap_add, tensorIndDiff_add, tensorIndDiff_add, tensorIndMap_add, hu, hv]
  · intro r u hu
    rw [tensorIndMap_smul, tensorIndDiff_smul, tensorIndDiff_smul, tensorIndMap_smul, hu]

private theorem tensorIndMap_smul_homog {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    (φ : GChainMap C D) (m : ℕ) (c : k) (x : TensorIndObj C d m) :
    tensorIndMap (d := d) (φ.smul c) m x = (c ^ d) • tensorIndMap (d := d) φ m x := by
  refine tensorInd_ind (P := fun x =>
    tensorIndMap (d := d) (φ.smul c) m x = (c ^ d) • tensorIndMap (d := d) φ m x)
    ?_ ?_ ?_ ?_ x
  · simp only [tensorIndMap, tensorLift_zero, smul_zero]
  · intro t
    change tensorPure ⟨t.deg, t.sum_eq, fun j => c • (φ.f (t.deg j)).toFun (t.vec j)⟩ =
      (c ^ d) • tensorPure ⟨t.deg, t.sum_eq, fun j => (φ.f (t.deg j)).toFun (t.vec j)⟩
    have hstep : ∀ (n : ℕ) (hn : n ≤ d),
        tensorPure ⟨t.deg, t.sum_eq, fun j =>
          if j.val < n then c • (φ.f (t.deg j)).toFun (t.vec j)
          else (φ.f (t.deg j)).toFun (t.vec j)⟩ =
        (c ^ n) • tensorPure ⟨t.deg, t.sum_eq, fun j => (φ.f (t.deg j)).toFun (t.vec j)⟩ := by
      intro n; induction n with
      | zero =>
        intro _; simp only [Nat.not_lt_zero, ↓reduceIte, pow_zero, one_smul]
      | succ n ih =>
        intro hn
        let idx : Fin d := ⟨n, hn⟩
        let v_prev : ∀ j : Fin d, (D.obj (t.deg j)).carrier := fun j =>
          if j.val < n then c • (φ.f (t.deg j)).toFun (t.vec j)
          else (φ.f (t.deg j)).toFun (t.vec j)
        have hupd : (fun j : Fin d =>
            if j.val < n + 1 then c • (φ.f (t.deg j)).toFun (t.vec j)
            else (φ.f (t.deg j)).toFun (t.vec j)) =
            depUpdate (M := fun s => (D.obj s).carrier) v_prev idx
              (c • (φ.f (t.deg idx)).toFun (t.vec idx)) := by
          funext j
          by_cases hj : j = idx
          · subst hj; simp [depUpdate, idx]
          · have hne : j.val ≠ n := fun h => hj (Fin.ext h)
            have hiff : (j.val < n + 1) ↔ (j.val < n) := by omega
            simp [depUpdate, hj, v_prev, hiff]
        have hupd2 : v_prev = depUpdate (M := fun s => (D.obj s).carrier) v_prev idx
            ((φ.f (t.deg idx)).toFun (t.vec idx)) := by
          funext j
          by_cases hj : j = idx
          · subst hj; simp [depUpdate, v_prev, idx]
          · simp [depUpdate, hj]
        rw [hupd, tensorPure_smul, ← hupd2, ih (Nat.le_of_succ_le hn), smul_smul, pow_succ']
    have hfull : (fun j : Fin d => c • (φ.f (t.deg j)).toFun (t.vec j)) =
        (fun j : Fin d => if j.val < d then c • (φ.f (t.deg j)).toFun (t.vec j)
          else (φ.f (t.deg j)).toFun (t.vec j)) := by
      funext j; simp [j.isLt]
    rw [hfull]
    exact hstep d (le_refl d)
  · intro u v hu hv
    rw [tensorIndMap_add, tensorIndMap_add, hu, hv, smul_add]
  · intro r u hu
    rw [tensorIndMap_smul, tensorIndMap_smul, hu, smul_smul, smul_smul, mul_comm]

private theorem tensorIndMap_comp {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D E : GChainComplex k (HSub H)}
    (φ : GChainMap D E) (ψ : GChainMap C D) (m : ℕ) (x : TensorIndObj C d m) :
    tensorIndMap (d := d) (φ.comp ψ) m x =
      tensorIndMap (d := d) φ m (tensorIndMap (d := d) ψ m x) := by
  refine tensorInd_ind (P := fun x =>
    tensorIndMap (d := d) (φ.comp ψ) m x =
      tensorIndMap (d := d) φ m (tensorIndMap (d := d) ψ m x)) ?_ ?_ ?_ ?_ x
  · simp only [tensorIndMap, tensorLift_zero]
  · intro t; rfl
  · intro u v hu hv
    rw [tensorIndMap_add, tensorIndMap_add, tensorIndMap_add, hu, hv]
  · intro r u hu
    rw [tensorIndMap_smul, tensorIndMap_smul, tensorIndMap_smul, hu]

private theorem tensorIndMap_id {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} (C : GChainComplex k (HSub H)) (m : ℕ)
    (x : TensorIndObj C d m) :
    tensorIndMap (d := d) (GChainMap.id C) m x = x := by
  refine tensorInd_ind (P := fun x => tensorIndMap (d := d) (GChainMap.id C) m x = x)
    ?_ ?_ ?_ ?_ x
  · unfold tensorIndMap; exact tensorLift_zero _ _ _
  · intro t; rfl
  · intro u v hu hv; rw [tensorIndMap_add, hu, hv]
  · intro r u hu; rw [tensorIndMap_smul, hu]


/-! ### Section 5: Part 2 — `k`-Linear Telescoping Homotopy & Exactness of `⊗Ind_H^G(P)` -/

private structure KChainMap {k : Type} [CommRing k] {G : Type} [Group G]
    (C D : GChainComplex k G) where
  f : ∀ m : ℕ, (C.obj m).carrier → (D.obj m).carrier
  map_add : ∀ m x y, f m (x + y) = f m x + f m y
  map_smul : ∀ m (r : k) x, f m (r • x) = r • f m x
  comm : ∀ m x, (D.d m).toFun (f (m + 1) x) = f m ((C.d m).toFun x)

private def KChainMap.id {k : Type} [CommRing k] {G : Type} [Group G]
    (C : GChainComplex k G) : KChainMap C C where
  f _ x := x
  map_add _ _ _ := rfl
  map_smul _ _ _ := rfl
  comm _ _ := rfl

private def KChainMap.comp {k : Type} [CommRing k] {G : Type} [Group G]
    {C D E : GChainComplex k G} (φ : KChainMap D E) (ψ : KChainMap C D) : KChainMap C E where
  f m x := φ.f m (ψ.f m x)
  map_add m x y := by rw [ψ.map_add, φ.map_add]
  map_smul m r x := by rw [ψ.map_smul, φ.map_smul]
  comm m x := by rw [φ.comm, ψ.comm]

private def KChainMap.ofGChainMap {k : Type} [CommRing k] {G : Type} [Group G]
    {C D : GChainComplex k G} (φ : GChainMap C D) : KChainMap C D where
  f m x := (φ.f m).toFun x
  map_add m x y := (φ.f m).map_add x y
  map_smul m r x := (φ.f m).map_smul r x
  comm m x := φ.comm m x

private structure KChainHomotopy {k : Type} [CommRing k] {G : Type} [Group G]
    {C D : GChainComplex k G} (f g : KChainMap C D) where
  s : ∀ m : ℕ, (C.obj m).carrier → (D.obj (m + 1)).carrier
  map_add : ∀ m x y, s m (x + y) = s m x + s m y
  map_smul : ∀ m (r : k) x, s m (r • x) = r • s m x
  hom_zero : ∀ x, f.f 0 x - g.f 0 x = (D.d 0).toFun (s 0 x)
  hom_succ : ∀ m x, f.f (m + 1) x - g.f (m + 1) x =
    (D.d (m + 1)).toFun (s (m + 1) x) + s m ((C.d m).toFun x)

private def tensorIndKMap {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    (φ : KChainMap C D) (m : ℕ) : TensorIndObj C d m → TensorIndObj D d m :=
  tensorLift
    (fun t => tensorPure ⟨t.deg, t.sum_eq, fun i => φ.f (t.deg i) (t.vec i)⟩)
    (fun a ha v i x y => by
      have hupd : (fun j => φ.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i (x + y) j)) =
          depUpdate (M := fun n => (D.obj n).carrier)
            (fun j => φ.f (a j) (v j)) i (φ.f (a i) x + φ.f (a i) y) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [depUpdate, φ.map_add]
        · simp [depUpdate, hj]
      have hupd_x : (fun j => φ.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i x j)) =
          depUpdate (M := fun n => (D.obj n).carrier)
            (fun j => φ.f (a j) (v j)) i (φ.f (a i) x) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [depUpdate]
        · simp [depUpdate, hj]
      have hupd_y : (fun j => φ.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i y j)) =
          depUpdate (M := fun n => (D.obj n).carrier)
            (fun j => φ.f (a j) (v j)) i (φ.f (a i) y) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [depUpdate]
        · simp [depUpdate, hj]
      change tensorPure ⟨a, ha, _⟩ = tensorPure ⟨a, ha, _⟩ + tensorPure ⟨a, ha, _⟩
      rw [hupd, hupd_x, hupd_y]
      exact tensorPure_add a ha _ i _ _)
    (fun a ha v i r x => by
      have hupd : (fun j => φ.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i (r • x) j)) =
          depUpdate (M := fun n => (D.obj n).carrier)
            (fun j => φ.f (a j) (v j)) i (r • φ.f (a i) x) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [depUpdate, φ.map_smul]
        · simp [depUpdate, hj]
      have hupd_x : (fun j => φ.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i x j)) =
          depUpdate (M := fun n => (D.obj n).carrier)
            (fun j => φ.f (a j) (v j)) i (φ.f (a i) x) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [depUpdate]
        · simp [depUpdate, hj]
      change tensorPure ⟨a, ha, _⟩ = r • tensorPure ⟨a, ha, _⟩
      rw [hupd, hupd_x]
      exact tensorPure_smul a ha _ i r _)

private theorem tensorIndKMap_add {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    (φ : KChainMap C D) (m : ℕ) (x y : TensorIndObj C d m) :
    tensorIndKMap (d := d) φ m (x + y) = tensorIndKMap (d := d) φ m x + tensorIndKMap (d := d) φ m y := by
  unfold tensorIndKMap; exact tensorLift_add _ _ _ x y

private theorem tensorIndKMap_smul {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    (φ : KChainMap C D) (m : ℕ) (r : k) (x : TensorIndObj C d m) :
    tensorIndKMap (d := d) φ m (r • x) = r • tensorIndKMap (d := d) φ m x := by
  unfold tensorIndKMap; exact tensorLift_smul _ _ _ r x

private theorem tensorIndKMap_diff {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    (φ : KChainMap C D) (m : ℕ) (x : TensorIndObj C d (m + 1)) :
    tensorIndDiff D m (tensorIndKMap (d := d) φ (m + 1) x) =
      tensorIndKMap (d := d) φ m (tensorIndDiff C m x) := by
  refine tensorInd_ind (P := fun x =>
    tensorIndDiff D m (tensorIndKMap (d := d) φ (m + 1) x) =
      tensorIndKMap (d := d) φ m (tensorIndDiff C m x)) ?_ ?_ ?_ ?_ x
  · simp only [tensorIndDiff, tensorIndKMap, tensorLift_zero]
  · intro t
    change ((List.finRange d).map _).sum =
      tensorIndKMap (d := d) φ m (((List.finRange d).map _).sum)
    rw [tensorIndKMap, tensorLift_list_sum]
    congr 1; refine List.map_congr_left fun r _ => ?_
    dsimp only
    split
    next htr => exact (tensorLift_zero _ _ _).symm
    next n htr =>
      rw [tensorLift_smul]
      congr 2; congr 1; funext j
      have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (u : (C.obj n₁).carrier),
          castObj D h (φ.f n₁ u) = φ.f n₂ (castObj C h u) := by
        intro n₁ n₂ h u; subst h; rfl
      by_cases hj : j = r
      · subst hj; simp only [↓reduceDIte]
        rw [hcast _ _ htr, φ.comm]
        exact hcast n _ _ _
      · simp only [hj, ↓reduceDIte]
        exact hcast _ _ _ _
  · intro u v hu hv
    rw [tensorIndKMap_add, tensorIndDiff_add, tensorIndDiff_add, tensorIndKMap_add, hu, hv]
  · intro r u hu
    rw [tensorIndKMap_smul, tensorIndDiff_smul, tensorIndDiff_smul, tensorIndKMap_smul, hu]

private theorem tensorIndKMap_comp {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D E : GChainComplex k (HSub H)}
    (φ : KChainMap D E) (ψ : KChainMap C D) (m : ℕ) (x : TensorIndObj C d m) :
    tensorIndKMap (d := d) (φ.comp ψ) m x =
      tensorIndKMap (d := d) φ m (tensorIndKMap (d := d) ψ m x) := by
  refine tensorInd_ind (P := fun x =>
    tensorIndKMap (d := d) (φ.comp ψ) m x =
      tensorIndKMap (d := d) φ m (tensorIndKMap (d := d) ψ m x)) ?_ ?_ ?_ ?_ x
  · simp only [tensorIndKMap, tensorLift_zero]
  · intro t; rfl
  · intro u v hu hv
    rw [tensorIndKMap_add, tensorIndKMap_add, tensorIndKMap_add, hu, hv]
  · intro r u hu
    rw [tensorIndKMap_smul, tensorIndKMap_smul, tensorIndKMap_smul, hu]

private theorem tensorIndKMap_id {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} (C : GChainComplex k (HSub H)) (m : ℕ)
    (x : TensorIndObj C d m) :
    tensorIndKMap (d := d) (KChainMap.id C) m x = x := by
  refine tensorInd_ind (P := fun x => tensorIndKMap (d := d) (KChainMap.id C) m x = x)
    ?_ ?_ ?_ ?_ x
  · unfold tensorIndKMap; exact tensorLift_zero _ _ _
  · intro t; rfl
  · intro u v hu hv; rw [tensorIndKMap_add, hu, hv]
  · intro r u hu; rw [tensorIndKMap_smul, hu]

private theorem tensorIndKMap_ofGChainMap {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    (φ : GChainMap C D) (m : ℕ) (x : TensorIndObj C d m) :
    tensorIndKMap (d := d) (KChainMap.ofGChainMap φ) m x = tensorIndMap (d := d) φ m x := by
  refine tensorInd_ind (P := fun x =>
    tensorIndKMap (d := d) (KChainMap.ofGChainMap φ) m x = tensorIndMap (d := d) φ m x)
    ?_ ?_ ?_ ?_ x
  · simp only [tensorIndKMap, tensorIndMap, tensorLift_zero]
  · intro t; rfl
  · intro u v hu hv; rw [tensorIndKMap_add, tensorIndMap_add, hu, hv]
  · intro r u hu; rw [tensorIndKMap_smul, tensorIndMap_smul, hu]

private theorem list_sum_inc {d m : ℕ} (a : Fin d → ℕ) (ha : ((List.finRange d).map a).sum = m)
    (r : Fin d) :
    ((List.finRange d).map fun j => if j = r then a r + 1 else a j).sum = m + 1 := by
  have haux : ∀ (l : List (Fin d)), l.Nodup → r ∈ l →
      (l.map fun j => if j = r then a r + 1 else a j).sum = (l.map a).sum + 1 := by
    intro l hnd hmem; induction l with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | hxs
      · have hcongr : xs.map (fun j => if j = r then a r + 1 else a j) = xs.map a :=
          List.map_congr_left fun j hj => by
            have hne : j ≠ r := fun h => hnd.1 (h ▸ hj)
            simp [hne]
        rw [hcongr, if_pos rfl]; omega
      · have hne : x ≠ r := fun h => hnd.1 (h ▸ hxs)
        simp only [hne, ↓reduceIte]
        have := ih hnd.2 hxs; omega
  rw [haux (List.finRange d) (List.nodup_finRange d) (List.mem_finRange r), ha]

private theorem prefixDegSum_inc_lt {d : ℕ} (a : Fin d → ℕ) (r q : Fin d)
    (hqr : q.val < r.val) :
    prefixDegSum (fun j => if j = r then a r + 1 else a j) q = prefixDegSum a q := by
  unfold prefixDegSum
  congr 1; refine List.filterMap_congr fun j _ => ?_
  by_cases hj : j.val < q.val
  · have hne : j ≠ r := fun h => by subst h; omega
    simp [hj, hne]
  · simp [hj]

private theorem prefixDegSum_inc_eq {d : ℕ} (a : Fin d → ℕ) (r : Fin d) :
    prefixDegSum (fun j => if j = r then a r + 1 else a j) r = prefixDegSum a r := by
  unfold prefixDegSum
  congr 1; refine List.filterMap_congr fun j _ => ?_
  by_cases hj : j.val < r.val
  · have hne : j ≠ r := fun h => by subst h; omega
    simp [hj, hne]
  · simp [hj]

private theorem prefixDegSum_inc_gt {d : ℕ} (a : Fin d → ℕ) (r q : Fin d)
    (hrq : r.val < q.val) :
    prefixDegSum (fun j => if j = r then a r + 1 else a j) q = prefixDegSum a q + 1 := by
  unfold prefixDegSum
  have haux : ∀ (l : List (Fin d)), l.Nodup → r ∈ l →
      (l.filterMap fun j => if j.val < q.val then some (if j = r then a r + 1 else a j) else none).sum =
      (l.filterMap fun j => if j.val < q.val then some (a j) else none).sum + 1 := by
    intro l hnd hmem; induction l with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hxs
      · have hcongr : xs.filterMap (fun j => if j.val < q.val then some (if j = r then a r + 1 else a j) else none) =
            xs.filterMap (fun j => if j.val < q.val then some (a j) else none) :=
          List.filterMap_congr fun j hj => by
            have hne : j ≠ r := fun h => hnd.1 (h ▸ hj)
            simp [hne]
        simp only [List.filterMap_cons, hrq, ↓reduceIte, List.sum_cons]
        rw [hcongr]; omega
      · have hne : x ≠ r := fun h => hnd.1 (h ▸ hxs)
        have ih' := ih hnd.2 hxs
        by_cases hx : x.val < q.val
        · simp only [List.filterMap_cons, hx, hne, ↓reduceIte, List.sum_cons]; omega
        · simp only [List.filterMap_cons, hx, ↓reduceIte]; exact ih'
  exact haux (List.finRange d) (List.nodup_finRange d) (List.mem_finRange r)

private def tensorIndKHomotopyTerm {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d m : ℕ} {C D : GChainComplex k (HSub H)}
    {f g : KChainMap C D} (h : KChainHomotopy f g)
    (t : TensorTuple C d m) (r : Fin d) : TensorIndObj D d (m + 1) :=
  ((degSign (prefixDegSum t.deg r) : ℤ) : k) •
    tensorPure ⟨fun j => if j = r then t.deg r + 1 else t.deg j,
      list_sum_inc t.deg t.sum_eq r,
      fun j =>
        if hjr : j = r then
          castObj D (by simp [hjr]) (h.s (t.deg r) (t.vec r))
        else if j.val < r.val then
          castObj D (by simp [hjr]) (f.f (t.deg j) (t.vec j))
        else
          castObj D (by simp [hjr]) (g.f (t.deg j) (t.vec j))⟩

private def tensorIndKHomotopy {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    {f g : KChainMap C D} (h : KChainHomotopy f g) (m : ℕ) :
    TensorIndObj C d m → TensorIndObj D d (m + 1) :=
  tensorLift
    (fun t => ((List.finRange d).map fun r => tensorIndKHomotopyTerm h t r).sum)
    (fun a ha v i x y => by
      rw [← list_sum_add]
      congr 1; refine List.map_congr_left fun r _ => ?_
      dsimp only [tensorIndKHomotopyTerm]
      rw [← smul_add]
      congr 1
      let a' : Fin d → ℕ := fun j => if j = r then a r + 1 else a j
      let base : ∀ j : Fin d, (D.obj (a' j)).carrier := fun j =>
        if hjr : j = r then castObj D (by simp [a', hjr]) (h.s (a r) (v r))
        else if j.val < r.val then castObj D (by simp [a', hjr]) (f.f (a j) (v j))
        else castObj D (by simp [a', hjr]) (g.f (a j) (v j))
      let vx : (D.obj (a' i)).carrier :=
        if hir : i = r then castObj D (by simp [a', hir]) (h.s (a r) (castObj C (congrArg a hir) x))
        else if i.val < r.val then castObj D (by simp [a', hir]) (f.f (a i) x)
        else castObj D (by simp [a', hir]) (g.f (a i) x)
      let vy : (D.obj (a' i)).carrier :=
        if hir : i = r then castObj D (by simp [a', hir]) (h.s (a r) (castObj C (congrArg a hir) y))
        else if i.val < r.val then castObj D (by simp [a', hir]) (f.f (a i) y)
        else castObj D (by simp [a', hir]) (g.f (a i) y)
      have hxy : (fun j =>
          if hjr : j = r then castObj D (by simp [a', hjr])
            (h.s (a r) (depUpdate (M := fun n => (C.obj n).carrier) v i (x + y) r))
          else if j.val < r.val then castObj D (by simp [a', hjr])
            (f.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i (x + y) j))
          else castObj D (by simp [a', hjr])
            (g.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i (x + y) j))) =
          depUpdate (M := fun n => (D.obj n).carrier) base i (vx + vy) := by
        funext j; by_cases hji : j = i
        · subst hji; simp only [depUpdate, ↓reduceDIte]
          by_cases hir : j = r
          · subst hir; simp only [vx, vy, ↓reduceDIte, castObj_refl, h.map_add, castObj_add]
          · have hri : r ≠ j := fun hh => hir hh.symm
            by_cases hlt : j.val < r.val
            · simp only [vx, vy, hir, hlt, ↓reduceDIte, ↓reduceIte, f.map_add, castObj_add]
            · simp only [vx, vy, hir, hlt, ↓reduceDIte, ↓reduceIte, g.map_add, castObj_add]
        · simp only [depUpdate, hji, ↓reduceDIte]
          by_cases hjr : j = r
          · subst hjr; simp only [base, ↓reduceDIte, hji]
          · simp only [base, hjr, ↓reduceDIte]
      have hx : (fun j =>
          if hjr : j = r then castObj D (by simp [a', hjr])
            (h.s (a r) (depUpdate (M := fun n => (C.obj n).carrier) v i x r))
          else if j.val < r.val then castObj D (by simp [a', hjr])
            (f.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i x j))
          else castObj D (by simp [a', hjr])
            (g.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i x j))) =
          depUpdate (M := fun n => (D.obj n).carrier) base i vx := by
        funext j; by_cases hji : j = i
        · subst hji; simp only [depUpdate, ↓reduceDIte]
          by_cases hir : j = r
          · subst hir; simp only [vx, ↓reduceDIte, castObj_refl]
          · by_cases hlt : j.val < r.val
            · simp only [vx, hir, hlt, ↓reduceDIte, ↓reduceIte]
            · simp only [vx, hir, hlt, ↓reduceDIte, ↓reduceIte]
        · simp only [depUpdate, hji, ↓reduceDIte]
          by_cases hjr : j = r
          · subst hjr; simp only [base, ↓reduceDIte, hji]
          · simp only [base, hjr, ↓reduceDIte]
      have hy : (fun j =>
          if hjr : j = r then castObj D (by simp [a', hjr])
            (h.s (a r) (depUpdate (M := fun n => (C.obj n).carrier) v i y r))
          else if j.val < r.val then castObj D (by simp [a', hjr])
            (f.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i y j))
          else castObj D (by simp [a', hjr])
            (g.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i y j))) =
          depUpdate (M := fun n => (D.obj n).carrier) base i vy := by
        funext j; by_cases hji : j = i
        · subst hji; simp only [depUpdate, ↓reduceDIte]
          by_cases hir : j = r
          · subst hir; simp only [vy, ↓reduceDIte, castObj_refl]
          · by_cases hlt : j.val < r.val
            · simp only [vy, hir, hlt, ↓reduceDIte, ↓reduceIte]
            · simp only [vy, hir, hlt, ↓reduceDIte, ↓reduceIte]
        · simp only [depUpdate, hji, ↓reduceDIte]
          by_cases hjr : j = r
          · subst hjr; simp only [base, ↓reduceDIte, hji]
          · simp only [base, hjr, ↓reduceDIte]
      change tensorPure ⟨a', _, _⟩ = tensorPure ⟨a', _, _⟩ + tensorPure ⟨a', _, _⟩
      rw [hxy, hx, hy]
      exact tensorPure_add a' _ base i vx vy)
    (fun a ha v i c x => by
      rw [← list_sum_smul]
      congr 1; refine List.map_congr_left fun r _ => ?_
      dsimp only [tensorIndKHomotopyTerm]
      rw [smul_smul, mul_comm c _, ← smul_smul]
      congr 1
      let a' : Fin d → ℕ := fun j => if j = r then a r + 1 else a j
      let base : ∀ j : Fin d, (D.obj (a' j)).carrier := fun j =>
        if hjr : j = r then castObj D (by simp [a', hjr]) (h.s (a r) (v r))
        else if j.val < r.val then castObj D (by simp [a', hjr]) (f.f (a j) (v j))
        else castObj D (by simp [a', hjr]) (g.f (a j) (v j))
      let vx : (D.obj (a' i)).carrier :=
        if hir : i = r then castObj D (by simp [a', hir]) (h.s (a r) (castObj C (congrArg a hir) x))
        else if i.val < r.val then castObj D (by simp [a', hir]) (f.f (a i) x)
        else castObj D (by simp [a', hir]) (g.f (a i) x)
      have hcx : (fun j =>
          if hjr : j = r then castObj D (by simp [a', hjr])
            (h.s (a r) (depUpdate (M := fun n => (C.obj n).carrier) v i (c • x) r))
          else if j.val < r.val then castObj D (by simp [a', hjr])
            (f.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i (c • x) j))
          else castObj D (by simp [a', hjr])
            (g.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i (c • x) j))) =
          depUpdate (M := fun n => (D.obj n).carrier) base i (c • vx) := by
        funext j; by_cases hji : j = i
        · subst hji; simp only [depUpdate, ↓reduceDIte]
          by_cases hir : j = r
          · subst hir; simp only [vx, ↓reduceDIte, castObj_refl, h.map_smul, castObj_smul]
          · by_cases hlt : j.val < r.val
            · simp only [vx, hir, hlt, ↓reduceDIte, ↓reduceIte, f.map_smul, castObj_smul]
            · simp only [vx, hir, hlt, ↓reduceDIte, ↓reduceIte, g.map_smul, castObj_smul]
        · simp only [depUpdate, hji, ↓reduceDIte]
          by_cases hjr : j = r
          · subst hjr; simp only [base, ↓reduceDIte, hji]
          · simp only [base, hjr, ↓reduceDIte]
      have hx : (fun j =>
          if hjr : j = r then castObj D (by simp [a', hjr])
            (h.s (a r) (depUpdate (M := fun n => (C.obj n).carrier) v i x r))
          else if j.val < r.val then castObj D (by simp [a', hjr])
            (f.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i x j))
          else castObj D (by simp [a', hjr])
            (g.f (a j) (depUpdate (M := fun n => (C.obj n).carrier) v i x j))) =
          depUpdate (M := fun n => (D.obj n).carrier) base i vx := by
        funext j; by_cases hji : j = i
        · subst hji; simp only [depUpdate, ↓reduceDIte]
          by_cases hir : j = r
          · subst hir; simp only [vx, ↓reduceDIte, castObj_refl]
          · by_cases hlt : j.val < r.val
            · simp only [vx, hir, hlt, ↓reduceDIte, ↓reduceIte]
            · simp only [vx, hir, hlt, ↓reduceDIte, ↓reduceIte]
        · simp only [depUpdate, hji, ↓reduceDIte]
          by_cases hjr : j = r
          · subst hjr; simp only [base, ↓reduceDIte, hji]
          · simp only [base, hjr, ↓reduceDIte]
      change tensorPure ⟨a', _, _⟩ = c • tensorPure ⟨a', _, _⟩
      rw [hcx, hx]
      exact tensorPure_smul a' _ base i c vx)

private theorem tensorIndKHomotopy_add {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    {f g : KChainMap C D} (h : KChainHomotopy f g) (m : ℕ) (x y : TensorIndObj C d m) :
    tensorIndKHomotopy (d := d) h m (x + y) =
      tensorIndKHomotopy (d := d) h m x + tensorIndKHomotopy (d := d) h m y := by
  unfold tensorIndKHomotopy; exact tensorLift_add _ _ _ x y

private theorem tensorIndKHomotopy_smul {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    {f g : KChainMap C D} (h : KChainHomotopy f g) (m : ℕ) (r : k) (x : TensorIndObj C d m) :
    tensorIndKHomotopy (d := d) h m (r • x) = r • tensorIndKHomotopy (d := d) h m x := by
  unfold tensorIndKHomotopy; exact tensorLift_smul _ _ _ r x

private theorem tensorPure_telescope {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d m : ℕ} {D : GChainComplex k (HSub H)}
    (a : Fin d → ℕ) (ha : ((List.finRange d).map a).sum = m)
    (u w : ∀ j : Fin d, (D.obj (a j)).carrier) :
    ((List.finRange d).map fun r : Fin d =>
      tensorPure (C := D) (d := d) (m := m) ⟨a, ha, fun j =>
        if j = r then u j - w j else if j.val < r.val then u j else w j⟩).sum =
    tensorPure ⟨a, ha, u⟩ - tensorPure ⟨a, ha, w⟩ := by
  let mix (n : ℕ) : TensorIndObj D d m :=
    tensorPure ⟨a, ha, fun j => if j.val < n then u j else w j⟩
  have hstep : ∀ (n : ℕ) (hn : n < d),
      tensorPure (C := D) (d := d) (m := m) ⟨a, ha, fun j =>
        if j = ⟨n, hn⟩ then u j - w j
        else if j.val < n then u j else w j⟩ =
      mix (n + 1) - mix n := by
    intro n hn
    let idx : Fin d := ⟨n, hn⟩
    let base : ∀ j : Fin d, (D.obj (a j)).carrier := fun j => if j.val < n then u j else w j
    have h1 : (fun j : Fin d => if j = idx then u j - w j else if j.val < n then u j else w j) =
        depUpdate (M := fun s => (D.obj s).carrier) base idx (u idx - w idx) := by
      funext j; by_cases hj : j = idx
      · subst hj; simp [depUpdate]
      · simp [depUpdate, hj, base]
    have h2 : (fun j : Fin d => if j.val < n + 1 then u j else w j) =
        depUpdate (M := fun s => (D.obj s).carrier) base idx (u idx) := by
      funext j; by_cases hj : j = idx
      · subst hj; simp [depUpdate, idx]
      · have hne : j.val ≠ n := fun hh => hj (Fin.ext hh)
        have hiff : (j.val < n + 1) ↔ (j.val < n) := by omega
        simp [depUpdate, hj, base, hiff]
    have h3 : (fun j : Fin d => if j.val < n then u j else w j) =
        depUpdate (M := fun s => (D.obj s).carrier) base idx (w idx) := by
      funext j; by_cases hj : j = idx
      · subst hj; simp [depUpdate, idx]
      · simp [depUpdate, hj, base]
    change tensorPure ⟨a, ha, _⟩ = tensorPure ⟨a, ha, _⟩ - tensorPure ⟨a, ha, _⟩
    rw [h1, h2, h3]
    exact tensorPure_sub a ha base idx (u idx) (w idx)
  have hprefix : ∀ (n : ℕ) (hn : n ≤ d),
      ((List.finRange d).filterMap fun r : Fin d =>
        if r.val < n then some (tensorPure (C := D) (d := d) (m := m) ⟨a, ha, fun j =>
          if j = r then u j - w j else if j.val < r.val then u j else w j⟩)
        else none).sum = mix n - mix 0 := by
    intro n; induction n with
    | zero =>
      intro _
      have h0 : ((List.finRange d).filterMap fun r : Fin d =>
          if r.val < 0 then some (tensorPure (C := D) (d := d) (m := m) ⟨a, ha, fun j =>
            if j = r then u j - w j else if j.val < r.val then u j else w j⟩)
          else none) = [] := by
        simp
      rw [h0, List.sum_nil, sub_self]
    | succ n ih =>
      intro hn
      let F : Fin d → TensorIndObj D d m := fun r =>
        tensorPure ⟨a, ha, fun j => if j = r then u j - w j else if j.val < r.val then u j else w j⟩
      have hsplit : ∀ (l : List (Fin d)), l.Nodup → (⟨n, hn⟩ : Fin d) ∈ l →
          (l.filterMap fun r => if r.val < n + 1 then some (F r) else none).sum =
          (l.filterMap fun r => if r.val < n then some (F r) else none).sum + F ⟨n, hn⟩ := by
        intro l hnd hmem; induction l with
        | nil => cases hmem
        | cons x xs ihx =>
          simp only [List.nodup_cons] at hnd
          rcases List.mem_cons.mp hmem with rfl | hxs
          · have hcongr : xs.filterMap (fun r => if r.val < n + 1 then some (F r) else none) =
                xs.filterMap (fun r => if r.val < n then some (F r) else none) :=
              List.filterMap_congr fun y hy => by
                have hne : y ≠ ⟨n, hn⟩ := fun hh => hnd.1 (hh ▸ hy)
                have hval : y.val ≠ n := fun hh => hne (Fin.ext hh)
                have hiff : (y.val < n + 1) ↔ (y.val < n) := by omega
                simp [hiff]
            simp only [List.filterMap_cons, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte,
              List.sum_cons, hcongr, add_comm]
          · have hne : x ≠ ⟨n, hn⟩ := fun hh => hnd.1 (hh ▸ hxs)
            have hval : x.val ≠ n := fun hh => hne (Fin.ext hh)
            have ih' := ihx hnd.2 hxs
            by_cases hx : x.val < n
            · have hx1 : x.val < n + 1 := by omega
              simp only [List.filterMap_cons, hx, hx1, ↓reduceIte, List.sum_cons, ih', add_assoc]
            · have hx1 : ¬ (x.val < n + 1) := by omega
              simp only [List.filterMap_cons, hx, hx1, ↓reduceIte]
              exact ih'
      rw [hsplit (List.finRange d) (List.nodup_finRange d) (List.mem_finRange ⟨n, hn⟩),
        ih (Nat.le_of_succ_le hn)]
      have hs := hstep n hn
      change (mix n - mix 0) + F ⟨n, hn⟩ = mix (n + 1) - mix 0
      rw [show F ⟨n, hn⟩ = mix (n + 1) - mix n from hs]
      abel
  have hfull : ((List.finRange d).map fun r : Fin d =>
      tensorPure (C := D) (d := d) (m := m) ⟨a, ha, fun j =>
        if j = r then u j - w j else if j.val < r.val then u j else w j⟩) =
      ((List.finRange d).filterMap fun r : Fin d =>
        if r.val < d then some (tensorPure (C := D) (d := d) (m := m) ⟨a, ha, fun j =>
          if j = r then u j - w j else if j.val < r.val then u j else w j⟩)
        else none) := by
    have haux : ∀ (l : List (Fin d)),
        (l.map fun r => tensorPure (C := D) (d := d) (m := m) ⟨a, ha, fun j =>
          if j = r then u j - w j else if j.val < r.val then u j else w j⟩) =
        (l.filterMap fun r => if r.val < d then some (tensorPure (C := D) (d := d) (m := m) ⟨a, ha, fun j =>
          if j = r then u j - w j else if j.val < r.val then u j else w j⟩) else none) := by
      intro l; induction l with
      | nil => rfl
      | cons r rs ih => simp only [List.map_cons, List.filterMap_cons, r.isLt, ↓reduceIte, ih]
    exact haux (List.finRange d)
  rw [hfull, hprefix d (le_refl d)]
  have hmd : mix d = tensorPure ⟨a, ha, u⟩ := by
    dsimp only [mix]; congr 1; congr 1; funext j; simp [j.isLt]
  have hm0 : mix 0 = tensorPure ⟨a, ha, w⟩ := by
    dsimp only [mix]; congr
  rw [hmd, hm0]

private theorem tensorIndKHomotopy_zero {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    {f g : KChainMap C D} (h : KChainHomotopy f g) (x : TensorIndObj C d 0) :
    tensorIndKMap (d := d) f 0 x - tensorIndKMap (d := d) g 0 x =
      tensorIndDiff D 0 (tensorIndKHomotopy (d := d) h 0 x) := by
  refine tensorInd_ind (P := fun x =>
    tensorIndKMap (d := d) f 0 x - tensorIndKMap (d := d) g 0 x =
      tensorIndDiff D 0 (tensorIndKHomotopy (d := d) h 0 x)) ?_ ?_ ?_ ?_ x
  · simp only [tensorIndKMap, tensorIndKHomotopy, tensorIndDiff, tensorLift_zero, sub_self]
  · intro t
    have hzero : ∀ i : Fin d, t.deg i = 0 := by
      intro i
      have haux : ∀ (l : List (Fin d)), (l.map t.deg).sum = 0 → ∀ j ∈ l, t.deg j = 0 := by
        intro l hs j hj; induction l with
        | nil => cases hj
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons] at hs
          rcases List.mem_cons.mp hj with rfl | hxs
          · omega
          · exact ih (by omega) hxs
      exact haux (List.finRange d) t.sum_eq i (List.mem_finRange i)
    change tensorPure ⟨t.deg, t.sum_eq, fun i => f.f (t.deg i) (t.vec i)⟩ -
        tensorPure ⟨t.deg, t.sum_eq, fun i => g.f (t.deg i) (t.vec i)⟩ =
      tensorIndDiff D 0 (((List.finRange d).map fun r => tensorIndKHomotopyTerm h t r).sum)
    rw [tensorIndDiff, tensorLift_list_sum, ← tensorPure_telescope t.deg t.sum_eq]
    congr 1; refine List.map_congr_left fun r _ => ?_
    dsimp only [tensorIndKHomotopyTerm]
    rw [tensorLift_smul]
    change _ = ((degSign (prefixDegSum t.deg r) : ℤ) : k) • ((List.finRange d).map _).sum
    rw [list_sum_eq_single (List.finRange d) (List.nodup_finRange d) r (List.mem_finRange r)]
    · dsimp only
      split
      next h0 => simp at h0
      next n hn =>
        have hn0 : n = 0 := by
          have h1 : t.deg r + 1 = n + 1 := by simpa using hn
          have h2 := hzero r; omega
        subst hn0
        rw [prefixDegSum_inc_eq, smul_smul, ← Int.cast_mul, degSign_mul_self, Int.cast_one, one_smul]
        congr 1
        have hdeg : (fun j => if j = r then 0 else if j = r then t.deg r + 1 else t.deg j) = t.deg := by
          funext j; by_cases hj : j = r
          · subst hj; simp [hzero j]
          · simp [hj]
        have htuple : ∀ (a₁ a₂ : Fin d → ℕ) (h₁ : ((List.finRange d).map a₁).sum = 0)
            (h₂ : ((List.finRange d).map a₂).sum = 0)
            (v₁ : ∀ j, (D.obj (a₁ j)).carrier) (v₂ : ∀ j, (D.obj (a₂ j)).carrier)
            (ha : a₁ = a₂),
            (∀ j, castObj D (congrFun ha j) (v₁ j) = v₂ j) →
            (⟨a₁, h₁, v₁⟩ : TensorTuple D d 0) = ⟨a₂, h₂, v₂⟩ := by
          intro a₁ a₂ h₁ h₂ v₁ v₂ ha hv
          subst ha; have : v₁ = v₂ := funext hv; subst this; rfl
        refine htuple _ _ _ _ _ _ hdeg.symm fun j => ?_
        by_cases hj : j = r
        · subst hj; simp only [↓reduceDIte, ↓reduceIte, castObj_trans]
          have hr0 : t.deg j = 0 := hzero j
          have hgoal : ∀ (m₀ : ℕ) (hm : m₀ = 0) (u : (C.obj m₀).carrier),
              castObj D hm (f.f m₀ u - g.f m₀ u) =
              (D.d 0).toFun (castObj D (by simp [hm]) (h.s m₀ u)) := by
            intro m₀ hm u; subst hm; exact h.hom_zero u
          rw [← castObj_trans (C := D) hr0 (by simp)]
          exact congrArg (castObj D _) (hgoal (t.deg j) hr0 (t.vec j))
        · simp only [hj, ↓reduceDIte, ↓reduceIte]
          by_cases hlt : j.val < r.val
          · simp only [hlt, ↓reduceIte, castObj_trans]
          · simp only [hlt, ↓reduceIte, castObj_trans]
    · intro q _ hqr
      dsimp only
      split
      · rfl
      · next n hn => simp [hqr, hzero q] at hn
  · intro u v hu hv
    rw [tensorIndKMap_add, tensorIndKMap_add, tensorIndKHomotopy_add, tensorIndDiff_add]
    rw [show tensorIndKMap f 0 u + tensorIndKMap f 0 v - (tensorIndKMap g 0 u + tensorIndKMap g 0 v) =
      (tensorIndKMap f 0 u - tensorIndKMap g 0 u) + (tensorIndKMap f 0 v - tensorIndKMap g 0 v) by abel,
      hu, hv]
  · intro r u hu
    rw [tensorIndKMap_smul, tensorIndKMap_smul, tensorIndKHomotopy_smul, tensorIndDiff_smul,
      ← smul_sub, hu]

private theorem tensorIndKHomotopy_succ {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    {f g : KChainMap C D} (h : KChainHomotopy f g) (m : ℕ) (x : TensorIndObj C d (m + 1)) :
    tensorIndKMap (d := d) f (m + 1) x - tensorIndKMap (d := d) g (m + 1) x =
      tensorIndDiff D (m + 1) (tensorIndKHomotopy (d := d) h (m + 1) x) +
      tensorIndKHomotopy (d := d) h m (tensorIndDiff C m x) := by
  refine tensorInd_ind (P := fun x =>
    tensorIndKMap (d := d) f (m + 1) x - tensorIndKMap (d := d) g (m + 1) x =
      tensorIndDiff D (m + 1) (tensorIndKHomotopy (d := d) h (m + 1) x) +
      tensorIndKHomotopy (d := d) h m (tensorIndDiff C m x)) ?_ ?_ ?_ ?_ x
  · simp only [tensorIndKMap, tensorIndKHomotopy, tensorIndDiff, tensorLift_zero, sub_self, add_zero]
  · intro t
    have hA_eq : tensorIndDiff D (m + 1) (tensorIndKHomotopy (d := d) h (m + 1) (tensorPure t)) =
      ((List.finRange d).map fun r => ((List.finRange d).map fun q =>
        if hqr : q = r then
          tensorPure ⟨t.deg, t.sum_eq, fun j =>
            if j = r then (D.d (t.deg j)).toFun (h.s (t.deg j) (t.vec j))
            else if j.val < r.val then f.f (t.deg j) (t.vec j)
            else g.f (t.deg j) (t.vec j)⟩
        else
          match hq : t.deg q with
          | 0 => 0
          | p + 1 =>
            (((degSign (prefixDegSum t.deg r) *
               degSign (prefixDegSum (fun j => if j = r then t.deg r + 1 else t.deg j) q)) : ℤ) : k) •
              tensorPure ⟨fun j => if j = q then p else if j = r then t.deg r + 1 else t.deg j, by
                have hdec : ∀ (a : Fin d → ℕ) (s k' : ℕ),
                    ((List.finRange d).map a).sum = s + 1 →
                    ∀ (i : Fin d), a i = k' + 1 →
                    ((List.finRange d).map (fun j => if j = i then k' else a j)).sum = s := by
                  intro a s k' ha i hi
                  have haux : ∀ (l : List (Fin d)), l.Nodup → i ∈ l →
                      (l.map fun j => if j = i then k' else a j).sum + 1 = (l.map a).sum := by
                    intro l hnd hmem; induction l with
                    | nil => cases hmem
                    | cons x xs ih =>
                      simp only [List.nodup_cons] at hnd
                      simp only [List.map_cons, List.sum_cons]
                      rcases List.mem_cons.mp hmem with rfl | hxs
                      · have hnot : ∀ j ∈ xs, (if j = i then k' else a j) = a j := fun j hj => by
                          have hne : j ≠ i := fun hh => hnd.1 (hh ▸ hj)
                          simp [hne]
                        rw [List.map_congr_left hnot, if_pos rfl, hi]; omega
                      · have hne : x ≠ i := fun hh => hnd.1 (hh ▸ hxs)
                        simp only [hne, ↓reduceIte]; have := ih hnd.2 hxs; omega
                  have := haux (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i)
                  omega
                exact hdec _ (m + 1) p (list_sum_inc t.deg t.sum_eq r) q (by simp [hqr, hq]),
                fun j =>
                  if hjq : j = q then
                    if q.val < r.val then
                      castObj D (by simp [hjq]) (f.f p ((C.d p).toFun (castObj C hq (t.vec q))))
                    else
                      castObj D (by simp [hjq]) (g.f p ((C.d p).toFun (castObj C hq (t.vec q))))
                  else if hjr : j = r then
                    castObj D (by simp [hjr, Ne.symm hqr]) (h.s (t.deg r) (t.vec r))
                  else if j.val < r.val then
                    castObj D (by simp [hjq, hjr]) (f.f (t.deg j) (t.vec j))
                  else
                    castObj D (by simp [hjq, hjr]) (g.f (t.deg j) (t.vec j))⟩).sum).sum := by
      change tensorIndDiff D (m + 1) (((List.finRange d).map fun r => tensorIndKHomotopyTerm h t r).sum) = _
      rw [tensorIndDiff, tensorLift_list_sum]
      congr 1; refine List.map_congr_left fun r _ => ?_
      dsimp only [tensorIndKHomotopyTerm]
      rw [tensorLift_smul]
      change ((degSign (prefixDegSum t.deg r) : ℤ) : k) • ((List.finRange d).map _).sum = _
      rw [← list_sum_smul]
      congr 1; refine List.map_congr_left fun q _ => ?_
      dsimp only
      by_cases hqr : q = r
      · subst hqr
        simp only [↓reduceDIte]
        split
        next h0 => simp at h0
        next n hn =>
          have hnr : n = t.deg q := by
            have : t.deg q + 1 = n + 1 := by simpa using hn
            omega
          subst hnr
          rw [prefixDegSum_inc_eq, smul_smul, ← Int.cast_mul, degSign_mul_self, Int.cast_one, one_smul]
          congr 1
          have hdeg : (fun j => if j = q then t.deg q else if j = q then t.deg q + 1 else t.deg j) = t.deg := by
            funext j; by_cases hj : j = q <;> simp [hj]
          have htuple : ∀ (a₁ a₂ : Fin d → ℕ) (h₁ : ((List.finRange d).map a₁).sum = m + 1)
              (h₂ : ((List.finRange d).map a₂).sum = m + 1)
              (v₁ : ∀ j, (D.obj (a₁ j)).carrier) (v₂ : ∀ j, (D.obj (a₂ j)).carrier)
              (ha : a₁ = a₂),
              (∀ j, castObj D (congrFun ha j) (v₁ j) = v₂ j) →
              (⟨a₁, h₁, v₁⟩ : TensorTuple D d (m + 1)) = ⟨a₂, h₂, v₂⟩ := by
            intro a₁ a₂ h₁ h₂ v₁ v₂ ha hv
            subst ha; have : v₁ = v₂ := funext hv; subst this; rfl
          refine htuple _ _ _ _ _ _ hdeg fun j => ?_
          by_cases hj : j = q
          · subst hj; simp only [↓reduceDIte, ↓reduceIte, castObj_trans, castObj_refl]
          · simp only [hj, ↓reduceDIte, ↓reduceIte]
            by_cases hlt : j.val < q.val <;> simp [hlt, castObj_trans, castObj_refl]
      · simp only [hqr, ↓reduceDIte]
        split
        next hq0 =>
          have htq : t.deg q = 0 := by simpa [hqr] using hq0
          rw [smul_zero]; symm
          split
          · rfl
          · next p hp => rw [htq] at hp; omega
        next p hp =>
          have htq : t.deg q = p + 1 := by simpa [hqr] using hp
          symm; split
          next h0 => rw [htq] at h0; omega
          next p' hp' =>
            have hpp : p' = p := by rw [htq] at hp'; omega
            subst p'
            symm
            rw [smul_smul, ← Int.cast_mul]
            congr 2
            have htuple : ∀ (a₁ : Fin d → ℕ) (h₁ h₂ : ((List.finRange d).map a₁).sum = m + 1)
                (v₁ v₂ : ∀ j, (D.obj (a₁ j)).carrier),
                (∀ j, v₁ j = v₂ j) →
                (⟨a₁, h₁, v₁⟩ : TensorTuple D d (m + 1)) = ⟨a₁, h₂, v₂⟩ := by
              intro a₁ h₁ h₂ v₁ v₂ hv; have : v₁ = v₂ := funext hv; subst this; rfl
            refine htuple _ _ _ _ _ fun j => ?_
            by_cases hjq : j = q
            · subst hjq; simp only [↓reduceDIte, hqr]
              by_cases hlt : j.val < r.val
              · simp only [hlt, ↓reduceIte, castObj_trans]
                congr 1
                have hcast_f : ∀ (n₁ n₂ : ℕ) (e : n₁ = n₂) (u : (C.obj n₁).carrier),
                    castObj D e (f.f n₁ u) = f.f n₂ (castObj C e u) := by
                  intro n₁ n₂ e u; subst e; rfl
                rw [hcast_f, f.comm]
              · simp only [hlt, ↓reduceIte, castObj_trans]
                congr 1
                have hcast_g : ∀ (n₁ n₂ : ℕ) (e : n₁ = n₂) (u : (C.obj n₁).carrier),
                    castObj D e (g.f n₁ u) = g.f n₂ (castObj C e u) := by
                  intro n₁ n₂ e u; subst e; rfl
                rw [hcast_g, g.comm]
            · by_cases hjr : j = r
              · subst hjr; simp only [hjq, ↓reduceDIte, castObj_trans]
              · simp only [hjq, hjr, ↓reduceDIte]
                by_cases hlt : j.val < r.val <;> simp [hlt, castObj_trans]
    have hB_eq : tensorIndKHomotopy (d := d) h m (tensorIndDiff C m (tensorPure t)) =
      ((List.finRange d).map fun r => ((List.finRange d).map fun q =>
        if hqr : q = r then
          match hq : t.deg r with
          | 0 => 0
          | p + 1 =>
            tensorPure ⟨t.deg, t.sum_eq, fun j =>
              if hj : j = r then castObj D (hj ▸ hq.symm) (h.s p ((C.d p).toFun (castObj C hq (t.vec r))))
              else if j.val < r.val then f.f (t.deg j) (t.vec j)
              else g.f (t.deg j) (t.vec j)⟩
        else
          match hq : t.deg q with
          | 0 => 0
          | p + 1 =>
            (((degSign (prefixDegSum t.deg q) *
               degSign (prefixDegSum (fun j => if j = q then p else t.deg j) r)) : ℤ) : k) •
              tensorPure ⟨fun j => if j = q then p else if j = r then t.deg r + 1 else t.deg j, by
                have hdec : ∀ (a : Fin d → ℕ) (s k' : ℕ),
                    ((List.finRange d).map a).sum = s + 1 →
                    ∀ (i : Fin d), a i = k' + 1 →
                    ((List.finRange d).map (fun j => if j = i then k' else a j)).sum = s := by
                  intro a s k' ha i hi
                  have haux : ∀ (l : List (Fin d)), l.Nodup → i ∈ l →
                      (l.map fun j => if j = i then k' else a j).sum + 1 = (l.map a).sum := by
                    intro l hnd hmem; induction l with
                    | nil => cases hmem
                    | cons x xs ih =>
                      simp only [List.nodup_cons] at hnd
                      simp only [List.map_cons, List.sum_cons]
                      rcases List.mem_cons.mp hmem with rfl | hxs
                      · have hnot : ∀ j ∈ xs, (if j = i then k' else a j) = a j := fun j hj => by
                          have hne : j ≠ i := fun hh => hnd.1 (hh ▸ hj)
                          simp [hne]
                        rw [List.map_congr_left hnot, if_pos rfl, hi]; omega
                      · have hne : x ≠ i := fun hh => hnd.1 (hh ▸ hxs)
                        simp only [hne, ↓reduceIte]; have := ih hnd.2 hxs; omega
                  have := haux (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i)
                  omega
                exact hdec _ (m + 1) p (list_sum_inc t.deg t.sum_eq r) q (by simp [hqr, hq]),
                fun j =>
                  if hjq : j = q then
                    if q.val < r.val then
                      castObj D (by simp [hjq]) (f.f p ((C.d p).toFun (castObj C hq (t.vec q))))
                    else
                      castObj D (by simp [hjq]) (g.f p ((C.d p).toFun (castObj C hq (t.vec q))))
                  else if hjr : j = r then
                    castObj D (by simp [hjr, Ne.symm hqr]) (h.s (t.deg r) (t.vec r))
                  else if j.val < r.val then
                    castObj D (by simp [hjq, hjr]) (f.f (t.deg j) (t.vec j))
                  else
                    castObj D (by simp [hjq, hjr]) (g.f (t.deg j) (t.vec j))⟩).sum).sum := by
      change tensorIndKHomotopy (d := d) h m (((List.finRange d).map _).sum) = _
      rw [tensorIndKHomotopy, tensorLift_list_sum, list_sum_map_comm]
      congr 1; refine List.map_congr_left fun q _ => ?_
      dsimp only
      split
      next hq0 =>
        rw [tensorLift_zero]
        symm
        rw [List.map_congr_left (g := fun _ => (0 : TensorIndObj D d (m + 1))) (fun r _ => by
          by_cases hqr : q = r
          · subst hqr; simp only [↓reduceDIte]
            split
            · rfl
            · next p hp => rw [hq0] at hp; omega
          · simp only [hqr, ↓reduceDIte]
            split
            · rfl
            · next p hp => rw [hq0] at hp; omega), list_sum_zero]
      next p hq =>
        rw [tensorLift_smul]
        change ((degSign (prefixDegSum t.deg q) : ℤ) : k) • ((List.finRange d).map _).sum = _
        rw [← list_sum_smul]
        congr 1; refine List.map_congr_left fun r _ => ?_
        dsimp only [tensorIndKHomotopyTerm]
        by_cases hqr : q = r
        · subst hqr
          simp only [↓reduceDIte]
          symm; split
          next h0 => rw [hq] at h0; omega
          next p' hp' =>
            have hpp : p' = p := by rw [hq] at hp'; omega
            subst p'
            symm
            have hpref : prefixDegSum (fun j => if j = q then p else t.deg j) q = prefixDegSum t.deg q := by
              unfold prefixDegSum; congr 1; refine List.filterMap_congr fun j _ => ?_
              by_cases hj : j.val < q.val
              · have hne : j ≠ q := fun hh => by subst hh; omega
                simp [hj, hne]
              · simp [hj]
            rw [hpref, smul_smul, ← Int.cast_mul, degSign_mul_self, Int.cast_one, one_smul]
            congr 1
            have hdeg : (fun j => if j = q then (if q = q then p else t.deg q) + 1
                else if j = q then p else t.deg j) = t.deg := by
              funext j; by_cases hj : j = q
              · subst hj; simp [hq]
              · simp [hj]
            have htuple : ∀ (a₁ a₂ : Fin d → ℕ) (h₁ : ((List.finRange d).map a₁).sum = m + 1)
                (h₂ : ((List.finRange d).map a₂).sum = m + 1)
                (v₁ : ∀ j, (D.obj (a₁ j)).carrier) (v₂ : ∀ j, (D.obj (a₂ j)).carrier)
                (ha : a₁ = a₂),
                (∀ j, castObj D (congrFun ha j) (v₁ j) = v₂ j) →
                (⟨a₁, h₁, v₁⟩ : TensorTuple D d (m + 1)) = ⟨a₂, h₂, v₂⟩ := by
              intro a₁ a₂ h₁ h₂ v₁ v₂ ha hv
              subst ha; have : v₁ = v₂ := funext hv; subst this; rfl
            refine htuple _ _ _ _ _ _ hdeg fun j => ?_
            have hcast_f : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (u : (C.obj n₁).carrier),
                castObj D e (f.f n₁ u) = f.f n₂ (castObj C e u) := by
              intro n₁ n₂ e u; subst e; rfl
            have hcast_g : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (u : (C.obj n₁).carrier),
                castObj D e (g.f n₁ u) = g.f n₂ (castObj C e u) := by
              intro n₁ n₂ e u; subst e; rfl
            have hcast_s : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (u : (C.obj n₁).carrier),
                castObj D (congrArg (· + 1) e) (h.s n₁ u) = h.s n₂ (castObj C e u) := by
              intro n₁ n₂ e u; subst e; rfl
            by_cases hj : j = q
            · subst hj; simp only [↓reduceDIte, castObj_trans]
              rw [show castObj D (by simp [hq]) (h.s (if j = j then p else t.deg j)
                  (castObj C (by simp) ((C.d p).toFun (castObj C hq (t.vec j))))) =
                  castObj D hq.symm (castObj D (congrArg (· + 1) (if_pos rfl))
                    (h.s (if j = j then p else t.deg j)
                      (castObj C (by simp) ((C.d p).toFun (castObj C hq (t.vec j))))))
                by rw [castObj_trans]]
              rw [hcast_s (if_pos rfl), castObj_trans, castObj_refl]
            · simp only [hj, ↓reduceDIte]
              by_cases hlt : j.val < q.val
              · simp only [hlt, ↓reduceIte, castObj_trans]
                rw [hcast_f (if_neg hj), castObj_trans, castObj_refl]
              · simp only [hlt, ↓reduceIte, castObj_trans]
                rw [hcast_g (if_neg hj), castObj_trans, castObj_refl]
        · simp only [hqr, ↓reduceDIte]
          symm; split
          next h0 => rw [hq] at h0; omega
          next p' hp' =>
            have hpp : p' = p := by rw [hq] at hp'; omega
            subst p'
            symm
            rw [smul_smul, ← Int.cast_mul]
            congr 2
            have hdeg : (fun j => if j = r then (if r = q then p else t.deg r) + 1
                else if j = q then p else t.deg j) =
                (fun j => if j = q then p else if j = r then t.deg r + 1 else t.deg j) := by
              funext j; by_cases hjq : j = q
              · subst hjq; simp [hqr]
              · by_cases hjr : j = r
                · subst hjr; simp [Ne.symm hqr]
                · simp [hjq, hjr]
            have htuple : ∀ (a₁ a₂ : Fin d → ℕ) (h₁ : ((List.finRange d).map a₁).sum = m + 1)
                (h₂ : ((List.finRange d).map a₂).sum = m + 1)
                (v₁ : ∀ j, (D.obj (a₁ j)).carrier) (v₂ : ∀ j, (D.obj (a₂ j)).carrier)
                (ha : a₁ = a₂),
                (∀ j, castObj D (congrFun ha j) (v₁ j) = v₂ j) →
                (⟨a₁, h₁, v₁⟩ : TensorTuple D d (m + 1)) = ⟨a₂, h₂, v₂⟩ := by
              intro a₁ a₂ h₁ h₂ v₁ v₂ ha hv
              subst ha; have : v₁ = v₂ := funext hv; subst this; rfl
            refine htuple _ _ _ _ _ _ hdeg fun j => ?_
            have hrq : r ≠ q := Ne.symm hqr
            have hcast_f : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (u : (C.obj n₁).carrier),
                castObj D e (f.f n₁ u) = f.f n₂ (castObj C e u) := by
              intro n₁ n₂ e u; subst e; rfl
            have hcast_g : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (u : (C.obj n₁).carrier),
                castObj D e (g.f n₁ u) = g.f n₂ (castObj C e u) := by
              intro n₁ n₂ e u; subst e; rfl
            have hcast_s : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (u : (C.obj n₁).carrier),
                castObj D (congrArg (· + 1) e) (h.s n₁ u) = h.s n₂ (castObj C e u) := by
              intro n₁ n₂ e u; subst e; rfl
            by_cases hjq : j = q
            · subst hjq; simp only [hqr, ↓reduceDIte]
              by_cases hlt : j.val < r.val
              · simp only [hlt, ↓reduceIte, castObj_trans]
                rw [show castObj D (by simp) (f.f (if j = j then p else t.deg j)
                    (castObj C (by simp) ((C.d p).toFun (castObj C hq (t.vec j))))) =
                    castObj D (by simp) (castObj D (if_pos rfl)
                      (f.f (if j = j then p else t.deg j)
                        (castObj C (by simp) ((C.d p).toFun (castObj C hq (t.vec j))))))
                  by rw [castObj_trans]]
                rw [hcast_f, castObj_trans, castObj_refl]
              · simp only [hlt, ↓reduceIte, castObj_trans]
                rw [show castObj D (by simp) (g.f (if j = j then p else t.deg j)
                    (castObj C (by simp) ((C.d p).toFun (castObj C hq (t.vec j))))) =
                    castObj D (by simp) (castObj D (if_pos rfl)
                      (g.f (if j = j then p else t.deg j)
                        (castObj C (by simp) ((C.d p).toFun (castObj C hq (t.vec j))))))
                  by rw [castObj_trans]]
                rw [hcast_g, castObj_trans, castObj_refl]
            · by_cases hjr : j = r
              · subst hjr; simp only [hjq, ↓reduceDIte, castObj_trans]
                rw [show castObj D (by simp [hjq]) (h.s (if j = q then p else t.deg j)
                    (castObj C (by simp [hjq]) (t.vec j))) =
                    castObj D (by simp [hjq]) (castObj D (congrArg (· + 1) (if_neg hjq))
                      (h.s (if j = q then p else t.deg j)
                        (castObj C (by simp [hjq]) (t.vec j))))
                  by rw [castObj_trans]]
                rw [hcast_s (if_neg hjq), castObj_trans, castObj_refl]
              · simp only [hjq, hjr, ↓reduceDIte]
                by_cases hlt : j.val < r.val
                · simp only [hlt, ↓reduceIte, castObj_trans]
                  rw [show castObj D (by simp [hjq, hjr]) (f.f (if j = q then p else t.deg j)
                      (castObj C (by simp [hjq]) (t.vec j))) =
                      castObj D (by simp [hjq, hjr]) (castObj D (if_neg hjq)
                        (f.f (if j = q then p else t.deg j)
                          (castObj C (by simp [hjq]) (t.vec j))))
                    by rw [castObj_trans]]
                  rw [hcast_f, castObj_trans, castObj_refl]
                · simp only [hlt, ↓reduceIte, castObj_trans]
                  rw [show castObj D (by simp [hjq, hjr]) (g.f (if j = q then p else t.deg j)
                      (castObj C (by simp [hjq]) (t.vec j))) =
                      castObj D (by simp [hjq, hjr]) (castObj D (if_neg hjq)
                        (g.f (if j = q then p else t.deg j)
                          (castObj C (by simp [hjq]) (t.vec j))))
                    by rw [castObj_trans]]
                  rw [hcast_g, castObj_trans, castObj_refl]
    rw [hA_eq, hB_eq, ← list_sum_add]
    change tensorPure ⟨t.deg, t.sum_eq, fun i => f.f (t.deg i) (t.vec i)⟩ -
        tensorPure ⟨t.deg, t.sum_eq, fun i => g.f (t.deg i) (t.vec i)⟩ = _
    rw [← tensorPure_telescope t.deg t.sum_eq]
    congr 1; refine List.map_congr_left fun r _ => ?_
    rw [← list_sum_add]
    rw [list_sum_eq_single (List.finRange d) (List.nodup_finRange d) r (List.mem_finRange r)]
    · simp only [↓reduceDIte]
      split
      next hr0 =>
        rw [add_zero]
        congr 1; congr 1; funext j
        by_cases hj : j = r
        · subst hj; simp only [↓reduceIte]
          have hgoal : ∀ (m₀ : ℕ) (hm : m₀ = 0) (u : (C.obj m₀).carrier),
              f.f m₀ u - g.f m₀ u = (D.d m₀).toFun (h.s m₀ u) := by
            intro m₀ hm u; subst hm; exact h.hom_zero u
          exact hgoal (t.deg j) hr0 (t.vec j)
        · simp [hj]
      next p hr =>
        let base : ∀ j : Fin d, (D.obj (t.deg j)).carrier := fun j =>
          if j.val < r.val then f.f (t.deg j) (t.vec j) else g.f (t.deg j) (t.vec j)
        have h1 : (fun j => if j = r then f.f (t.deg j) (t.vec j) - g.f (t.deg j) (t.vec j)
            else if j.val < r.val then f.f (t.deg j) (t.vec j) else g.f (t.deg j) (t.vec j)) =
            depUpdate (M := fun s => (D.obj s).carrier) base r
              ((D.d (t.deg r)).toFun (h.s (t.deg r) (t.vec r)) +
               castObj D hr.symm (h.s p ((C.d p).toFun (castObj C hr (t.vec r))))) := by
          funext j; by_cases hj : j = r
          · subst hj; simp only [↓reduceIte, depUpdate, ↓reduceDIte]
            have hgoal : ∀ (m₀ : ℕ) (hm : m₀ = p + 1) (u : (C.obj m₀).carrier),
                f.f m₀ u - g.f m₀ u =
                  (D.d m₀).toFun (h.s m₀ u) + castObj D hm.symm (h.s p ((C.d p).toFun (castObj C hm u))) := by
              intro m₀ hm u; subst hm; exact h.hom_succ p u
            exact hgoal (t.deg j) hr (t.vec j)
          · simp [depUpdate, hj, base]
        have h2 : (fun j => if j = r then (D.d (t.deg j)).toFun (h.s (t.deg j) (t.vec j))
            else if j.val < r.val then f.f (t.deg j) (t.vec j) else g.f (t.deg j) (t.vec j)) =
            depUpdate (M := fun s => (D.obj s).carrier) base r
              ((D.d (t.deg r)).toFun (h.s (t.deg r) (t.vec r))) := by
          funext j; by_cases hj : j = r
          · subst hj; simp [depUpdate]
          · simp [depUpdate, hj, base]
        have h3 : (fun j => if hj : j = r then castObj D (hj ▸ hr.symm) (h.s p ((C.d p).toFun (castObj C hr (t.vec r))))
            else if j.val < r.val then f.f (t.deg j) (t.vec j) else g.f (t.deg j) (t.vec j)) =
            depUpdate (M := fun s => (D.obj s).carrier) base r
              (castObj D hr.symm (h.s p ((C.d p).toFun (castObj C hr (t.vec r))))) := by
          funext j; by_cases hj : j = r
          · subst hj; simp [depUpdate]
          · simp [depUpdate, hj, base]
        rw [h1, h2, h3]
        exact tensorPure_add t.deg t.sum_eq base r _ _
    · intro q _ hqr
      simp only [hqr, ↓reduceDIte]
      split
      · rw [add_zero]
      · next p hq =>
        rw [← add_smul, ← Int.cast_add]
        have hcancel : degSign (prefixDegSum t.deg r) *
              degSign (prefixDegSum (fun j => if j = r then t.deg r + 1 else t.deg j) q) +
            degSign (prefixDegSum t.deg q) *
              degSign (prefixDegSum (fun j => if j = q then p else t.deg j) r) = 0 := by
          rcases Nat.lt_or_gt_of_ne (fun hh => hqr (Fin.ext hh)) with hlt | hgt
          · rw [prefixDegSum_inc_lt t.deg r q hlt]
            have hgt' := prefixDegSum_dec_gt t.deg q r p hq hlt
            have hds : degSign (prefixDegSum t.deg r) =
                -degSign (prefixDegSum (fun j => if j = q then p else t.deg j) r) := by
              rw [← hgt', degSign_succ]
            rw [hds]; ring
          · rw [prefixDegSum_inc_gt t.deg r q hgt, degSign_succ,
              prefixDegSum_dec_lt t.deg q r p hq hgt]
            ring
        rw [hcancel, Int.cast_zero, zero_smul]
  · intro u v hu hv
    rw [tensorIndKMap_add, tensorIndKMap_add, tensorIndKHomotopy_add, tensorIndDiff_add,
      tensorIndDiff_add, tensorIndKHomotopy_add]
    have hrew : tensorIndKMap f (m + 1) u + tensorIndKMap f (m + 1) v -
        (tensorIndKMap g (m + 1) u + tensorIndKMap g (m + 1) v) =
        (tensorIndKMap f (m + 1) u - tensorIndKMap g (m + 1) u) +
        (tensorIndKMap f (m + 1) v - tensorIndKMap g (m + 1) v) := by abel
    rw [hrew, hu, hv]; abel
  · intro r u hu
    rw [tensorIndKMap_smul, tensorIndKMap_smul, tensorIndKHomotopy_smul, tensorIndDiff_smul,
      tensorIndDiff_smul, tensorIndKHomotopy_smul, ← smul_sub, hu, smul_add]

private theorem part2_homotopy_equiv {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {C D : GChainComplex k (HSub H)}
    {φ : GChainMap C D} (heq : IsKHomotopyEquiv φ) :
    ∃ (ψ : ∀ m : ℕ, TensorIndObj D d m → TensorIndObj C d m),
      (∀ m x y, ψ m (x + y) = ψ m x + ψ m y) ∧
      (∀ m (r : k) x, ψ m (r • x) = r • ψ m x) ∧
      (∀ m x, tensorIndDiff C m (ψ (m + 1) x) = ψ m (tensorIndDiff D m x)) ∧
      (∃ s : ∀ m, TensorIndObj C d m → TensorIndObj C d (m + 1),
        (∀ m x y, s m (x + y) = s m x + s m y) ∧
        (∀ m (r : k) x, s m (r • x) = r • s m x) ∧
        (∀ x, ψ 0 (tensorIndMap (d := d) φ 0 x) - x = tensorIndDiff C 0 (s 0 x)) ∧
        (∀ m x, ψ (m + 1) (tensorIndMap (d := d) φ (m + 1) x) - x =
          tensorIndDiff C (m + 1) (s (m + 1) x) + s m (tensorIndDiff C m x))) ∧
      (∃ t : ∀ m, TensorIndObj D d m → TensorIndObj D d (m + 1),
        (∀ m x y, t m (x + y) = t m x + t m y) ∧
        (∀ m (r : k) x, t m (r • x) = r • t m x) ∧
        (∀ x, tensorIndMap (d := d) φ 0 (ψ 0 x) - x = tensorIndDiff D 0 (t 0 x)) ∧
        (∀ m x, tensorIndMap (d := d) φ (m + 1) (ψ (m + 1) x) - x =
          tensorIndDiff D (m + 1) (t (m + 1) x) + t m (tensorIndDiff D m x))) := by
  rcases heq with ⟨ψ, hψ_add, hψ_smul, hψ_comm,
    ⟨s, hs_add, hs_smul, hs0, hss⟩, ⟨t, ht_add, ht_smul, ht0, hts⟩⟩
  let ψk : KChainMap D C :=
    { f := ψ, map_add := hψ_add, map_smul := hψ_smul, comm := hψ_comm }
  let φk : KChainMap C D := KChainMap.ofGChainMap φ
  let hL : KChainHomotopy (ψk.comp φk) (KChainMap.id C) :=
    { s := s, map_add := hs_add, map_smul := hs_smul, hom_zero := hs0, hom_succ := hss }
  let hR : KChainHomotopy (φk.comp ψk) (KChainMap.id D) :=
    { s := t, map_add := ht_add, map_smul := ht_smul, hom_zero := ht0, hom_succ := hts }
  refine ⟨tensorIndKMap (d := d) ψk,
    tensorIndKMap_add ψk, tensorIndKMap_smul ψk, tensorIndKMap_diff ψk,
    ⟨tensorIndKHomotopy (d := d) hL,
      tensorIndKHomotopy_add hL, tensorIndKHomotopy_smul hL,
      fun x => by
        have h1 := tensorIndKHomotopy_zero (d := d) hL x
        rw [tensorIndKMap_comp, tensorIndKMap_ofGChainMap, tensorIndKMap_id] at h1
        exact h1,
      fun m x => by
        have h1 := tensorIndKHomotopy_succ (d := d) hL m x
        rw [tensorIndKMap_comp, tensorIndKMap_ofGChainMap, tensorIndKMap_id] at h1
        exact h1⟩,
    ⟨tensorIndKHomotopy (d := d) hR,
      tensorIndKHomotopy_add hR, tensorIndKHomotopy_smul hR,
      fun x => by
        have h1 := tensorIndKHomotopy_zero (d := d) hR x
        rw [tensorIndKMap_comp, tensorIndKMap_ofGChainMap, tensorIndKMap_id] at h1
        exact h1,
      fun m x => by
        have h1 := tensorIndKHomotopy_succ (d := d) hR m x
        rw [tensorIndKMap_comp, tensorIndKMap_ofGChainMap, tensorIndKMap_id] at h1
        exact h1⟩⟩

private theorem gLinearMap_map_zero {k : Type} [CommRing k] {G : Type} [Group G]
    {M N : GMod k G} (f : GLinearMap M N) : f.toFun 0 = 0 := by
  have := f.map_smul (0 : k) 0
  simpa using this

private theorem tensorIndAug_add {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {P : GChainComplex k (HSub H)}
    (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))) (x y : TensorIndObj P d 0) :
    tensorIndAug (d := d) aug (x + y) = tensorIndAug (d := d) aug x + tensorIndAug (d := d) aug y := by
  unfold tensorIndAug; exact tensorLift_add _ _ _ x y

private theorem tensorIndAug_smul {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {P : GChainComplex k (HSub H)}
    (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))) (r : k) (x : TensorIndObj P d 0) :
    tensorIndAug (d := d) aug (r • x) = r * tensorIndAug (d := d) aug x := by
  unfold tensorIndAug; exact tensorLift_smul _ _ _ r x

private theorem tensorIndAug_diff_zero {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} {P : GChainComplex k (HSub H)}
    (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H)))
    (haug_d0 : ∀ x, aug.toFun ((P.d 0).toFun x) = 0)
    (y : TensorIndObj P d 1) :
    tensorIndAug (d := d) aug (tensorIndDiff P 0 y) = 0 := by
  refine tensorInd_ind (P := fun y => tensorIndAug (d := d) aug (tensorIndDiff P 0 y) = 0)
    ?_ ?_ ?_ ?_ y
  · simp only [tensorIndDiff, tensorIndAug, tensorLift_zero]
  · intro t
    change tensorIndAug (d := d) aug (((List.finRange d).map _).sum) = 0
    rw [tensorIndAug, tensorLift_list_sum]
    rw [List.map_congr_left (g := fun _ => (0 : k)) (fun r _ => by
      dsimp only
      split
      · exact tensorLift_zero _ _ _
      · next n hn =>
        rw [tensorLift_smul]
        have hn0 : n = 0 := by
          have hle : t.deg r ≤ ((List.finRange d).map t.deg).sum := by
            have haux : ∀ (l : List (Fin d)), r ∈ l → t.deg r ≤ (l.map t.deg).sum := by
              intro l hmem; induction l with
              | nil => cases hmem
              | cons x xs ih =>
                simp only [List.map_cons, List.sum_cons]
                rcases List.mem_cons.mp hmem with rfl | hxs
                · omega
                · have := ih hxs; omega
            exact haux (List.finRange d) (List.mem_finRange r)
          have hsum := t.sum_eq
          omega
        subst hn0
        have hmem_zero : ∀ (l : List (Fin d)) (F : Fin d → k), r ∈ l → F r = 0 → (l.map F).prod = 0 := by
          intro l F hm hFr; induction l with
          | nil => cases hm
          | cons x xs ih =>
            simp only [List.map_cons, List.prod_cons]
            rcases List.mem_cons.mp hm with rfl | hxs
            · rw [hFr, zero_mul]
            · rw [ih hxs, mul_zero]
        refine mul_eq_zero_of_right _ (hmem_zero (List.finRange d) _ (List.mem_finRange r) ?_)
        dsimp only
        simp only [↓reduceDIte, castObj_trans, castObj_refl]
        exact haug_d0 _), list_sum_zero]
  · intro u v hu hv; rw [tensorIndDiff_add, tensorIndAug_add, hu, hv, add_zero]
  · intro r u hu; rw [tensorIndDiff_smul, tensorIndAug_smul, hu, mul_zero]

private theorem part2_exact {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} (P : GChainComplex k (HSub H))
    (hP : IsKSplitProjRes P (TrivialGMod k (HSub H))) :
    Function.Surjective (tensorIndAug (d := d) hP.aug) ∧
    (∀ x, tensorIndAug (d := d) hP.aug x = 0 ↔ ∃ y, tensorIndDiff P 0 y = x) ∧
    (∀ m (x : TensorIndObj P d (m + 1)),
      tensorIndDiff (d := d) P m x = 0 ↔ ∃ y, tensorIndDiff (d := d) P (m + 1) y = x) := by
  let projP : KChainMap P P :=
    { f := fun m x => match m with | 0 => hP.sec (hP.aug.toFun x) | _ + 1 => 0
      map_add := fun m x y => by
        cases m with
        | zero => dsimp only; rw [hP.aug.map_add, hP.sec_add]
        | succ _ => simp
      map_smul := fun m r x => by
        cases m with
        | zero => dsimp only; rw [hP.aug.map_smul, hP.sec_smul]
        | succ _ => simp
      comm := fun m x => by
        cases m with
        | zero =>
          dsimp only
          have haug0 : hP.aug.toFun ((P.d 0).toFun x) = 0 :=
            (hP.exact_zero _).mpr ⟨x, rfl⟩
          rw [haug0, gLinearMap_map_zero]
          have h0 : hP.sec (0 : (TrivialGMod k (HSub H)).carrier) = 0 := by
            have := hP.sec_smul (0 : k) (0 : (TrivialGMod k (HSub H)).carrier)
            rw [zero_smul, zero_smul] at this
            exact this
          exact h0.symm
        | succ _ => exact gLinearMap_map_zero (P.d _) }
  let hContr : KChainHomotopy projP (KChainMap.id P) :=
    { s := hP.contr
      map_add := hP.contr_add
      map_smul := hP.contr_smul
      hom_zero := hP.contr_zero
      hom_succ := fun m x => by
        change 0 - x = (P.d (m + 1)).toFun (hP.contr (m + 1) x) + hP.contr m ((P.d m).toFun x)
        rw [zero_sub]
        exact hP.contr_succ m x }
  let base0 : TensorIndObj P d 0 :=
    tensorPure ⟨fun _ => 0, by simp, fun _ => hP.sec (1 : k)⟩
  have haug_base0 : tensorIndAug (d := d) hP.aug base0 = 1 := by
    let v1 : k := hP.aug.toFun (hP.sec (1 : k))
    have hv1 : v1 = 1 := hP.aug_sec (1 : k)
    change ((List.finRange d).map fun _ => v1).prod = 1
    have h1 : ∀ (l : List (Fin d)), (l.map fun _ => v1).prod = 1 := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => simp [hv1]
    exact h1 (List.finRange d)
  have hproj0 : ∀ x : TensorIndObj P d 0,
      tensorIndKMap (d := d) projP 0 x = (tensorIndAug (d := d) hP.aug x) • base0 := by
    intro x
    refine tensorInd_ind (P := fun x =>
      tensorIndKMap (d := d) projP 0 x = (tensorIndAug (d := d) hP.aug x) • base0) ?_ ?_ ?_ ?_ x
    · simp only [tensorIndKMap, tensorIndAug, tensorLift_zero, zero_smul]
    · intro t
      have hzero : ∀ i : Fin d, t.deg i = 0 := by
        intro i
        have haux : ∀ (l : List (Fin d)), (l.map t.deg).sum = 0 → ∀ j ∈ l, t.deg j = 0 := by
          intro l hs j hj; induction l with
          | nil => cases hj
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons] at hs
            rcases List.mem_cons.mp hj with rfl | hxs
            · omega
            · exact ih (by omega) hxs
        exact haux (List.finRange d) t.sum_eq i (List.mem_finRange i)
      let c : Fin d → k := fun i => hP.aug.toFun (castObj P (hzero i) (t.vec i))
      have hstep : ∀ (n : ℕ) (hn : n ≤ d),
          tensorPure (C := P) (d := d) (m := 0) ⟨fun _ => 0, by simp, fun j =>
            if j.val < n then c j • hP.sec (1 : k) else hP.sec (1 : k)⟩ =
          (((List.finRange d).filterMap fun j : Fin d => if j.val < n then some (c j) else none).prod) • base0 := by
        intro n; induction n with
        | zero =>
          intro _
          have h0 : ((List.finRange d).filterMap fun j : Fin d =>
              if j.val < 0 then some (c j) else none) = [] := by simp
          rw [h0, List.prod_nil, one_smul]
          dsimp only [base0]; congr
        | succ n ih =>
          intro hn
          let idx : Fin d := ⟨n, hn⟩
          let v_prev : ∀ j : Fin d, (P.obj 0).carrier := fun j =>
            if j.val < n then c j • hP.sec (1 : k) else hP.sec (1 : k)
          have hupd : (fun j : Fin d => if j.val < n + 1 then c j • hP.sec (1 : k) else hP.sec (1 : k)) =
              depUpdate (M := fun s => (P.obj s).carrier) v_prev idx (c idx • hP.sec (1 : k)) := by
            funext j; by_cases hj : j = idx
            · subst hj; simp [depUpdate, idx]
            · have hne : j.val ≠ n := fun hh => hj (Fin.ext hh)
              have hiff : (j.val < n + 1) ↔ (j.val < n) := by omega
              simp [depUpdate, hj, v_prev, hiff]
          have hupd2 : v_prev = depUpdate (M := fun s => (P.obj s).carrier) v_prev idx (hP.sec (1 : k)) := by
            funext j; by_cases hj : j = idx
            · subst hj; simp [depUpdate, v_prev, idx]
            · simp [depUpdate, hj]
          rw [hupd, tensorPure_smul, ← hupd2, ih (Nat.le_of_succ_le hn), smul_smul]
          congr 1
          have hsplit : ∀ (l : List (Fin d)), l.Nodup → idx ∈ l →
              (l.filterMap fun j => if j.val < n + 1 then some (c j) else none).prod =
              c idx * (l.filterMap fun j => if j.val < n then some (c j) else none).prod := by
            intro l hnd hmem; induction l with
            | nil => cases hmem
            | cons x xs ihx =>
              simp only [List.nodup_cons] at hnd
              rcases List.mem_cons.mp hmem with rfl | hxs
              · have hcongr : xs.filterMap (fun j => if j.val < n + 1 then some (c j) else none) =
                    xs.filterMap (fun j => if j.val < n then some (c j) else none) :=
                  List.filterMap_congr fun y hy => by
                    have hne : y ≠ idx := fun hh => hnd.1 (hh ▸ hy)
                    have hval : y.val ≠ n := fun hh => hne (Fin.ext hh)
                    have hiff : (y.val < n + 1) ↔ (y.val < n) := by omega
                    simp [hiff]
                simp only [List.filterMap_cons, idx, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte,
                  List.prod_cons, hcongr]
              · have hne : x ≠ idx := fun hh => hnd.1 (hh ▸ hxs)
                have hval : x.val ≠ n := fun hh => hne (Fin.ext hh)
                have ih' := ihx hnd.2 hxs
                by_cases hx : x.val < n
                · have hx1 : x.val < n + 1 := by omega
                  simp only [List.filterMap_cons, hx, hx1, ↓reduceIte, List.prod_cons, ih']
                  ring
                · have hx1 : ¬ (x.val < n + 1) := by omega
                  simp only [List.filterMap_cons, hx, hx1, ↓reduceIte]
                  exact ih'
          rw [hsplit (List.finRange d) (List.nodup_finRange d) (List.mem_finRange idx)]
      have hLHS : tensorIndKMap (d := d) projP 0 (tensorPure t) =
          tensorPure ⟨fun _ => 0, by simp, fun j => if j.val < d then c j • hP.sec (1 : k) else hP.sec (1 : k)⟩ := by
        change tensorPure ⟨t.deg, t.sum_eq, fun j => projP.f (t.deg j) (t.vec j)⟩ = _
        congr 1
        have hdeg : t.deg = fun _ => 0 := funext hzero
        have htuple : ∀ (a₁ a₂ : Fin d → ℕ) (h₁ : ((List.finRange d).map a₁).sum = 0)
            (h₂ : ((List.finRange d).map a₂).sum = 0)
            (v₁ : ∀ j, (P.obj (a₁ j)).carrier) (v₂ : ∀ j, (P.obj (a₂ j)).carrier)
            (ha : a₁ = a₂),
            (∀ j, castObj P (congrFun ha j) (v₁ j) = v₂ j) →
            (⟨a₁, h₁, v₁⟩ : TensorTuple P d 0) = ⟨a₂, h₂, v₂⟩ := by
          intro a₁ a₂ h₁ h₂ v₁ v₂ ha hv
          subst ha; have : v₁ = v₂ := funext hv; subst this; rfl
        refine htuple _ _ _ _ _ _ hdeg fun j => ?_
        simp only [j.isLt, ↓reduceIte]
        have hgoal : ∀ (m₀ : ℕ) (hm : m₀ = 0) (u : (P.obj m₀).carrier),
            castObj P hm (projP.f m₀ u) = (show k from hP.aug.toFun (castObj P hm u)) • hP.sec (1 : k) := by
          intro m₀ hm u; subst hm
          let r : k := hP.aug.toFun u
          let oneM : (TrivialGMod k (HSub H)).carrier := (1 : k)
          change hP.sec r = r • hP.sec oneM
          symm
          rw [← hP.sec_smul r oneM]
          congr 1; change r * 1 = r; exact mul_one r
        exact hgoal (t.deg j) (hzero j) (t.vec j)
      rw [hLHS, hstep d (le_refl d)]
      congr 1
      have hfm : ((List.finRange d).filterMap fun j : Fin d => if j.val < d then some (c j) else none) =
          (List.finRange d).map c := by
        have haux : ∀ (l : List (Fin d)),
            (l.filterMap fun j : Fin d => if j.val < d then some (c j) else none) = l.map c := by
          intro l; induction l with | nil => rfl | cons j js ih => simp only [List.filterMap_cons, List.map_cons, j.isLt, ↓reduceIte, ih]
        exact haux (List.finRange d)
      rw [hfm]; rfl
    · intro u v hu hv; rw [tensorIndKMap_add, tensorIndAug_add, add_smul, hu, hv]
    · intro r u hu; rw [tensorIndKMap_smul, tensorIndAug_smul, mul_smul, hu]
  have hproj_succ : ∀ m (x : TensorIndObj P d (m + 1)), tensorIndKMap (d := d) projP (m + 1) x = 0 := by
    intro m x
    refine tensorInd_ind (P := fun x => tensorIndKMap (d := d) projP (m + 1) x = 0) ?_ ?_ ?_ ?_ x
    · unfold tensorIndKMap; exact tensorLift_zero _ _ _
    · intro t
      have hex : ∃ i : Fin d, ∃ n : ℕ, t.deg i = n + 1 := by
        have haux : ∀ (l : List (Fin d)), (l.map t.deg).sum = m + 1 → ∃ i ∈ l, ∃ n, t.deg i = n + 1 := by
          intro l hs; induction l with
          | nil => simp at hs
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons] at hs
            cases hx : t.deg x with
            | zero =>
              rw [hx, zero_add] at hs
              rcases ih hs with ⟨i, hi, n, hn⟩
              exact ⟨i, List.mem_cons_of_mem _ hi, n, hn⟩
            | succ n => exact ⟨x, List.mem_cons_self, n, hx⟩
        rcases haux (List.finRange d) t.sum_eq with ⟨i, _, n, hn⟩
        exact ⟨i, n, hn⟩
      rcases hex with ⟨i, n, hi⟩
      change tensorPure ⟨t.deg, t.sum_eq, fun j => projP.f (t.deg j) (t.vec j)⟩ = 0
      have hzero_i : projP.f (t.deg i) (t.vec i) = 0 := by
        have hgoal : ∀ (m₀ : ℕ) (hm : m₀ = n + 1) (u : (P.obj m₀).carrier), projP.f m₀ u = 0 := by
          intro m₀ hm u; subst hm; rfl
        exact hgoal (t.deg i) hi (t.vec i)
      have hupd : (fun j => projP.f (t.deg j) (t.vec j)) =
          depUpdate (M := fun s => (P.obj s).carrier) (fun j => projP.f (t.deg j) (t.vec j)) i 0 := by
        funext j; by_cases hj : j = i
        · subst hj; simp [depUpdate, hzero_i]
        · simp [depUpdate, hj]
      rw [hupd]; exact tensorPure_zero t.deg t.sum_eq _ i
    · intro u v hu hv; rw [tensorIndKMap_add, hu, hv, add_zero]
    · intro r u hu; rw [tensorIndKMap_smul, hu, smul_zero]
  refine ⟨fun c => ⟨c • base0, by rw [tensorIndAug_smul, haug_base0, mul_one]⟩, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have h1 := tensorIndKHomotopy_zero (d := d) hContr x
      rw [hproj0, hx, zero_smul, tensorIndKMap_id, zero_sub] at h1
      refine ⟨-tensorIndKHomotopy (d := d) hContr 0 x, ?_⟩
      have hneg : tensorIndDiff P 0 (-tensorIndKHomotopy (d := d) hContr 0 x) =
          -tensorIndDiff P 0 (tensorIndKHomotopy (d := d) hContr 0 x) := by
        have := tensorIndDiff_smul P 0 (-1 : k) (tensorIndKHomotopy (d := d) hContr 0 x)
        simpa using this
      rw [hneg, ← h1, neg_neg]
    · rintro ⟨y, rfl⟩
      exact tensorIndAug_diff_zero hP.aug (fun z => (hP.exact_zero _).mpr ⟨z, rfl⟩) y
  · intro m x
    constructor
    · intro hx
      have h1 := tensorIndKHomotopy_succ (d := d) hContr m x
      have h0 : tensorIndKHomotopy (d := d) hContr m 0 = 0 := tensorLift_zero _ _ _
      rw [hproj_succ, tensorIndKMap_id, hx, h0, add_zero, zero_sub] at h1
      refine ⟨-tensorIndKHomotopy (d := d) hContr (m + 1) x, ?_⟩
      have hneg : tensorIndDiff P (m + 1) (-tensorIndKHomotopy (d := d) hContr (m + 1) x) =
          -tensorIndDiff P (m + 1) (tensorIndKHomotopy (d := d) hContr (m + 1) x) := by
        have := tensorIndDiff_smul P (m + 1) (-1 : k) (tensorIndKHomotopy (d := d) hContr (m + 1) x)
        simpa using this
      rw [hneg, ← h1, neg_neg]
    · rintro ⟨y, rfl⟩
      exact tensorIndDiff_sq P m y

/-! ### Section 6: Part 3 — Derived-Category Evens Norm & Well-Definedness -/

private def tensorIndGMod {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    (T : Transversal H d) (C : GChainComplex k (HSub H)) (m : ℕ) : GMod k G where
  carrier := TensorIndObj C d m
  addCommGroup := inferInstance
  module := inferInstance
  act := tensorIndAct T C m
  act_one := tensorIndAct_one T C m
  act_mul := tensorIndAct_mul T C m
  act_add := tensorIndAct_add T C m
  act_smul := tensorIndAct_smul T C m

private def tensorIndGChain {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    (T : Transversal H d) (C : GChainComplex k (HSub H)) : GChainComplex k G where
  obj := tensorIndGMod T C
  d m :=
    { toFun := tensorIndDiff C m
      map_add := tensorIndDiff_add C m
      map_smul := tensorIndDiff_smul C m
      map_act := fun g x => tensorIndDiff_act T C m g x }
  d_sq := tensorIndDiff_sq C

private theorem list_prod_perm_eq {k : Type} [CommRing k] {d : ℕ}
    (f : Fin d → Fin d) (hbij : Function.Bijective f) (F : Fin d → k) :
    ((List.finRange d).map fun i => F (f i)).prod = ((List.finRange d).map F).prod := by
  have hperm : ((List.finRange d).map f).Perm (List.finRange d) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange d).map hbij.1)
      (List.nodup_finRange d)).mpr fun x => ?_
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact hbij.2 x
  change ((List.finRange d).map (F ∘ f)).prod = ((List.finRange d).map F).prod
  rw [← List.map_map]
  exact (hperm.map F).prod_eq

private theorem list_prod_pow {R : Type} [CommRing R] {α : Type} (l : List α) (F : α → R) (n : ℕ) :
    (l.map fun x => (F x) ^ n).prod = ((l.map F).prod) ^ n := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.prod_cons, ih, mul_pow]

private theorem koszulSign_const {d : ℕ} (σ : Fin d → Fin d) (n : ℕ) :
    koszulSign σ (fun _ => n) = (permSign σ) ^ n := by
  unfold permSign koszulSign
  rw [← list_prod_pow]
  congr 1; refine List.map_congr_left fun i _ => ?_
  rw [← list_prod_pow]
  congr 1; refine List.map_congr_left fun j _ => ?_
  by_cases h : i.val < j.val ∧ (σ j).val < (σ i).val
  · simp only [h]
    have hpar : (n * n) % 2 = n % 2 := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have : (2 * m) * (2 * m) = 2 * (2 * m * m) := by ring
        omega
      · have : (2 * m + 1) * (2 * m + 1) = 2 * (2 * m * m + 2 * m) + 1 := by ring
        omega
    unfold degSign
    rw [hpar]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have h0 : (2 * m) % 2 = 0 := by omega
      simp only [h0, ↓reduceIte]
      rw [pow_mul]
      norm_num
    · have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
      simp only [h1, ↓reduceIte]
      rw [pow_succ, pow_mul]
      norm_num
  · simp only [h, ↓reduceIte, one_pow]

private theorem koszulSign_zero {d : ℕ} (σ : Fin d → Fin d) :
    koszulSign σ (fun _ => 0) = 1 := by
  rw [koszulSign_const, pow_zero]

private theorem tensorIndAug_act {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} (T : Transversal H d) (P : GChainComplex k (HSub H))
    (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))) (g : G) (x : TensorIndObj P d 0) :
    tensorIndAug (d := d) aug (tensorIndAct T P 0 g x) = tensorIndAug (d := d) aug x := by
  refine tensorInd_ind (P := fun x =>
    tensorIndAug (d := d) aug (tensorIndAct T P 0 g x) = tensorIndAug (d := d) aug x) ?_ ?_ ?_ ?_ x
  · rw [tensorIndAct, tensorLift_zero, tensorIndAug, tensorLift_zero]
  · intro t
    have hzero : ∀ i : Fin d, t.deg i = 0 := by
      intro i
      have haux : ∀ (l : List (Fin d)), (l.map t.deg).sum = 0 → ∀ j ∈ l, t.deg j = 0 := by
        intro l hs j hj; induction l with
        | nil => cases hj
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons] at hs
          rcases List.mem_cons.mp hj with rfl | hxs
          · omega
          · exact ih (by omega) hxs
      exact haux (List.finRange d) t.sum_eq i (List.mem_finRange i)
    have hks : koszulSign (T.perm g) t.deg = 1 := by
      rw [show t.deg = fun _ => 0 from funext hzero]
      exact koszulSign_zero _
    change tensorIndAug aug (((koszulSign (T.perm g) t.deg : ℤ) : k) • tensorPure _) = _
    rw [tensorIndAug_smul, hks, Int.cast_one, one_mul]
    have hcast_act : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (a : HSub H) (u : (P.obj n₁).carrier),
        castObj P h ((P.obj n₁).act a u) = (P.obj n₂).act a (castObj P h u) := by
      intro n₁ n₂ h a u; subst h; rfl
    change ((List.finRange d).map fun i =>
        show k from aug.toFun (castObj P (hzero (T.perm g⁻¹ i)) ((P.obj (t.deg (T.perm g⁻¹ i))).act (T.sub g (T.perm g⁻¹ i)) (t.vec (T.perm g⁻¹ i))))).prod =
      ((List.finRange d).map fun i => show k from aug.toFun (castObj P (hzero i) (t.vec i))).prod
    have h1 : ((List.finRange d).map fun i =>
        show k from aug.toFun (castObj P (hzero (T.perm g⁻¹ i)) ((P.obj (t.deg (T.perm g⁻¹ i))).act (T.sub g (T.perm g⁻¹ i)) (t.vec (T.perm g⁻¹ i))))).prod =
        ((List.finRange d).map fun i =>
          show k from aug.toFun (castObj P (hzero (T.perm g⁻¹ i)) (t.vec (T.perm g⁻¹ i)))).prod := by
      congr 1; refine List.map_congr_left fun i _ => ?_
      rw [hcast_act]
      exact aug.map_act _ _
    rw [h1]
    exact list_prod_perm_eq (T.perm g⁻¹) (trans_perm_bijective T g⁻¹)
      (fun i => show k from aug.toFun (castObj P (hzero i) (t.vec i)))
  · intro u v hu hv
    rw [tensorIndAct_add, tensorIndAug_add, tensorIndAug_add, hu, hv]
  · intro r u hu
    rw [tensorIndAct_smul, tensorIndAug_smul, tensorIndAug_smul, hu]

private def tensorIndAugGMap {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d : ℕ} (T : Transversal H d) (P : GChainComplex k (HSub H))
    (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))) :
    GLinearMap ((tensorIndGChain T P).obj 0) (TrivialGMod k G) where
  toFun := tensorIndAug (d := d) aug
  map_add := tensorIndAug_add aug
  map_smul := tensorIndAug_smul aug
  map_act := tensorIndAug_act T P aug

private def imGMod {k : Type} [CommRing k] {G : Type} [Group G] {A B : GMod k G}
    (d : GLinearMap A B) : GMod k G :=
  let T := { b : B.carrier // ∃ a : A.carrier, d.toFun a = b }
  letI : Zero T := ⟨⟨0, ⟨0, gLinearMap_map_zero d⟩⟩⟩
  letI : Add T := ⟨fun x y => ⟨x.1 + y.1, by
    rcases x.2 with ⟨a₁, ha₁⟩; rcases y.2 with ⟨a₂, ha₂⟩
    exact ⟨a₁ + a₂, by rw [d.map_add, ha₁, ha₂]⟩⟩⟩
  letI : Neg T := ⟨fun x => ⟨-x.1, by
    rcases x.2 with ⟨a, ha⟩
    refine ⟨(-1 : k) • a, ?_⟩
    rw [d.map_smul, ha, neg_one_smul]⟩⟩
  letI instACG : AddCommGroup T :=
    { add_assoc := fun x y z => Subtype.ext (add_assoc x.1 y.1 z.1)
      zero_add := fun x => Subtype.ext (zero_add x.1)
      add_zero := fun x => Subtype.ext (add_zero x.1)
      add_comm := fun x y => Subtype.ext (add_comm x.1 y.1)
      neg_add_cancel := fun x => Subtype.ext (neg_add_cancel x.1)
      nsmul := nsmulRec
      zsmul := zsmulRec }
  letI instMod : Module k T :=
    { smul := fun r x => ⟨r • x.1, by
        rcases x.2 with ⟨a, ha⟩
        exact ⟨r • a, by rw [d.map_smul, ha]⟩⟩
      one_smul := fun x => Subtype.ext (one_smul k x.1)
      mul_smul := fun r s x => Subtype.ext (mul_smul r s x.1)
      smul_zero := fun r => Subtype.ext (smul_zero r)
      smul_add := fun r x y => Subtype.ext (smul_add r x.1 y.1)
      add_smul := fun r s x => Subtype.ext (add_smul r s x.1)
      zero_smul := fun x => Subtype.ext (zero_smul k x.1) }
  { carrier := T
    addCommGroup := instACG
    module := instMod
    act := fun g x => ⟨B.act g x.1, by
      rcases x.2 with ⟨a, ha⟩
      exact ⟨A.act g a, by rw [d.map_act, ha]⟩⟩
    act_one := fun x => Subtype.ext (B.act_one x.1)
    act_mul := fun g₁ g₂ x => Subtype.ext (B.act_mul g₁ g₂ x.1)
    act_add := fun g x y => Subtype.ext (B.act_add g x.1 y.1)
    act_smul := fun g r x => Subtype.ext (B.act_smul g r x.1) }

private theorem proj_lift_into_im {k : Type} [CommRing k] {G : Type} [Group G]
    {P A B : GMod k G} (hP : IsGProj P) (d : GLinearMap A B) (f : GLinearMap P B)
    (him : ∀ x, ∃ a, d.toFun a = f.toFun x) :
    ∃ g : GLinearMap P A, ∀ x, d.toFun (g.toFun x) = f.toFun x := by
  let π : GLinearMap A (imGMod d) :=
    { toFun := fun a => ⟨d.toFun a, ⟨a, rfl⟩⟩
      map_add := fun x y => Subtype.ext (d.map_add x y)
      map_smul := fun r x => Subtype.ext (d.map_smul r x)
      map_act := fun g x => Subtype.ext (d.map_act g x) }
  have hπ_surj : Function.Surjective π.toFun := fun ⟨b, a, ha⟩ => ⟨a, Subtype.ext ha⟩
  let f' : GLinearMap P (imGMod d) :=
    { toFun := fun x => ⟨f.toFun x, him x⟩
      map_add := fun x y => Subtype.ext (f.map_add x y)
      map_smul := fun r x => Subtype.ext (f.map_smul r x)
      map_act := fun g x => Subtype.ext (f.map_act g x) }
  rcases hP A (imGMod d) π hπ_surj f' with ⟨g, hg⟩
  exact ⟨g, fun x => congrArg Subtype.val (hg x)⟩

private theorem proj_comparison_exists {k : Type} [CommRing k] {G : Type} [Group G]
    {Q E : GChainComplex k G} {M : GMod k G}
    (hQ : IsProjRes Q M) (augE : GLinearMap (E.obj 0) M)
    (haugE_surj : Function.Surjective augE.toFun)
    (hE_zero : ∀ x, augE.toFun x = 0 → ∃ y, (E.d 0).toFun y = x)
    (hE_succ : ∀ n x, (E.d n).toFun x = 0 → ∃ y, (E.d (n + 1)).toFun y = x) :
    ∃ Φ : GChainMap Q E, ∀ x, augE.toFun ((Φ.f 0).toFun x) = hQ.aug.toFun x := by
  have h0_ex : ∃ f0 : GLinearMap (Q.obj 0) (E.obj 0),
      ∀ x, augE.toFun (f0.toFun x) = hQ.aug.toFun x :=
    hQ.proj 0 (E.obj 0) M augE haugE_surj hQ.aug
  let f0 : GLinearMap (Q.obj 0) (E.obj 0) := Classical.choose h0_ex
  have hf0 : ∀ x, augE.toFun (f0.toFun x) = hQ.aug.toFun x := Classical.choose_spec h0_ex
  have h1_ex : ∃ f1 : GLinearMap (Q.obj 1) (E.obj 1),
      ∀ x, (E.d 0).toFun (f1.toFun x) = f0.toFun ((Q.d 0).toFun x) := by
    refine proj_lift_into_im (hQ.proj 1) (E.d 0) (f0.comp (Q.d 0)) fun x => ?_
    refine hE_zero _ ?_
    change augE.toFun (f0.toFun ((Q.d 0).toFun x)) = 0
    rw [hf0]
    exact (hQ.exact_zero _).mpr ⟨x, rfl⟩
  let f1 : GLinearMap (Q.obj 1) (E.obj 1) := Classical.choose h1_ex
  have hf1 : ∀ x, (E.d 0).toFun (f1.toFun x) = f0.toFun ((Q.d 0).toFun x) := Classical.choose_spec h1_ex
  let Step (n : ℕ) := { p : GLinearMap (Q.obj n) (E.obj n) × GLinearMap (Q.obj (n + 1)) (E.obj (n + 1)) //
    ∀ x, (E.d n).toFun (p.2.toFun x) = p.1.toFun ((Q.d n).toFun x) }
  let build : ∀ n : ℕ, Step n :=
    Nat.rec (motive := Step)
      ⟨(f0, f1), hf1⟩
      (fun n prev =>
        have hnext : ∃ g : GLinearMap (Q.obj (n + 2)) (E.obj (n + 2)),
            ∀ x, (E.d (n + 1)).toFun (g.toFun x) = prev.1.2.toFun ((Q.d (n + 1)).toFun x) := by
          refine proj_lift_into_im (hQ.proj (n + 2)) (E.d (n + 1)) (prev.1.2.comp (Q.d (n + 1))) fun x => ?_
          refine hE_succ n _ ?_
          change (E.d n).toFun (prev.1.2.toFun ((Q.d (n + 1)).toFun x)) = 0
          rw [prev.2, Q.d_sq, gLinearMap_map_zero]
        ⟨(prev.1.2, Classical.choose hnext), Classical.choose_spec hnext⟩)
  refine ⟨{ f := fun n => (build n).1.1, comm := fun n x => (build n).2 x }, hf0⟩

private theorem proj_comparison_homotopy {k : Type} [CommRing k] {G : Type} [Group G]
    {Q E : GChainComplex k G} {M : GMod k G}
    (hQ : ∀ n, IsGProj (Q.obj n)) (augE : GLinearMap (E.obj 0) M)
    (hE_zero : ∀ x, augE.toFun x = 0 → ∃ y, (E.d 0).toFun y = x)
    (hE_succ : ∀ n x, (E.d n).toFun x = 0 → ∃ y, (E.d (n + 1)).toFun y = x)
    (Φ₁ Φ₂ : GChainMap Q E)
    (haug : ∀ x, augE.toFun ((Φ₁.f 0).toFun x) = augE.toFun ((Φ₂.f 0).toFun x)) :
    ∃ s : ∀ n : ℕ, GLinearMap (Q.obj n) (E.obj (n + 1)),
      (∀ x, (Φ₁.f 0).toFun x - (Φ₂.f 0).toFun x = (E.d 0).toFun ((s 0).toFun x)) ∧
      (∀ n x, (Φ₁.f (n + 1)).toFun x - (Φ₂.f (n + 1)).toFun x =
        (E.d (n + 1)).toFun ((s (n + 1)).toFun x) + (s n).toFun ((Q.d n).toFun x)) := by
  have hs0_ex : ∃ s0 : GLinearMap (Q.obj 0) (E.obj 1),
      ∀ x, (E.d 0).toFun (s0.toFun x) = (Φ₁.f 0).toFun x - (Φ₂.f 0).toFun x := by
    have h1 := proj_lift_into_im (hQ 0) (E.d 0) ((Φ₁.f 0).sub (Φ₂.f 0)) fun x => by
      refine hE_zero _ ?_
      change augE.toFun ((Φ₁.f 0).toFun x + -((Φ₂.f 0).toFun x)) = 0
      have hneg : augE.toFun (-((Φ₂.f 0).toFun x)) = -augE.toFun ((Φ₂.f 0).toFun x) := by
        have := augE.map_smul (-1 : k) ((Φ₂.f 0).toFun x)
        simpa using this
      rw [augE.map_add, hneg, haug x, add_neg_cancel]
    rcases h1 with ⟨s0, hs0⟩
    exact ⟨s0, fun x => by rw [hs0 x]; exact (sub_eq_add_neg _ _).symm⟩
  let Pair (n : ℕ) :=
    match n with
    | 0 => { s0 : GLinearMap (Q.obj 0) (E.obj 1) //
        ∀ x, (E.d 0).toFun (s0.toFun x) = (Φ₁.f 0).toFun x - (Φ₂.f 0).toFun x }
    | m + 1 => { p : GLinearMap (Q.obj m) (E.obj (m + 1)) × GLinearMap (Q.obj (m + 1)) (E.obj (m + 2)) //
        (∀ x, (E.d (m + 1)).toFun (p.2.toFun x) =
          (Φ₁.f (m + 1)).toFun x - (Φ₂.f (m + 1)).toFun x - p.1.toFun ((Q.d m).toFun x)) ∧
        (∀ x, (E.d m).toFun (p.1.toFun ((Q.d m).toFun x)) =
          (Φ₁.f m).toFun ((Q.d m).toFun x) - (Φ₂.f m).toFun ((Q.d m).toFun x)) }
  let getS : ∀ n, Pair n → GLinearMap (Q.obj n) (E.obj (n + 1))
    | 0, p => p.1
    | _ + 1, p => p.1.2
  let build : ∀ n : ℕ, Pair n :=
    Nat.rec (motive := Pair)
      ⟨Classical.choose hs0_ex, Classical.choose_spec hs0_ex⟩
      (fun m prev =>
        let sPrev : GLinearMap (Q.obj m) (E.obj (m + 1)) := getS m prev
        have hsPrev_eq : ∀ x, (E.d m).toFun (sPrev.toFun ((Q.d m).toFun x)) =
            (Φ₁.f m).toFun ((Q.d m).toFun x) - (Φ₂.f m).toFun ((Q.d m).toFun x) := by
          intro x
          cases m with
          | zero => exact prev.2 ((Q.d 0).toFun x)
          | succ m' =>
            have h1 := prev.2.1 ((Q.d (m' + 1)).toFun x)
            rw [Q.d_sq, gLinearMap_map_zero, sub_zero] at h1
            exact h1
        let rhs : GLinearMap (Q.obj (m + 1)) (E.obj (m + 1)) :=
          ((Φ₁.f (m + 1)).sub (Φ₂.f (m + 1))).sub (sPrev.comp (Q.d m))
        have hnext : ∃ s : GLinearMap (Q.obj (m + 1)) (E.obj (m + 2)),
            ∀ x, (E.d (m + 1)).toFun (s.toFun x) = rhs.toFun x := by
          refine proj_lift_into_im (hQ (m + 1)) (E.d (m + 1)) rhs fun x => ?_
          refine hE_succ m _ ?_
          have hneg_d : ∀ u : (E.obj (m + 1)).carrier, (E.d m).toFun (-u) = -(E.d m).toFun u := fun u => by
            have := (E.d m).map_smul (-1 : k) u; simpa using this
          change (E.d m).toFun (((Φ₁.f (m + 1)).toFun x + -(Φ₂.f (m + 1)).toFun x) +
            -(sPrev.toFun ((Q.d m).toFun x))) = 0
          rw [(E.d m).map_add, (E.d m).map_add, hneg_d, hneg_d, Φ₁.comm, Φ₂.comm, hsPrev_eq x]
          abel
        ⟨(sPrev, Classical.choose hnext),
          fun x => by
            rw [Classical.choose_spec hnext x]
            change ((Φ₁.f (m + 1)).toFun x + -(Φ₂.f (m + 1)).toFun x) + -(sPrev.toFun ((Q.d m).toFun x)) = _
            abel,
          hsPrev_eq⟩)
  refine ⟨fun n => getS n (build n), fun x => ((build 0).2 x).symm, fun n x => ?_⟩
  have h := (build (n + 1)).2.1 x
  change (E.d (n + 1)).toFun ((getS (n + 1) (build (n + 1))).toFun x) =
    (Φ₁.f (n + 1)).toFun x - (Φ₂.f (n + 1)).toFun x - (getS n (build n)).toFun ((Q.d n).toFun x) at h
  rw [h]; abel

private theorem cocycleTensorPow_add {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d n : ℕ} {P : GChainComplex k (HSub H)}
    (α : GLinearMap (P.obj n) (TrivialGMod k (HSub H))) (x y : TensorIndObj P d (n * d)) :
    cocycleTensorPow α (x + y) = cocycleTensorPow α x + cocycleTensorPow α y := by
  unfold cocycleTensorPow; exact tensorLift_add _ _ _ x y

private theorem cocycleTensorPow_smul {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d n : ℕ} {P : GChainComplex k (HSub H)}
    (α : GLinearMap (P.obj n) (TrivialGMod k (HSub H))) (r : k) (x : TensorIndObj P d (n * d)) :
    cocycleTensorPow α (r • x) = r * cocycleTensorPow α x := by
  unfold cocycleTensorPow; exact tensorLift_smul _ _ _ r x

private theorem cocycleTensorPow_act {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d n : ℕ} (T : Transversal H d) {P : GChainComplex k (HSub H)}
    (α : GLinearMap (P.obj n) (TrivialGMod k (HSub H))) (g : G) (x : TensorIndObj P d (n * d)) :
    cocycleTensorPow α (tensorIndAct T P (n * d) g x) =
      (DetSignGMod T n).act g (cocycleTensorPow (k := k) α x) := by
  change cocycleTensorPow α (tensorIndAct T P (n * d) g x) =
    ((permSign (T.perm g) ^ n : ℤ) : k) * cocycleTensorPow α x
  refine tensorInd_ind (P := fun x =>
    cocycleTensorPow α (tensorIndAct T P (n * d) g x) =
      ((permSign (T.perm g) ^ n : ℤ) : k) * cocycleTensorPow α x) ?_ ?_ ?_ ?_ x
  · rw [tensorIndAct, tensorLift_zero, cocycleTensorPow, tensorLift_zero, mul_zero]
  · intro t
    change cocycleTensorPow α (((koszulSign (T.perm g) t.deg : ℤ) : k) • tensorPure _) =
      ((permSign (T.perm g) ^ n : ℤ) : k) * cocycleTensorPow α (tensorPure t)
    rw [cocycleTensorPow_smul]
    by_cases hconst : ∀ i : Fin d, t.deg i = n
    · have hconst' : ∀ i : Fin d, t.deg (T.perm g⁻¹ i) = n := fun i => hconst (T.perm g⁻¹ i)
      have hks : koszulSign (T.perm g) t.deg = (permSign (T.perm g)) ^ n := by
        rw [show t.deg = fun _ => n from funext hconst]
        exact koszulSign_const _ n
      rw [hks]
      congr 1
      have hcast_act : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (a : HSub H) (u : (P.obj n₁).carrier),
          castObj P h ((P.obj n₁).act a u) = (P.obj n₂).act a (castObj P h u) := by
        intro n₁ n₂ h a u; subst h; rfl
      change (if h : ∀ i : Fin d, t.deg (T.perm g⁻¹ i) = n then
          ((List.finRange d).map fun i => show k from α.toFun (castObj P (h i)
            ((P.obj (t.deg (T.perm g⁻¹ i))).act (T.sub g (T.perm g⁻¹ i)) (t.vec (T.perm g⁻¹ i))))).prod
        else 0) =
        (if h : ∀ i : Fin d, t.deg i = n then
          ((List.finRange d).map fun i => show k from α.toFun (castObj P (h i) (t.vec i))).prod
        else 0)
      rw [dif_pos hconst', dif_pos hconst]
      have h1 : ((List.finRange d).map fun i => show k from α.toFun (castObj P (hconst' i)
          ((P.obj (t.deg (T.perm g⁻¹ i))).act (T.sub g (T.perm g⁻¹ i)) (t.vec (T.perm g⁻¹ i))))).prod =
          ((List.finRange d).map fun i => show k from α.toFun (castObj P (hconst (T.perm g⁻¹ i)) (t.vec (T.perm g⁻¹ i)))).prod := by
        congr 1; refine List.map_congr_left fun i _ => ?_
        rw [hcast_act]
        exact α.map_act _ _
      rw [h1]
      exact list_prod_perm_eq (T.perm g⁻¹) (trans_perm_bijective T g⁻¹)
        (fun i => show k from α.toFun (castObj P (hconst i) (t.vec i)))
    · have hnot' : ¬ (∀ i : Fin d, t.deg (T.perm g⁻¹ i) = n) := by
        intro h'; apply hconst; intro i
        have := h' (T.perm g i)
        rw [trans_perm_inv_left] at this
        exact this
      change _ * (if h : ∀ i : Fin d, t.deg (T.perm g⁻¹ i) = n then _ else 0) =
        _ * (if h : ∀ i : Fin d, t.deg i = n then _ else 0)
      rw [dif_neg hnot', dif_neg hconst, mul_zero, mul_zero]
  · intro u v hu hv
    rw [tensorIndAct_add, cocycleTensorPow_add, cocycleTensorPow_add, hu, hv, mul_add]
  · intro r u hu
    rw [tensorIndAct_smul, cocycleTensorPow_smul, cocycleTensorPow_smul, hu]; ring

private theorem cocycleTensorPow_diff_zero {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d n : ℕ} {P : GChainComplex k (HSub H)}
    (α : Cocycle P (TrivialGMod k (HSub H)) n) (y : TensorIndObj P d (n * d + 1)) :
    cocycleTensorPow α.map (tensorIndDiff P (n * d) y) = 0 := by
  refine tensorInd_ind (P := fun y => cocycleTensorPow α.map (tensorIndDiff P (n * d) y) = 0)
    ?_ ?_ ?_ ?_ y
  · rw [tensorIndDiff, tensorLift_zero, cocycleTensorPow, tensorLift_zero]
  · intro t
    change cocycleTensorPow α.map (((List.finRange d).map _).sum) = 0
    rw [cocycleTensorPow, tensorLift_list_sum]
    rw [List.map_congr_left (g := fun _ => (0 : k)) (fun r _ => by
      dsimp only
      split
      · exact tensorLift_zero _ _ _
      · next p hp =>
        rw [tensorLift_smul]
        by_cases hconst : ∀ i : Fin d, (if i = r then p else t.deg i) = n
        · have hpn : p = n := by simpa using hconst r
          subst p
          have hmem_zero : ∀ (l : List (Fin d)) (F : Fin d → k), r ∈ l → F r = 0 → (l.map F).prod = 0 := by
            intro l F hm hFr; induction l with
            | nil => cases hm
            | cons x xs ih =>
              simp only [List.map_cons, List.prod_cons]
              rcases List.mem_cons.mp hm with rfl | hxs
              · rw [hFr, zero_mul]
              · rw [ih hxs, mul_zero]
          change _ * (if h : ∀ i : Fin d, (if i = r then n else t.deg i) = n then _ else 0) = 0
          rw [dif_pos hconst]
          refine mul_eq_zero_of_right _ (hmem_zero (List.finRange d) _ (List.mem_finRange r) ?_)
          dsimp only
          simp only [↓reduceDIte, castObj_trans, castObj_refl]
          exact α.is_cocycle _
        · change _ * (if h : ∀ i : Fin d, (if i = r then p else t.deg i) = n then _ else 0) = 0
          rw [dif_neg hconst, mul_zero]), list_sum_zero]
  · intro u v hu hv; rw [tensorIndDiff_add, cocycleTensorPow_add, hu, hv, add_zero]
  · intro r u hu; rw [tensorIndDiff_smul, cocycleTensorPow_smul, hu, mul_zero]

private def evensNormCocycle {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d n : ℕ} {T : Transversal H d}
    {P : GChainComplex k (HSub H)} {Q : GChainComplex k G}
    {augP : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))}
    {augQ : GLinearMap (Q.obj 0) (TrivialGMod k G)}
    (Φ : ComparisonLift T P Q augP augQ)
    (α : Cocycle P (TrivialGMod k (HSub H)) n) :
    Cocycle Q (DetSignGMod T n) (n * d) where
  map :=
    { toFun := evensNormFun Φ α
      map_add := fun x y => by
        unfold evensNormFun
        rw [Φ.map_add, cocycleTensorPow_add]; rfl
      map_smul := fun r x => by
        unfold evensNormFun
        rw [Φ.map_smul, cocycleTensorPow_smul]; rfl
      map_act := fun g x => by
        change cocycleTensorPow α.map (Φ.toFun (n * d) ((Q.obj (n * d)).act g x)) =
          (DetSignGMod T n).act g (cocycleTensorPow (k := k) α.map (Φ.toFun (n * d) x))
        rw [Φ.map_act]
        exact cocycleTensorPow_act T α.map g (Φ.toFun (n * d) x) }
  is_cocycle := fun x => by
    change cocycleTensorPow α.map (Φ.toFun (n * d) ((Q.d (n * d)).toFun x)) = 0
    rw [← Φ.comm]
    exact cocycleTensorPow_diff_zero α _

private theorem cocycleTensorPow_smul_map {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d n : ℕ} {P : GChainComplex k (HSub H)}
    (α : GLinearMap (P.obj n) (TrivialGMod k (HSub H))) (c : k) (x : TensorIndObj P d (n * d)) :
    cocycleTensorPow (α.smul c) x = (c ^ d) * cocycleTensorPow α x := by
  refine tensorInd_ind (P := fun x =>
    cocycleTensorPow (α.smul c) x = (c ^ d) * cocycleTensorPow α x) ?_ ?_ ?_ ?_ x
  · rw [cocycleTensorPow, tensorLift_zero, cocycleTensorPow, tensorLift_zero, mul_zero]
  · intro t
    change (if h : ∀ i : Fin d, t.deg i = n then
        ((List.finRange d).map fun i => c * (show k from α.toFun (castObj P (h i) (t.vec i)))).prod
      else 0) =
      (c ^ d) * (if h : ∀ i : Fin d, t.deg i = n then
        ((List.finRange d).map fun i => show k from α.toFun (castObj P (h i) (t.vec i))).prod
      else 0)
    by_cases h : ∀ i : Fin d, t.deg i = n
    · rw [dif_pos h, dif_pos h]
      have hmul : ∀ (l : List (Fin d)) (F : Fin d → k),
          (l.map fun i => c * F i).prod = (c ^ l.length) * (l.map F).prod := by
        intro l F; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ih]; ring
      rw [hmul (List.finRange d) (fun i => show k from α.toFun (castObj P (h i) (t.vec i))),
        List.length_finRange]
    · rw [dif_neg h, dif_neg h, mul_zero]
  · intro u v hu hv
    rw [cocycleTensorPow_add, cocycleTensorPow_add, hu, hv, mul_add]
  · intro r u hu
    rw [cocycleTensorPow_smul, cocycleTensorPow_smul, hu]; ring

private theorem cocycleTensorPow_comp_tensorIndMap {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d n : ℕ} {P P' : GChainComplex k (HSub H)}
    (ψ : GChainMap P P') (α' : GLinearMap (P'.obj n) (TrivialGMod k (HSub H)))
    (x : TensorIndObj P d (n * d)) :
    cocycleTensorPow (α'.comp (ψ.f n)) x = cocycleTensorPow α' (tensorIndMap (d := d) ψ (n * d) x) := by
  refine tensorInd_ind (P := fun x =>
    cocycleTensorPow (α'.comp (ψ.f n)) x = cocycleTensorPow α' (tensorIndMap (d := d) ψ (n * d) x))
    ?_ ?_ ?_ ?_ x
  · rw [tensorIndMap, tensorLift_zero, cocycleTensorPow, tensorLift_zero, cocycleTensorPow, tensorLift_zero]
  · intro t
    change (if h : ∀ i : Fin d, t.deg i = n then
        ((List.finRange d).map fun i => show k from α'.toFun ((ψ.f n).toFun (castObj P (h i) (t.vec i)))).prod
      else 0) =
      (if h : ∀ i : Fin d, t.deg i = n then
        ((List.finRange d).map fun i => show k from α'.toFun (castObj P' (h i) ((ψ.f (t.deg i)).toFun (t.vec i)))).prod
      else 0)
    by_cases h : ∀ i : Fin d, t.deg i = n
    · rw [dif_pos h, dif_pos h]
      congr 1; refine List.map_congr_left fun i _ => ?_
      have hcast_ψ : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (u : (P.obj n₁).carrier),
          (ψ.f n₂).toFun (castObj P e u) = castObj P' e ((ψ.f n₁).toFun u) := by
        intro n₁ n₂ e u; subst e; rfl
      rw [hcast_ψ]
    · rw [dif_neg h, dif_neg h]
  · intro u v hu hv
    rw [cocycleTensorPow_add, tensorIndMap_add, cocycleTensorPow_add, hu, hv]
  · intro r u hu
    rw [cocycleTensorPow_smul, tensorIndMap_smul, cocycleTensorPow_smul, hu]

private theorem evensNorm_indep_lift {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d n : ℕ} {T : Transversal H d}
    {P : GChainComplex k (HSub H)} (hP : IsKSplitProjRes P (TrivialGMod k (HSub H)))
    {Q : GChainComplex k G} (hQ : IsProjRes Q (TrivialGMod k G))
    (Φ₁ Φ₂ : ComparisonLift T P Q hP.aug hQ.aug)
    (α : Cocycle P (TrivialGMod k (HSub H)) n)
    (norm1 norm2 : Cocycle Q (DetSignGMod T n) (n * d))
    (h1 : ∀ x, norm1.map.toFun x = evensNormFun Φ₁ α x)
    (h2 : ∀ x, norm2.map.toFun x = evensNormFun Φ₂ α x) :
    CohomRel norm1 norm2 := by
  let E := tensorIndGChain T P
  let augE := tensorIndAugGMap T P hP.aug
  have hex := part2_exact (d := d) P hP
  let F₁ : GChainMap Q E :=
    { f := fun m => { toFun := Φ₁.toFun m, map_add := Φ₁.map_add m, map_smul := Φ₁.map_smul m, map_act := Φ₁.map_act m }
      comm := Φ₁.comm }
  let F₂ : GChainMap Q E :=
    { f := fun m => { toFun := Φ₂.toFun m, map_add := Φ₂.map_add m, map_smul := Φ₂.map_smul m, map_act := Φ₂.map_act m }
      comm := Φ₂.comm }
  rcases proj_comparison_homotopy hQ.proj augE
    (fun x hx => (hex.2.1 x).mp hx) (fun m x hx => (hex.2.2 m x).mp hx)
    F₁ F₂ (fun x => by change tensorIndAug hP.aug (Φ₁.toFun 0 x) = tensorIndAug hP.aug (Φ₂.toFun 0 x)
                       rw [Φ₁.lifts_aug, Φ₂.lifts_aug]) with ⟨s, hs0, hss⟩
  have hsub : ∀ x, (norm1.map.sub norm2.map).toFun x =
      cocycleTensorPow α.map (Φ₁.toFun (n * d) x - Φ₂.toFun (n * d) x) := by
    intro x
    change norm1.map.toFun x + -(norm2.map.toFun x) = _
    rw [h1, h2]
    unfold evensNormFun
    have hneg : cocycleTensorPow α.map (-(Φ₂.toFun (n * d) x)) = -(cocycleTensorPow α.map (Φ₂.toFun (n * d) x)) := by
      have := cocycleTensorPow_smul α.map (-1 : k) (Φ₂.toFun (n * d) x)
      simpa using this
    rw [sub_eq_add_neg, cocycleTensorPow_add, hneg]; rfl
  rcases Nat.eq_zero_or_pos (n * d) with hnd | hpos
  · have hzero_goal : ∀ (r : ℕ) (hr : r = 0) (f : GLinearMap (Q.obj r) (DetSignGMod T n)),
        (∀ x, f.toFun x = 0) → IsCoboundary f := by
      intro r hr f hf; subst hr; exact hf
    refine hzero_goal (n * d) hnd (norm1.map.sub norm2.map) fun x => ?_
    have hx := hsub x
    have hs0' : ∀ (m₀ : ℕ) (hm : m₀ = 0) (u : (Q.obj m₀).carrier),
        cocycleTensorPow (n := n) (d := d) α.map (castObj (tensorIndGChain T P) (by rw [hm, hnd])
          (Φ₁.toFun m₀ u - Φ₂.toFun m₀ u)) = 0 := by
      intro m₀ hm u; subst hm
      have h0 := hs0 u
      change Φ₁.toFun 0 u - Φ₂.toFun 0 u = tensorIndDiff P 0 ((s 0).toFun u) at h0
      have hdz : ∀ (m₁ : ℕ) (hm₁ : n * d = m₁) (y : TensorIndObj P d (m₁ + 1)),
          cocycleTensorPow α.map (castObj (tensorIndGChain T P) hm₁.symm (tensorIndDiff P m₁ y)) = 0 := by
        intro m₁ hm₁ y; subst hm₁; exact cocycleTensorPow_diff_zero α y
      rw [h0]
      exact hdz 0 hnd ((s 0).toFun u)
    have h0 : cocycleTensorPow α.map (Φ₁.toFun (n * d) x - Φ₂.toFun (n * d) x) = 0 := hs0' (n * d) hnd x
    change (norm1.map.sub norm2.map).toFun x = (0 : k)
    rw [hx, h0]
  · rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨m, hnd⟩
    have hbeta : ∃ β : GLinearMap (Q.obj m) (DetSignGMod T n),
        ∀ x : (Q.obj (m + 1)).carrier,
          (norm1.map.sub norm2.map).toFun (castObj Q hnd.symm x) = β.toFun ((Q.d m).toFun x) := by
      let cMap : GLinearMap (E.obj (m + 1)) (DetSignGMod T n) :=
        { toFun := fun u => cocycleTensorPow (k := k) α.map (castObj E hnd.symm u)
          map_add := fun u v => by
            have hca : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (a b : (E.obj n₁).carrier),
                castObj E e (a + b) = castObj E e a + castObj E e b := by
              intro n₁ n₂ e a b; subst e; rfl
            change cocycleTensorPow (k := k) α.map (castObj E hnd.symm (u + v)) =
              cocycleTensorPow (k := k) α.map (castObj E hnd.symm u) + cocycleTensorPow (k := k) α.map (castObj E hnd.symm v)
            rw [hca]; exact cocycleTensorPow_add α.map _ _
          map_smul := fun r u => by
            have hcs : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (r : k) (a : (E.obj n₁).carrier),
                castObj E e (r • a) = r • castObj E e a := by
              intro n₁ n₂ e r a; subst e; rfl
            change cocycleTensorPow (k := k) α.map (castObj E hnd.symm (r • u)) =
              r * cocycleTensorPow (k := k) α.map (castObj E hnd.symm u)
            rw [hcs]; exact cocycleTensorPow_smul α.map r _
          map_act := fun g u => by
            have hcg : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (g : G) (a : (E.obj n₁).carrier),
                castObj E e ((E.obj n₁).act g a) = (E.obj n₂).act g (castObj E e a) := by
              intro n₁ n₂ e g a; subst e; rfl
            change cocycleTensorPow (k := k) α.map (castObj E hnd.symm ((E.obj (m + 1)).act g u)) =
              (DetSignGMod T n).act g (cocycleTensorPow (k := k) α.map (castObj E hnd.symm u))
            rw [hcg]; exact cocycleTensorPow_act T α.map g _ }
      refine ⟨cMap.comp (s m), fun x => ?_⟩
      have hssx : (Φ₁.toFun (m + 1) x - Φ₂.toFun (m + 1) x : (E.obj (m + 1)).carrier) =
          (E.d (m + 1)).toFun ((s (m + 1)).toFun x) + (s m).toFun ((Q.d m).toFun x) := hss m x
      have hcast_Φ : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (u : (Q.obj n₁).carrier),
          Φ₁.toFun n₂ (castObj Q e u) - Φ₂.toFun n₂ (castObj Q e u) =
          castObj E e (Φ₁.toFun n₁ u - Φ₂.toFun n₁ u) := by
        intro n₁ n₂ e u; subst e; rfl
      rw [hsub, hcast_Φ, hssx]
      have hca : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (a b : (E.obj n₁).carrier),
          castObj E e (a + b) = castObj E e a + castObj E e b := by
        intro n₁ n₂ e a b; subst e; rfl
      rw [hca]
      have hdz : ∀ (m₁ : ℕ) (hm₁ : n * d = m₁) (y : (E.obj (m₁ + 1)).carrier),
          cocycleTensorPow α.map (castObj E hm₁.symm ((E.d m₁).toFun y)) = 0 := by
        intro m₁ hm₁ y; subst hm₁; exact cocycleTensorPow_diff_zero α y
      exact (cocycleTensorPow_add α.map _ _).trans (by rw [hdz (m + 1) hnd ((s (m + 1)).toFun x), zero_add]; rfl)
    rcases hbeta with ⟨β, hβ⟩
    have hgoal : ∀ (r : ℕ) (hr : r = m + 1) (f : GLinearMap (Q.obj r) (DetSignGMod T n)),
        (∀ x : (Q.obj (m + 1)).carrier, f.toFun (castObj Q hr.symm x) = β.toFun ((Q.d m).toFun x)) →
        IsCoboundary f := by
      intro r hr f hf; subst hr
      exact ⟨β, fun x => by simpa [castObj_refl] using hf x⟩
    exact hgoal (n * d) hnd (norm1.map.sub norm2.map) hβ

/-! #### Path-Object Construction for Well-Definedness on Cohomology -/

private theorem gLinearMap_ext {k : Type} [CommRing k] {G : Type} [Group G] {A B : GMod k G}
    {f g : GLinearMap A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private theorem gChainMap_ext {k : Type} [CommRing k] {G : Type} [Group G] {A B : GChainComplex k G}
    {f g : GChainMap A B} (h : ∀ r x, (f.f r).toFun x = (g.f r).toFun x) : f = g := by
  cases f; cases g; congr; funext r; exact gLinearMap_ext (h r)

private def ZeroGMod (k : Type) [CommRing k] (G : Type) [Group G] : GMod k G :=
  letI : Zero PUnit := ⟨PUnit.unit⟩
  letI : Add PUnit := ⟨fun _ _ => PUnit.unit⟩
  letI : Neg PUnit := ⟨fun _ => PUnit.unit⟩
  letI instACG : AddCommGroup PUnit :=
    { add_assoc := fun _ _ _ => rfl
      zero_add := fun _ => rfl
      add_zero := fun _ => rfl
      add_comm := fun _ _ => rfl
      neg_add_cancel := fun _ => rfl
      nsmul := fun _ _ => PUnit.unit
      zsmul := fun _ _ => PUnit.unit }
  letI instMod : Module k PUnit :=
    { smul := fun _ _ => PUnit.unit
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
      add_smul := fun _ _ _ => rfl
      zero_smul := fun _ => rfl }
  { carrier := PUnit
    addCommGroup := instACG
    module := instMod
    act := fun _ _ => PUnit.unit
    act_one := fun _ => rfl
    act_mul := fun _ _ _ => rfl
    act_add := fun _ _ _ => rfl
    act_smul := fun _ _ _ => rfl }

private def ProdTrivGMod (k : Type) [CommRing k] (G : Type) [Group G] : GMod k G :=
  letI : Zero (k × k) := ⟨(0, 0)⟩
  letI : Add (k × k) := ⟨fun a b => (a.1 + b.1, a.2 + b.2)⟩
  letI : Neg (k × k) := ⟨fun a => (-a.1, -a.2)⟩
  letI instACG : AddCommGroup (k × k) :=
    { add_assoc := fun a b c => Prod.ext (add_assoc a.1 b.1 c.1) (add_assoc a.2 b.2 c.2)
      zero_add := fun a => Prod.ext (zero_add a.1) (zero_add a.2)
      add_zero := fun a => Prod.ext (add_zero a.1) (add_zero a.2)
      add_comm := fun a b => Prod.ext (add_comm a.1 b.1) (add_comm a.2 b.2)
      neg_add_cancel := fun a => Prod.ext (neg_add_cancel a.1) (neg_add_cancel a.2)
      sub := fun a b => (a.1 - b.1, a.2 - b.2)
      sub_eq_add_neg := fun a b => Prod.ext (sub_eq_add_neg a.1 b.1) (sub_eq_add_neg a.2 b.2)
      nsmul := nsmulRec
      zsmul := zsmulRec }
  letI instMod : Module k (k × k) :=
    { smul := fun r a => (r * a.1, r * a.2)
      one_smul := fun a => Prod.ext (one_mul a.1) (one_mul a.2)
      mul_smul := fun r s a => Prod.ext (mul_assoc r s a.1) (mul_assoc r s a.2)
      smul_zero := fun r => Prod.ext (mul_zero r) (mul_zero r)
      smul_add := fun r a b => Prod.ext (mul_add r a.1 b.1) (mul_add r a.2 b.2)
      add_smul := fun r s a => Prod.ext (add_mul r s a.1) (add_mul r s a.2)
      zero_smul := fun a => Prod.ext (zero_mul a.1) (zero_mul a.2) }
  { carrier := k × k
    addCommGroup := instACG
    module := instMod
    act := fun _ x => x
    act_one := fun _ => rfl
    act_mul := fun _ _ _ => rfl
    act_add := fun _ _ _ => rfl
    act_smul := fun _ _ _ => rfl }

private def SphereComplex (k : Type) [CommRing k] (G : Type) [Group G] (m : ℕ) : GChainComplex k G where
  obj _ := ProdTrivGMod k G
  d r :=
    if r = m then
      { toFun := fun (p : k × k) => ((p.1, 0) : k × k)
        map_add := fun a b => by change ((a.1 + b.1, 0) : k × k) = (a.1 + b.1, 0 + 0); ext <;> simp
        map_smul := fun c a => by change ((c * a.1, 0) : k × k) = (c * a.1, c * 0); ext <;> simp
        map_act := fun _ _ => rfl }
    else GLinearMap.zero _ _
  d_sq r x := by
    by_cases hr : r = m
    · subst hr
      have hne : ¬ (r + 1 = r) := by omega
      simp only [hne, ↓reduceIte]; rfl
    · simp only [hr, ↓reduceIte]; rfl

private def PathComplex (k : Type) [CommRing k] (G : Type) [Group G] (m : ℕ) : GChainComplex k G where
  obj _ := ProdTrivGMod k G
  d r :=
    if r = m then
      { toFun := fun (p : k × k) => ((p.1 - p.2, 0) : k × k)
        map_add := fun a b => by
          change (((a.1 + b.1) - (a.2 + b.2), 0) : k × k) = ((a.1 - a.2) + (b.1 - b.2), 0 + 0)
          ext <;> ring
        map_smul := fun c a => by
          change ((c * a.1 - c * a.2, 0) : k × k) = (c * (a.1 - a.2), c * 0)
          ext <;> ring
        map_act := fun _ _ => rfl }
    else GLinearMap.zero _ _
  d_sq r x := by
    by_cases hr : r = m
    · subst hr
      have hne : ¬ (r + 1 = r) := by omega
      simp only [hne, ↓reduceIte]
      change ((0 - 0, 0) : k × k) = (0, 0)
      ext <;> ring
    · simp only [hr, ↓reduceIte]; rfl

private def pathDiagMap (k : Type) [CommRing k] (G : Type) [Group G] (m : ℕ) :
    GChainMap (SphereComplex k G m) (PathComplex k G m) where
  f r :=
    if r = m + 1 then
      { toFun := fun (p : k × k) => ((p.2, p.2) : k × k)
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl
        map_act := fun _ _ => rfl }
    else if r = m then
      { toFun := fun (p : k × k) => ((0, p.2) : k × k)
        map_add := fun a b => by change ((0, a.2 + b.2) : k × k) = (0 + 0, a.2 + b.2); ext <;> simp
        map_smul := fun c a => by change ((0, c * a.2) : k × k) = (c * 0, c * a.2); ext <;> simp
        map_act := fun _ _ => rfl }
    else GLinearMap.id _
  comm r x := by
    by_cases hr : r = m
    · subst hr
      have hne : ¬ (r = r + 1) := by omega
      simp only [PathComplex, SphereComplex, hne, ↓reduceIte]
      change ((x.2 - x.2, 0) : k × k) = (0, 0)
      ext <;> ring
    · simp only [PathComplex, SphereComplex, hr, ↓reduceIte]
      by_cases hr1 : r = m + 1
      · simp only [hr1, ↓reduceIte]; rfl
      · simp only [hr1, ↓reduceIte]; rfl

private def pathProj0Map (k : Type) [CommRing k] (G : Type) [Group G] (m : ℕ) :
    GChainMap (PathComplex k G m) (SphereComplex k G m) where
  f r :=
    if r = m + 1 then
      { toFun := fun (p : k × k) => ((0, p.1) : k × k)
        map_add := fun a b => by change ((0, a.1 + b.1) : k × k) = (0 + 0, a.1 + b.1); ext <;> simp
        map_smul := fun c a => by change ((0, c * a.1) : k × k) = (c * 0, c * a.1); ext <;> simp
        map_act := fun _ _ => rfl }
    else if r = m then
      { toFun := fun (p : k × k) => ((0, p.2) : k × k)
        map_add := fun a b => by change ((0, a.2 + b.2) : k × k) = (0 + 0, a.2 + b.2); ext <;> simp
        map_smul := fun c a => by change ((0, c * a.2) : k × k) = (c * 0, c * a.2); ext <;> simp
        map_act := fun _ _ => rfl }
    else GLinearMap.id _
  comm r x := by
    by_cases hr : r = m
    · subst hr
      have hne : ¬ (r = r + 1) := by omega
      simp only [PathComplex, SphereComplex, hne, ↓reduceIte]; rfl
    · simp only [PathComplex, SphereComplex, hr, ↓reduceIte]
      by_cases hr1 : r = m + 1
      · simp only [hr1, ↓reduceIte]; rfl
      · simp only [hr1, ↓reduceIte]; rfl

private def pathProj1Map (k : Type) [CommRing k] (G : Type) [Group G] (m : ℕ) :
    GChainMap (PathComplex k G m) (SphereComplex k G m) where
  f r :=
    if r = m + 1 then
      { toFun := fun (p : k × k) => ((0, p.2) : k × k)
        map_add := fun a b => by change ((0, a.2 + b.2) : k × k) = (0 + 0, a.2 + b.2); ext <;> simp
        map_smul := fun c a => by change ((0, c * a.2) : k × k) = (c * 0, c * a.2); ext <;> simp
        map_act := fun _ _ => rfl }
    else if r = m then
      { toFun := fun (p : k × k) => ((0, p.2) : k × k)
        map_add := fun a b => by change ((0, a.2 + b.2) : k × k) = (0 + 0, a.2 + b.2); ext <;> simp
        map_smul := fun c a => by change ((0, c * a.2) : k × k) = (c * 0, c * a.2); ext <;> simp
        map_act := fun _ _ => rfl }
    else GLinearMap.id _
  comm r x := by
    by_cases hr : r = m
    · subst hr
      have hne : ¬ (r = r + 1) := by omega
      simp only [PathComplex, SphereComplex, hne, ↓reduceIte]; rfl
    · simp only [PathComplex, SphereComplex, hr, ↓reduceIte]
      by_cases hr1 : r = m + 1
      · simp only [hr1, ↓reduceIte]; rfl
      · simp only [hr1, ↓reduceIte]; rfl

private theorem pathProj0_comp_diag_comp_proj0 (k : Type) [CommRing k] (G : Type) [Group G] (m : ℕ) :
    ((pathProj0Map k G m).comp (pathDiagMap k G m)).comp (pathProj0Map k G m) = pathProj0Map k G m := by
  refine gChainMap_ext fun r x => ?_
  change ((pathProj0Map k G m).f r).toFun (((pathDiagMap k G m).f r).toFun (((pathProj0Map k G m).f r).toFun x)) =
    ((pathProj0Map k G m).f r).toFun x
  by_cases hr1 : r = m + 1
  · simp only [pathProj0Map, pathDiagMap, hr1, ↓reduceIte]; rfl
  · by_cases hr2 : r = m
    · subst hr2; have hne : ¬ (r = r + 1) := by omega
      simp only [pathProj0Map, pathDiagMap, hne, ↓reduceIte]; rfl
    · simp only [pathProj0Map, pathDiagMap, hr1, hr2, ↓reduceIte]; rfl

private theorem pathProj1_comp_diag_comp_proj0 (k : Type) [CommRing k] (G : Type) [Group G] (m : ℕ) :
    ((pathProj1Map k G m).comp (pathDiagMap k G m)).comp (pathProj0Map k G m) = pathProj0Map k G m := by
  refine gChainMap_ext fun r x => ?_
  change ((pathProj1Map k G m).f r).toFun (((pathDiagMap k G m).f r).toFun (((pathProj0Map k G m).f r).toFun x)) =
    ((pathProj0Map k G m).f r).toFun x
  by_cases hr1 : r = m + 1
  · simp only [pathProj1Map, pathProj0Map, pathDiagMap, hr1, ↓reduceIte]; rfl
  · by_cases hr2 : r = m
    · subst hr2; have hne : ¬ (r = r + 1) := by omega
      simp only [pathProj1Map, pathProj0Map, pathDiagMap, hne, ↓reduceIte]; rfl
    · simp only [pathProj1Map, pathProj0Map, pathDiagMap, hr1, hr2, ↓reduceIte]; rfl

private theorem pathProj0_isKHomotopyEquiv (k : Type) [CommRing k] (G : Type) [Group G] (m : ℕ) :
    IsKHomotopyEquiv (pathProj0Map k G m) := by
  let ψ : ∀ r, ((SphereComplex k G m).obj r).carrier → ((PathComplex k G m).obj r).carrier :=
    fun r => ((pathDiagMap k G m).f r).toFun
  let s : ∀ r, ((PathComplex k G m).obj r).carrier → ((PathComplex k G m).obj (r + 1)).carrier :=
    fun r (p : k × k) => if r = m then ((0, p.1) : k × k) else (0, 0)
  let t : ∀ r, ((SphereComplex k G m).obj r).carrier → ((SphereComplex k G m).obj (r + 1)).carrier :=
    fun r (p : k × k) => if r = m then ((-p.1, 0) : k × k) else (0, 0)
  refine ⟨ψ, fun r => ((pathDiagMap k G m).f r).map_add,
    fun r => ((pathDiagMap k G m).f r).map_smul,
    fun r => (pathDiagMap k G m).comm r,
    ⟨s,
      fun r a b => by
        dsimp only [s]; by_cases hr : r = m
        · simp only [hr, ↓reduceIte]; change ((0, a.1 + b.1) : k × k) = (0 + 0, a.1 + b.1); ext <;> simp
        · simp only [hr, ↓reduceIte]; change ((0, 0) : k × k) = (0 + 0, 0 + 0); ext <;> simp,
      fun r c a => by
        dsimp only [s]; by_cases hr : r = m
        · simp only [hr, ↓reduceIte]; change ((0, c * a.1) : k × k) = (c * 0, c * a.1); ext <;> simp
        · simp only [hr, ↓reduceIte]; change ((0, 0) : k × k) = (c * 0, c * 0); ext <;> simp,
      fun p => by
        dsimp only [ψ, s, pathDiagMap, pathProj0Map, PathComplex]
        by_cases hm : 0 = m
        · subst hm
          have hne : ¬ (0 = 0 + 1) := by omega
          simp only [hne, ↓reduceIte]
          change ((0 - p.1, p.2 - p.2) : k × k) = (0 - p.1, 0)
          ext <;> ring
        · have hne : ¬ (0 = m + 1) := by omega
          simp only [hm, hne, ↓reduceIte]
          change ((p.1 - p.1, p.2 - p.2) : k × k) = (0, 0)
          ext <;> ring,
      fun r p => by
        dsimp only [ψ, s, pathDiagMap, pathProj0Map, PathComplex]
        by_cases hr1 : r + 1 = m + 1
        · have hr : r = m := Nat.succ.inj hr1
          subst hr
          have hne : ¬ (r + 1 = r) := by omega
          simp only [hne, ↓reduceIte]
          change ((p.1 - p.1, p.1 - p.2) : k × k) = (0 + 0, 0 + (p.1 - p.2))
          ext <;> ring
        · by_cases hr2 : r + 1 = m
          · subst hr2
            have hne1 : ¬ (r + 1 = r + 1 + 1) := by omega
            have hne2 : ¬ (r = r + 1) := by omega
            simp only [hne1, hne2, ↓reduceIte]
            change ((0 - p.1, p.2 - p.2) : k × k) = ((0 - p.1) + 0, 0 + 0)
            ext <;> ring
          · have hne : ¬ (r = m) := fun h => hr1 (congrArg (· + 1) h)
            simp only [hr1, hr2, hne, ↓reduceIte]
            change ((p.1 - p.1, p.2 - p.2) : k × k) = (0 + 0, 0 + 0)
            ext <;> ring⟩,
    ⟨t,
      fun r a b => by
        dsimp only [t]; by_cases hr : r = m
        · simp only [hr, ↓reduceIte]; change ((-(a.1 + b.1), 0) : k × k) = (-a.1 + -b.1, 0 + 0); ext <;> ring
        · simp only [hr, ↓reduceIte]; change ((0, 0) : k × k) = (0 + 0, 0 + 0); ext <;> simp,
      fun r c a => by
        dsimp only [t]; by_cases hr : r = m
        · simp only [hr, ↓reduceIte]; change ((-(c * a.1), 0) : k × k) = (c * (-a.1), c * 0); ext <;> ring
        · simp only [hr, ↓reduceIte]; change ((0, 0) : k × k) = (c * 0, c * 0); ext <;> simp,
      fun p => by
        dsimp only [ψ, t, pathDiagMap, pathProj0Map, SphereComplex]
        by_cases hm : 0 = m
        · subst hm
          have hne : ¬ (0 = 0 + 1) := by omega
          simp only [hne, ↓reduceIte]
          change ((0 - p.1, p.2 - p.2) : k × k) = (-p.1, 0)
          ext <;> ring
        · have hne : ¬ (0 = m + 1) := by omega
          simp only [hm, hne, ↓reduceIte]
          change ((p.1 - p.1, p.2 - p.2) : k × k) = (0, 0)
          ext <;> ring,
      fun r p => by
        dsimp only [ψ, t, pathDiagMap, pathProj0Map, SphereComplex]
        by_cases hr1 : r + 1 = m + 1
        · have hr : r = m := Nat.succ.inj hr1
          subst hr
          have hne : ¬ (r + 1 = r) := by omega
          simp only [hne, ↓reduceIte]
          change ((0 - p.1, p.2 - p.2) : k × k) = (0 + -p.1, 0 + 0)
          ext <;> ring
        · by_cases hr2 : r + 1 = m
          · subst hr2
            have hne1 : ¬ (r + 1 = r + 1 + 1) := by omega
            have hne2 : ¬ (r = r + 1) := by omega
            simp only [hne1, hne2, ↓reduceIte]
            change ((0 - p.1, p.2 - p.2) : k × k) = (-p.1 + 0, 0 + 0)
            ext <;> ring
          · have hne : ¬ (r = m) := fun h => hr1 (congrArg (· + 1) h)
            simp only [hr1, hr2, hne, ↓reduceIte]
            change ((p.1 - p.1, p.2 - p.2) : k × k) = (0 + 0, 0 + 0)
            ext <;> ring⟩⟩

private def pathHomMap {k : Type} [CommRing k] {G : Type} [Group G]
    {P : GChainComplex k G} {m : ℕ}
    (α α' : Cocycle P (TrivialGMod k G) (m + 1))
    (β : GLinearMap (P.obj m) (TrivialGMod k G))
    (hβ : ∀ x, α.map.toFun x - α'.map.toFun x = β.toFun ((P.d m).toFun x)) :
    GChainMap P (PathComplex k G m) where
  f r :=
    if hr1 : r = m + 1 then
      { toFun := fun x =>
          let x' := castObj P hr1 x
          ((α.map.toFun x', α'.map.toFun x') : k × k)
        map_add := fun x y => by
          subst hr1
          change ((α.map.toFun (x + y), α'.map.toFun (x + y)) : k × k) =
            (α.map.toFun x + α.map.toFun y, α'.map.toFun x + α'.map.toFun y)
          ext
          · exact α.map.map_add x y
          · exact α'.map.map_add x y
        map_smul := fun c x => by
          subst hr1
          change ((α.map.toFun (c • x), α'.map.toFun (c • x)) : k × k) =
            (c • α.map.toFun x, c • α'.map.toFun x)
          ext
          · exact α.map.map_smul c x
          · exact α'.map.map_smul c x
        map_act := fun g x => by
          subst hr1
          change ((α.map.toFun ((P.obj (m + 1)).act g x), α'.map.toFun ((P.obj (m + 1)).act g x)) : k × k) =
            (α.map.toFun x, α'.map.toFun x)
          ext
          · exact α.map.map_act g x
          · exact α'.map.map_act g x }
    else if hr2 : r = m then
      { toFun := fun x => ((β.toFun (castObj P hr2 x), 0) : k × k)
        map_add := fun x y => by
          subst hr2
          change ((β.toFun (x + y), 0) : k × k) = (β.toFun x + β.toFun y, 0 + 0)
          ext
          · exact β.map_add x y
          · simp
        map_smul := fun c x => by
          subst hr2
          change ((β.toFun (c • x), 0) : k × k) = (c • β.toFun x, c * 0)
          ext
          · exact β.map_smul c x
          · simp
        map_act := fun g x => by
          subst hr2
          change ((β.toFun ((P.obj r).act g x), 0) : k × k) = (β.toFun x, 0)
          ext
          · exact β.map_act g x
          · rfl }
    else GLinearMap.zero _ _
  comm r x := by
    by_cases hr : r = m
    · subst hr
      have hne : ¬ (r = r + 1) := by omega
      simp only [PathComplex, hne, ↓reduceIte, ↓reduceDIte]
      change ((α.map.toFun x - α'.map.toFun x, 0) : k × k) = (β.toFun ((P.d r).toFun x), 0)
      ext
      · exact hβ x
      · rfl
    · by_cases hr1 : r = m + 1
      · subst hr1
        have hne : ¬ (m + 1 + 1 = m + 1) := by omega
        have hne2 : ¬ (m + 1 + 1 = m) := by omega
        simp only [PathComplex, hr, hne, hne2, ↓reduceIte, ↓reduceDIte]
        change ((0, 0) : k × k) = (α.map.toFun ((P.d (m + 1)).toFun x), α'.map.toFun ((P.d (m + 1)).toFun x))
        rw [α.is_cocycle, α'.is_cocycle]; rfl
      · simp only [PathComplex, hr, hr1, ↓reduceIte, ↓reduceDIte]
        rfl

private def kerGMod {k : Type} [CommRing k] {G : Type} [Group G] {A B : GMod k G}
    (f : GLinearMap A B) : GMod k G :=
  let T := { a : A.carrier // f.toFun a = 0 }
  letI : Zero T := ⟨⟨0, gLinearMap_map_zero f⟩⟩
  letI : Add T := ⟨fun x y => ⟨x.1 + y.1, by rw [f.map_add, x.2, y.2, add_zero]⟩⟩
  letI : Neg T := ⟨fun x => ⟨-x.1, by
    have h := f.map_smul (-1 : k) x.1
    rw [x.2, smul_zero, neg_one_smul] at h; exact h⟩⟩
  letI instACG : AddCommGroup T :=
    { add_assoc := fun x y z => Subtype.ext (add_assoc x.1 y.1 z.1)
      zero_add := fun x => Subtype.ext (zero_add x.1)
      add_zero := fun x => Subtype.ext (add_zero x.1)
      add_comm := fun x y => Subtype.ext (add_comm x.1 y.1)
      neg_add_cancel := fun x => Subtype.ext (neg_add_cancel x.1)
      nsmul := nsmulRec
      zsmul := zsmulRec }
  letI instMod : Module k T :=
    { smul := fun r x => ⟨r • x.1, by rw [f.map_smul, x.2, smul_zero]⟩
      one_smul := fun x => Subtype.ext (one_smul k x.1)
      mul_smul := fun r s x => Subtype.ext (mul_smul r s x.1)
      smul_zero := fun r => Subtype.ext (smul_zero r)
      smul_add := fun r x y => Subtype.ext (smul_add r x.1 y.1)
      add_smul := fun r s x => Subtype.ext (add_smul r s x.1)
      zero_smul := fun x => Subtype.ext (zero_smul k x.1) }
  { carrier := T
    addCommGroup := instACG
    module := instMod
    act := fun g x => ⟨A.act g x.1, by
      rw [f.map_act, x.2]
      have h := B.act_smul g (0 : k) 0
      simpa using h⟩
    act_one := fun x => Subtype.ext (A.act_one x.1)
    act_mul := fun g₁ g₂ x => Subtype.ext (A.act_mul g₁ g₂ x.1)
    act_add := fun g x y => Subtype.ext (A.act_add g x.1 y.1)
    act_smul := fun g r x => Subtype.ext (A.act_smul g r x.1) }

private def kerGChain {k : Type} [CommRing k] {G : Type} [Group G] {A B : GChainComplex k G}
    (F : GChainMap A B) : GChainComplex k G where
  obj r := kerGMod (F.f r)
  d r :=
    { toFun := fun x => ⟨(A.d r).toFun x.1, by rw [← F.comm, x.2, gLinearMap_map_zero]⟩
      map_add := fun x y => Subtype.ext ((A.d r).map_add x.1 y.1)
      map_smul := fun c x => Subtype.ext ((A.d r).map_smul c x.1)
      map_act := fun g x => Subtype.ext ((A.d r).map_act g x.1) }
  d_sq r x := Subtype.ext (A.d_sq r x.1)

private theorem evensNorm_well_defined {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} {d n : ℕ} {T : Transversal H d}
    {P : GChainComplex k (HSub H)} (hP : IsKSplitProjRes P (TrivialGMod k (HSub H)))
    {Q : GChainComplex k G} (hQ : IsProjRes Q (TrivialGMod k G))
    (Φ : ComparisonLift T P Q hP.aug hQ.aug)
    (α α' : Cocycle P (TrivialGMod k (HSub H)) n)
    (normα normα' : Cocycle Q (DetSignGMod T n) (n * d))
    (h1 : ∀ x, normα.map.toFun x = evensNormFun Φ α x)
    (h2 : ∀ x, normα'.map.toFun x = evensNormFun Φ α' x)
    (hrel : CohomRel α α') :
    CohomRel normα normα' := by
  cases n with
  | zero =>
    have hα_eq : α.map.toFun = α'.map.toFun := by
      funext x
      have hx : α.map.toFun x + -(α'.map.toFun x) = 0 := hrel x
      exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hx)
    have hpow_eq : ∀ y : TensorIndObj P d (0 * d), cocycleTensorPow α.map y = cocycleTensorPow α'.map y := by
      intro y
      refine tensorInd_ind (P := fun y => cocycleTensorPow α.map y = cocycleTensorPow α'.map y) ?_ ?_ ?_ ?_ y
      · rw [cocycleTensorPow, tensorLift_zero, cocycleTensorPow, tensorLift_zero]
      · intro t
        change (if h : ∀ i : Fin d, t.deg i = 0 then
            ((List.finRange d).map fun i => show k from α.map.toFun (castObj P (h i) (t.vec i))).prod else 0) =
          (if h : ∀ i : Fin d, t.deg i = 0 then
            ((List.finRange d).map fun i => show k from α'.map.toFun (castObj P (h i) (t.vec i))).prod else 0)
        rw [hα_eq]
      · intro u v hu hv; rw [cocycleTensorPow_add, cocycleTensorPow_add, hu, hv]
      · intro r u hu; rw [cocycleTensorPow_smul, cocycleTensorPow_smul, hu]
    have hzero_goal : ∀ (r : ℕ) (hr : r = 0) (f : GLinearMap (Q.obj r) (DetSignGMod T 0)),
        (∀ x, f.toFun x = 0) → IsCoboundary f := by
      intro r hr f hf; subst hr; exact hf
    refine hzero_goal (0 * d) (Nat.zero_mul d) (normα.map.sub normα'.map) fun x => ?_
    change (normα.map.toFun x : k) + -(normα'.map.toFun x) = 0
    rw [h1, h2]; unfold evensNormFun; rw [hpow_eq]; exact add_neg_cancel _
  | succ m =>
    rcases hrel with ⟨β, hβ⟩
    have hβ' : ∀ x, α.map.toFun x - α'.map.toFun x = β.toFun ((P.d m).toFun x) := fun x => by
      rw [sub_eq_add_neg]; exact hβ x
    let PathC := PathComplex k (HSub H) m
    let SphC := SphereComplex k (HSub H) m
    let p0 := pathProj0Map k (HSub H) m
    let p1 := pathProj1Map k (HSub H) m
    let dg := pathDiagMap k (HSub H) m
    let hm := pathHomMap α α' β hβ'
    let IndPath := tensorIndGChain T PathC
    let IndSph := tensorIndGChain T SphC
    let Fp0 : GChainMap IndPath IndSph :=
      { f := fun r =>
          { toFun := tensorIndMap (d := d) p0 r
            map_add := tensorIndMap_add p0 r
            map_smul := tensorIndMap_smul p0 r
            map_act := fun g x => tensorIndMap_act T p0 r g x }
        comm := fun r x => tensorIndMap_diff p0 r x }
    let Fp1 : GChainMap IndPath IndSph :=
      { f := fun r =>
          { toFun := tensorIndMap (d := d) p1 r
            map_add := tensorIndMap_add p1 r
            map_smul := tensorIndMap_smul p1 r
            map_act := fun g x => tensorIndMap_act T p1 r g x }
        comm := fun r x => tensorIndMap_diff p1 r x }
    let Fdg : GChainMap IndSph IndPath :=
      { f := fun r =>
          { toFun := tensorIndMap (d := d) dg r
            map_add := tensorIndMap_add dg r
            map_smul := tensorIndMap_smul dg r
            map_act := fun g x => tensorIndMap_act T dg r g x }
        comm := fun r x => tensorIndMap_diff dg r x }
    have hp0_dg : ∀ r x, (Fp0.f r).toFun ((Fdg.f r).toFun ((Fp0.f r).toFun x)) = (Fp0.f r).toFun x := fun r x => by
      have h1 := tensorIndMap_comp (d := d) p0 dg r (tensorIndMap (d := d) p0 r x)
      have h2 := tensorIndMap_comp (d := d) (p0.comp dg) p0 r x
      change tensorIndMap (d := d) p0 r (tensorIndMap (d := d) dg r (tensorIndMap (d := d) p0 r x)) =
        tensorIndMap (d := d) p0 r x
      rw [← h1, ← h2, pathProj0_comp_diag_comp_proj0]
    have hp1_dg : ∀ r x, (Fp1.f r).toFun ((Fdg.f r).toFun ((Fp0.f r).toFun x)) = (Fp0.f r).toFun x := fun r x => by
      have h1 := tensorIndMap_comp (d := d) p1 dg r (tensorIndMap (d := d) p0 r x)
      have h2 := tensorIndMap_comp (d := d) (p1.comp dg) p0 r x
      change tensorIndMap (d := d) p1 r (tensorIndMap (d := d) dg r (tensorIndMap (d := d) p0 r x)) =
        tensorIndMap (d := d) p0 r x
      rw [← h1, ← h2, pathProj1_comp_diag_comp_proj0]
    let K := kerGChain Fp0
    let projK : GChainMap IndPath K :=
      { f := fun r =>
          { toFun := fun x => ⟨x - (Fdg.f r).toFun ((Fp0.f r).toFun x), by
              rw [sub_eq_add_neg, (Fp0.f r).map_add]
              have hneg : (Fp0.f r).toFun (-((Fdg.f r).toFun ((Fp0.f r).toFun x))) =
                  -(Fp0.f r).toFun ((Fdg.f r).toFun ((Fp0.f r).toFun x)) := by
                have := (Fp0.f r).map_smul (-1 : k) ((Fdg.f r).toFun ((Fp0.f r).toFun x))
                simpa using this
              rw [hneg, hp0_dg, add_neg_cancel]⟩
            map_add := fun x y => Subtype.ext (by
              change (x + y) - (Fdg.f r).toFun ((Fp0.f r).toFun (x + y)) =
                (x - (Fdg.f r).toFun ((Fp0.f r).toFun x)) + (y - (Fdg.f r).toFun ((Fp0.f r).toFun y))
              rw [(Fp0.f r).map_add, (Fdg.f r).map_add]; abel)
            map_smul := fun c x => Subtype.ext (by
              change c • x - (Fdg.f r).toFun ((Fp0.f r).toFun (c • x)) =
                c • (x - (Fdg.f r).toFun ((Fp0.f r).toFun x))
              rw [(Fp0.f r).map_smul, (Fdg.f r).map_smul, smul_sub])
            map_act := fun g x => Subtype.ext (by
              change (IndPath.obj r).act g x - (Fdg.f r).toFun ((Fp0.f r).toFun ((IndPath.obj r).act g x)) =
                (IndPath.obj r).act g (x - (Fdg.f r).toFun ((Fp0.f r).toFun x))
              rw [(Fp0.f r).map_act, (Fdg.f r).map_act, sub_eq_add_neg, sub_eq_add_neg, (IndPath.obj r).act_add]
              congr 1
              have h := (IndPath.obj r).act_smul g (-1 : k) ((Fdg.f r).toFun ((Fp0.f r).toFun x))
              simpa using h.symm) }
        comm := fun r x => Subtype.ext (by
          change (IndPath.d r).toFun (x - (Fdg.f (r + 1)).toFun ((Fp0.f (r + 1)).toFun x)) =
            (IndPath.d r).toFun x - (Fdg.f r).toFun ((Fp0.f r).toFun ((IndPath.d r).toFun x))
          have hneg : (IndPath.d r).toFun (-((Fdg.f (r + 1)).toFun ((Fp0.f (r + 1)).toFun x))) =
              -(IndPath.d r).toFun ((Fdg.f (r + 1)).toFun ((Fp0.f (r + 1)).toFun x)) := by
            have := (IndPath.d r).map_smul (-1 : k) ((Fdg.f (r + 1)).toFun ((Fp0.f (r + 1)).toFun x))
            simpa using this
          rw [sub_eq_add_neg, (IndPath.d r).map_add, hneg, Fdg.comm, Fp0.comm, ← sub_eq_add_neg]) }
    rcases part2_homotopy_equiv (d := d) (pathProj0_isKHomotopyEquiv k (HSub H) m) with
      ⟨ψK, _, hψK_smul, _, ⟨sK, _, hsK_smul, hsK0, hsKs⟩, _⟩
    have hψK_zero : ∀ r, ψK r 0 = 0 := fun r => by
      have := hψK_smul r (0 : k) 0; simpa using this
    have hsK_zero : ∀ r, sK r 0 = 0 := fun r => by
      have := hsK_smul r (0 : k) 0; simpa using this
    have hK_zero : ∀ x : (K.obj 0).carrier, ∃ y : (K.obj 1).carrier, (K.d 0).toFun y = x := by
      intro x
      let x1 : TensorIndObj PathC d 0 := x.1
      have h1 := hsK0 x1
      have h0 : tensorIndMap (d := d) p0 0 x1 = 0 := x.2
      rw [h0, hψK_zero, zero_sub] at h1
      refine ⟨-((projK.f 1).toFun (sK 0 x.1)), Subtype.ext ?_⟩
      change (IndPath.d 0).toFun (-((projK.f 1).toFun (sK 0 x.1)).1) = x.1
      have hneg : (IndPath.d 0).toFun (-((projK.f 1).toFun (sK 0 x.1)).1) =
          -((IndPath.d 0).toFun ((projK.f 1).toFun (sK 0 x.1)).1) := by
        have := (IndPath.d 0).map_smul (-1 : k) ((projK.f 1).toFun (sK 0 x.1)).1
        simpa using this
      rw [hneg]
      have hcomm := congrArg Subtype.val (projK.comm 0 (sK 0 x.1))
      dsimp only [K, kerGChain] at hcomm
      have h1' : -x.1 = (IndPath.d 0).toFun (sK 0 x.1) := h1
      rw [hcomm, ← h1']
      change -(-x.1 - (Fdg.f 0).toFun ((Fp0.f 0).toFun (-x.1))) = x.1
      have hneg0 : (Fp0.f 0).toFun (-x.1) = 0 := by
        have := (Fp0.f 0).map_smul (-1 : k) x.1
        rw [x.2, smul_zero, neg_one_smul] at this; exact this
      rw [hneg0, gLinearMap_map_zero, sub_zero, neg_neg]
    have hK_succ : ∀ r (x : (K.obj (r + 1)).carrier), (K.d r).toFun x = 0 →
        ∃ y : (K.obj (r + 2)).carrier, (K.d (r + 1)).toFun y = x := by
      intro r x hx
      have hdx : tensorIndDiff PathC r x.1 = 0 := congrArg Subtype.val hx
      let x1 : TensorIndObj PathC d (r + 1) := x.1
      have h1 := hsKs r x1
      have h0 : tensorIndMap (d := d) p0 (r + 1) x1 = 0 := x.2
      rw [h0, hψK_zero, hdx, hsK_zero, add_zero, zero_sub] at h1
      refine ⟨-((projK.f (r + 2)).toFun (sK (r + 1) x.1)), Subtype.ext ?_⟩
      change (IndPath.d (r + 1)).toFun (-((projK.f (r + 2)).toFun (sK (r + 1) x.1)).1) = x.1
      have hneg : (IndPath.d (r + 1)).toFun (-((projK.f (r + 2)).toFun (sK (r + 1) x.1)).1) =
          -((IndPath.d (r + 1)).toFun ((projK.f (r + 2)).toFun (sK (r + 1) x.1)).1) := by
        have := (IndPath.d (r + 1)).map_smul (-1 : k) ((projK.f (r + 2)).toFun (sK (r + 1) x.1)).1
        simpa using this
      rw [hneg]
      have hcomm := congrArg Subtype.val (projK.comm (r + 1) (sK (r + 1) x.1))
      dsimp only [K, kerGChain] at hcomm
      have h1' : -x.1 = (IndPath.d (r + 1)).toFun (sK (r + 1) x.1) := h1
      rw [hcomm, ← h1']
      change -(-x.1 - (Fdg.f (r + 1)).toFun ((Fp0.f (r + 1)).toFun (-x.1))) = x.1
      have hneg0 : (Fp0.f (r + 1)).toFun (-x.1) = 0 := by
        have := (Fp0.f (r + 1)).map_smul (-1 : k) x.1
        rw [x.2, smul_zero, neg_one_smul] at this; exact this
      rw [hneg0, gLinearMap_map_zero, sub_zero, neg_neg]
    let FΦ : GChainMap Q (tensorIndGChain T P) :=
      { f := fun r => { toFun := Φ.toFun r, map_add := Φ.map_add r, map_smul := Φ.map_smul r, map_act := Φ.map_act r }
        comm := Φ.comm }
    let Fhm : GChainMap (tensorIndGChain T P) IndPath :=
      { f := fun r =>
          { toFun := tensorIndMap (d := d) hm r
            map_add := tensorIndMap_add hm r
            map_smul := tensorIndMap_smul hm r
            map_act := fun g x => tensorIndMap_act T hm r g x }
        comm := fun r x => tensorIndMap_diff hm r x }
    let Dmap : GChainMap Q K := projK.comp (Fhm.comp FΦ)
    let zeroMap : GChainMap Q K := { f := fun r => GLinearMap.zero _ _, comm := fun _ _ => rfl }
    rcases proj_comparison_homotopy hQ.proj (GLinearMap.zero (K.obj 0) (ZeroGMod k G))
      (fun x _ => hK_zero x) hK_succ Dmap zeroMap (fun _ => rfl) with ⟨S, hS0, hSs⟩
    let idSph : Cocycle SphC (TrivialGMod k (HSub H)) (m + 1) :=
      { map :=
          { toFun := fun (p : k × k) => p.2
            map_add := fun _ _ => rfl
            map_smul := fun _ _ => rfl
            map_act := fun _ _ => rfl }
        is_cocycle := fun x => by
          have hne : ¬ (m + 1 = m) := by omega
          simp only [SphC, SphereComplex, hne, ↓reduceIte]; rfl }
    have hD_eval : ∀ x : (Q.obj ((m + 1) * d)).carrier,
        cocycleTensorPow idSph.map ((Fp1.f ((m + 1) * d)).toFun ((Dmap.f ((m + 1) * d)).toFun x).1) =
        evensNormFun Φ α' x - evensNormFun Φ α x := by
      intro x
      change cocycleTensorPow idSph.map ((Fp1.f ((m + 1) * d)).toFun
        ((Fhm.f ((m + 1) * d)).toFun (Φ.toFun ((m + 1) * d) x) -
         (Fdg.f ((m + 1) * d)).toFun ((Fp0.f ((m + 1) * d)).toFun
           ((Fhm.f ((m + 1) * d)).toFun (Φ.toFun ((m + 1) * d) x))))) = _
      have hneg1 : (Fp1.f ((m + 1) * d)).toFun (-((Fdg.f ((m + 1) * d)).toFun
          ((Fp0.f ((m + 1) * d)).toFun ((Fhm.f ((m + 1) * d)).toFun (Φ.toFun ((m + 1) * d) x))))) =
          -(Fp1.f ((m + 1) * d)).toFun ((Fdg.f ((m + 1) * d)).toFun
            ((Fp0.f ((m + 1) * d)).toFun ((Fhm.f ((m + 1) * d)).toFun (Φ.toFun ((m + 1) * d) x)))) := by
        have := (Fp1.f ((m + 1) * d)).map_smul (-1 : k)
          ((Fdg.f ((m + 1) * d)).toFun ((Fp0.f ((m + 1) * d)).toFun ((Fhm.f ((m + 1) * d)).toFun (Φ.toFun ((m + 1) * d) x))))
        simpa using this
      rw [sub_eq_add_neg, (Fp1.f ((m + 1) * d)).map_add, hneg1, hp1_dg]
      have hneg2 : cocycleTensorPow idSph.map (-((Fp0.f ((m + 1) * d)).toFun
          ((Fhm.f ((m + 1) * d)).toFun (Φ.toFun ((m + 1) * d) x)))) =
          -cocycleTensorPow idSph.map ((Fp0.f ((m + 1) * d)).toFun
            ((Fhm.f ((m + 1) * d)).toFun (Φ.toFun ((m + 1) * d) x))) := by
        have hsm := cocycleTensorPow_smul (d := d) idSph.map (-1 : k)
          ((Fp0.f ((m + 1) * d)).toFun ((Fhm.f ((m + 1) * d)).toFun (Φ.toFun ((m + 1) * d) x)))
        rw [neg_one_smul, neg_one_mul] at hsm
        exact hsm
      have hadd := cocycleTensorPow_add idSph.map
        ((Fp1.f ((m + 1) * d)).toFun ((Fhm.f ((m + 1) * d)).toFun (Φ.toFun ((m + 1) * d) x)))
        (-((Fp0.f ((m + 1) * d)).toFun ((Fhm.f ((m + 1) * d)).toFun (Φ.toFun ((m + 1) * d) x))))
      refine hadd.trans ?_
      rw [hneg2, ← sub_eq_add_neg]
      have h_rhs1 : cocycleTensorPow idSph.map ((Fp1.f ((m + 1) * d)).toFun
          ((Fhm.f ((m + 1) * d)).toFun (Φ.toFun ((m + 1) * d) x))) = evensNormFun Φ α' x := by
        change cocycleTensorPow idSph.map (tensorIndMap (d := d) p1 ((m + 1) * d)
          (tensorIndMap (d := d) hm ((m + 1) * d) (Φ.toFun ((m + 1) * d) x))) = _
        rw [← tensorIndMap_comp, ← cocycleTensorPow_comp_tensorIndMap]
        have hcomp : idSph.map.comp ((p1.comp hm).f (m + 1)) = α'.map :=
          gLinearMap_ext fun u => by simp [idSph, p1, hm, pathProj1Map, pathHomMap, GChainMap.comp, GLinearMap.comp, castObj_refl]
        rw [hcomp]; rfl
      have h_rhs0 : cocycleTensorPow idSph.map ((Fp0.f ((m + 1) * d)).toFun
          ((Fhm.f ((m + 1) * d)).toFun (Φ.toFun ((m + 1) * d) x))) = evensNormFun Φ α x := by
        change cocycleTensorPow idSph.map (tensorIndMap (d := d) p0 ((m + 1) * d)
          (tensorIndMap (d := d) hm ((m + 1) * d) (Φ.toFun ((m + 1) * d) x))) = _
        rw [← tensorIndMap_comp, ← cocycleTensorPow_comp_tensorIndMap]
        have hcomp : idSph.map.comp ((p0.comp hm).f (m + 1)) = α.map :=
          gLinearMap_ext fun u => by simp [idSph, p0, hm, pathProj0Map, pathHomMap, GChainMap.comp, GLinearMap.comp, castObj_refl]
        rw [hcomp]; rfl
      rw [h_rhs1, h_rhs0]
    rcases Nat.eq_zero_or_pos ((m + 1) * d) with hnd | hpos
    · have hzero_goal : ∀ (r : ℕ) (hr : r = 0) (f : GLinearMap (Q.obj r) (DetSignGMod T (m + 1))),
          (∀ x, f.toFun x = 0) → IsCoboundary f := by
        intro r hr f hf; subst hr; exact hf
      refine hzero_goal ((m + 1) * d) hnd (normα.map.sub normα'.map) fun x => ?_
      change (normα.map.toFun x : k) + -(normα'.map.toFun x) = 0
      rw [h1, h2]
      have h0 : evensNormFun Φ α' x - evensNormFun Φ α x = 0 := by
        rw [← hD_eval x]
        have hstep : ∀ (r : ℕ) (hr : r = 0) (u : (Q.obj r).carrier),
            cocycleTensorPow idSph.map (castObj IndSph (by rw [hr, hnd])
              ((Fp1.f r).toFun ((Dmap.f r).toFun u).1)) = 0 := by
          intro r hr u; subst hr
          have hs := hS0 u
          change (Dmap.f 0).toFun u - 0 = (K.d 0).toFun ((S 0).toFun u) at hs
          rw [sub_zero] at hs
          have hval := congrArg Subtype.val hs
          dsimp only [K, kerGChain] at hval
          rw [hval, ← Fp1.comm]
          have hdz : ∀ (r₁ : ℕ) (hr₁ : (m + 1) * d = r₁) (y : TensorIndObj SphC d (r₁ + 1)),
              cocycleTensorPow idSph.map (castObj IndSph hr₁.symm (tensorIndDiff SphC r₁ y)) = 0 := by
            intro r₁ hr₁ y; subst hr₁; exact cocycleTensorPow_diff_zero idSph y
          exact hdz 0 hnd _
        simpa [castObj_refl] using hstep ((m + 1) * d) hnd x
      have : evensNormFun Φ α x = evensNormFun Φ α' x := (sub_eq_zero.mp h0).symm
      rw [this]; exact add_neg_cancel _
    · rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨q, hnd⟩
      let evalK : GLinearMap (K.obj (q + 1)) (DetSignGMod T (m + 1)) :=
        { toFun := fun z => cocycleTensorPow (k := k) idSph.map (castObj IndSph hnd.symm ((Fp1.f (q + 1)).toFun z.1))
          map_add := fun u v => by
            have hca : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (a b : (IndSph.obj n₁).carrier),
                castObj IndSph e (a + b) = castObj IndSph e a + castObj IndSph e b := by
              intro n₁ n₂ e a b; subst e; rfl
            change cocycleTensorPow (k := k) idSph.map (castObj IndSph hnd.symm ((Fp1.f (q + 1)).toFun (u.1 + v.1))) = _
            rw [(Fp1.f (q + 1)).map_add, hca]
            exact cocycleTensorPow_add idSph.map _ _
          map_smul := fun c u => by
            have hcs : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (c : k) (a : (IndSph.obj n₁).carrier),
                castObj IndSph e (c • a) = c • castObj IndSph e a := by
              intro n₁ n₂ e c a; subst e; rfl
            change cocycleTensorPow (k := k) idSph.map (castObj IndSph hnd.symm ((Fp1.f (q + 1)).toFun (c • u.1))) = _
            rw [(Fp1.f (q + 1)).map_smul, hcs]
            exact cocycleTensorPow_smul idSph.map c _
          map_act := fun g u => by
            have hcg : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (g : G) (a : (IndSph.obj n₁).carrier),
                castObj IndSph e ((IndSph.obj n₁).act g a) = (IndSph.obj n₂).act g (castObj IndSph e a) := by
              intro n₁ n₂ e g a; subst e; rfl
            change cocycleTensorPow idSph.map (castObj IndSph hnd.symm ((Fp1.f (q + 1)).toFun ((IndPath.obj (q + 1)).act g u.1))) = _
            rw [(Fp1.f (q + 1)).map_act, hcg]
            exact cocycleTensorPow_act T idSph.map g _ }
      let βQ : GLinearMap (Q.obj q) (DetSignGMod T (m + 1)) := (evalK.comp (S q)).neg
      have hgoal : ∀ (r : ℕ) (hr : r = q + 1) (f : GLinearMap (Q.obj r) (DetSignGMod T (m + 1))),
          (∀ x : (Q.obj (q + 1)).carrier, f.toFun (castObj Q hr.symm x) = βQ.toFun ((Q.d q).toFun x)) →
          IsCoboundary f := by
        intro r hr f hf; subst hr
        exact ⟨βQ, fun x => by simpa [castObj_refl] using hf x⟩
      refine hgoal ((m + 1) * d) hnd (normα.map.sub normα'.map) fun x => ?_
      change normα.map.toFun (castObj Q hnd.symm x) + -(normα'.map.toFun (castObj Q hnd.symm x)) =
        -(evalK.toFun ((S q).toFun ((Q.d q).toFun x)))
      rw [h1, h2]
      have hev := hD_eval (castObj Q hnd.symm x)
      have hcast_D : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (u : (Q.obj n₁).carrier),
          (Fp1.f n₂).toFun ((Dmap.f n₂).toFun (castObj Q e u)).1 =
          castObj IndSph e ((Fp1.f n₁).toFun ((Dmap.f n₁).toFun u).1) := by
        intro n₁ n₂ e u; subst e; rfl
      rw [hcast_D] at hev
      have hs := hSs q x
      change (Dmap.f (q + 1)).toFun x - 0 = (K.d (q + 1)).toFun ((S (q + 1)).toFun x) + (S q).toFun ((Q.d q).toFun x) at hs
      rw [sub_zero] at hs
      have hval : ((Dmap.f (q + 1)).toFun x).1 =
          (IndPath.d (q + 1)).toFun ((S (q + 1)).toFun x).1 + ((S q).toFun ((Q.d q).toFun x)).1 :=
        congrArg Subtype.val hs
      rw [hval, (Fp1.f (q + 1)).map_add, ← Fp1.comm] at hev
      have hca : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (a b : (IndSph.obj n₁).carrier),
          castObj IndSph e (a + b) = castObj IndSph e a + castObj IndSph e b := by
        intro n₁ n₂ e a b; subst e; rfl
      rw [hca] at hev
      have hev' := (cocycleTensorPow_add idSph.map
        (castObj IndSph hnd.symm ((IndSph.d (q + 1)).toFun ((Fp1.f (q + 1 + 1)).toFun ((S (q + 1)).toFun x).1)))
        (castObj IndSph hnd.symm ((Fp1.f (q + 1)).toFun ((S q).toFun ((Q.d q).toFun x)).1))).symm.trans hev
      have hdz : ∀ (r₁ : ℕ) (hr₁ : (m + 1) * d = r₁) (y : (IndSph.obj (r₁ + 1)).carrier),
          cocycleTensorPow idSph.map (castObj IndSph hr₁.symm ((IndSph.d r₁).toFun y)) = 0 := by
        intro r₁ hr₁ y; subst hr₁; exact cocycleTensorPow_diff_zero idSph y
      rw [hdz (q + 1) hnd _, zero_add] at hev'
      change (evensNormFun Φ α (castObj Q hnd.symm x) : k) + -(evensNormFun Φ α' (castObj Q hnd.symm x)) =
        -(show k from evalK.toFun ((S q).toFun ((Q.d q).toFun x)))
      change (show k from evalK.toFun ((S q).toFun ((Q.d q).toFun x))) =
        evensNormFun Φ α' (castObj Q hnd.symm x) - evensNormFun Φ α (castObj Q hnd.symm x) at hev'
      rw [hev']; ring

private theorem part3_main {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    (T : Transversal H d)
    (P : GChainComplex k (HSub H)) (hP : IsKSplitProjRes P (TrivialGMod k (HSub H)))
    (Q : GChainComplex k G) (hQ : IsProjRes Q (TrivialGMod k G)) :
    (Nonempty (ComparisonLift T P Q hP.aug hQ.aug)) ∧
    (∀ (Φ : ComparisonLift T P Q hP.aug hQ.aug) (n : ℕ)
      (α : Cocycle P (TrivialGMod k (HSub H)) n),
      ∃ normα : Cocycle Q (DetSignGMod T n) (n * d),
        (∀ x, normα.map.toFun x = evensNormFun Φ α x) ∧
        (∀ (α' : Cocycle P (TrivialGMod k (HSub H)) n)
           (normα' : Cocycle Q (DetSignGMod T n) (n * d)),
          (∀ x, normα'.map.toFun x = evensNormFun Φ α' x) →
          CohomRel α α' → CohomRel normα normα') ∧
        (∀ (Φ' : ComparisonLift T P Q hP.aug hQ.aug)
           (normα' : Cocycle Q (DetSignGMod T n) (n * d)),
          (∀ x, normα'.map.toFun x = evensNormFun Φ' α x) →
          CohomRel normα normα') ∧
        (∀ (c : k) x, evensNormFun Φ (α.smul c) x = (c ^ d) • evensNormFun Φ α x)) ∧
    (∀ (Φ : ComparisonLift T P Q hP.aug hQ.aug) (c : k)
      (α : Cocycle P (TrivialGMod k (HSub H)) 0),
      (∀ x, α.map.toFun x = c • hP.aug.toFun x) →
      ∀ x : (Q.obj 0).carrier, evensNormFun Φ α (castObj Q (Nat.zero_mul d).symm x) = (c ^ d) • hQ.aug.toFun x) ∧
    (∀ (P' : GChainComplex k (HSub H)) (hP' : IsKSplitProjRes P' (TrivialGMod k (HSub H)))
      (ψ : GChainMap P P') (_ : ∀ x, hP'.aug.toFun ((ψ.f 0).toFun x) = hP.aug.toFun x)
      (Φ : ComparisonLift T P Q hP.aug hQ.aug)
      (Φ' : ComparisonLift T P' Q hP'.aug hQ.aug)
      (n : ℕ) (α' : Cocycle P' (TrivialGMod k (HSub H)) n)
      (norm1 norm2 : Cocycle Q (DetSignGMod T n) (n * d)),
      (∀ x, norm1.map.toFun x = evensNormFun Φ ⟨α'.map.comp (ψ.f n), fun x => by
        change α'.map.toFun ((ψ.f n).toFun ((P.d n).toFun x)) = 0
        rw [← ψ.comm, α'.is_cocycle]⟩ x) →
      (∀ x, norm2.map.toFun x = evensNormFun Φ' α' x) →
      CohomRel norm1 norm2) := by
  have hex := part2_exact (d := d) P hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases proj_comparison_exists hQ (tensorIndAugGMap T P hP.aug)
      hex.1 (fun x hx => (hex.2.1 x).mp hx) (fun m x hx => (hex.2.2 m x).mp hx) with ⟨Φ, hΦ⟩
    exact ⟨{ toFun := fun m => (Φ.f m).toFun
             map_add := fun m => (Φ.f m).map_add
             map_smul := fun m => (Φ.f m).map_smul
             map_act := fun m => (Φ.f m).map_act
             comm := Φ.comm
             lifts_aug := hΦ }⟩
  · intro Φ n α
    refine ⟨evensNormCocycle Φ α, fun _ => rfl, ?_, ?_, ?_⟩
    · intro α' normα' hα' hrel
      exact evensNorm_well_defined hP hQ Φ α α' (evensNormCocycle Φ α) normα' (fun _ => rfl) hα' hrel
    · intro Φ' normα' hΦ'
      exact evensNorm_indep_lift hP hQ Φ Φ' α (evensNormCocycle Φ α) normα' (fun _ => rfl) hΦ'
    · intro c x
      unfold evensNormFun
      exact cocycleTensorPow_smul_map α.map c (Φ.toFun (n * d) x)
  · intro Φ c α hα x
    unfold evensNormFun
    have hα_eq : α.map = hP.aug.smul c := gLinearMap_ext hα
    rw [hα_eq, cocycleTensorPow_smul_map]
    have hcast_Φ : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (u : (Q.obj n₁).carrier),
        Φ.toFun n₂ (castObj Q e u) = castObj (tensorIndGChain T P) e (Φ.toFun n₁ u) := by
      intro n₁ n₂ e u; subst e; rfl
    rw [hcast_Φ]
    have h0_aug : ∀ (m₀ : ℕ) (hm : m₀ = 0) (y : TensorIndObj P d m₀),
        cocycleTensorPow (n := 0) (d := d) hP.aug (castObj (tensorIndGChain T P) (by rw [hm, Nat.zero_mul]) y) =
        tensorIndAug hP.aug (castObj (tensorIndGChain T P) hm y) := by
      intro m₀ hm y; subst hm
      refine tensorInd_ind (P := fun y =>
        cocycleTensorPow (n := 0) (d := d) hP.aug (castObj (tensorIndGChain T P) (Nat.zero_mul d).symm y) =
        tensorIndAug hP.aug y) ?_ ?_ ?_ ?_ y
      · have hcz : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂),
            castObj (tensorIndGChain T P) e (0 : TensorIndObj P d n₁) = (0 : TensorIndObj P d n₂) := by
          intro n₁ n₂ e; subst e; rfl
        rw [hcz, cocycleTensorPow, tensorLift_zero, tensorIndAug, tensorLift_zero]
      · intro t
        have hzero : ∀ i : Fin d, t.deg i = 0 := by
          intro i
          have haux : ∀ (l : List (Fin d)), (l.map t.deg).sum = 0 → ∀ j ∈ l, t.deg j = 0 := by
            intro l hs j hj; induction l with
            | nil => cases hj
            | cons x xs ih =>
              simp only [List.map_cons, List.sum_cons] at hs
              rcases List.mem_cons.mp hj with rfl | hxs
              · omega
              · exact ih (by omega) hxs
          exact haux (List.finRange d) t.sum_eq i (List.mem_finRange i)
        have hcast_pure : ∀ (r : ℕ) (hr : 0 = r),
            castObj (tensorIndGChain T P) hr (tensorPure t) =
            tensorPure ⟨t.deg, t.sum_eq.trans hr, t.vec⟩ := by
          intro r hr; subst hr; rfl
        rw [hcast_pure (0 * d) (Nat.zero_mul d).symm]
        change (if h : ∀ i : Fin d, t.deg i = 0 then
            ((List.finRange d).map fun i => show k from hP.aug.toFun (castObj P (h i) (t.vec i))).prod
          else 0) = _
        rw [dif_pos hzero]; rfl
      · intro u v hu hv
        have hca : castObj (tensorIndGChain T P) (Nat.zero_mul d).symm (u + v) =
            (castObj (tensorIndGChain T P) (Nat.zero_mul d).symm u : TensorIndObj P d (0 * d)) +
            (castObj (tensorIndGChain T P) (Nat.zero_mul d).symm v : TensorIndObj P d (0 * d)) := by
          have hgen : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (a b : TensorIndObj P d n₁),
              castObj (tensorIndGChain T P) e (a + b) =
              (castObj (tensorIndGChain T P) e a : TensorIndObj P d n₂) +
              (castObj (tensorIndGChain T P) e b : TensorIndObj P d n₂) := by
            intro n₁ n₂ e a b; subst e; rfl
          exact hgen _ u v
        rw [hca]
        exact (cocycleTensorPow_add hP.aug _ _).trans (by rw [tensorIndAug_add, hu, hv])
      · intro r u hu
        have hcs : castObj (tensorIndGChain T P) (Nat.zero_mul d).symm (r • u) =
            r • (castObj (tensorIndGChain T P) (Nat.zero_mul d).symm u : TensorIndObj P d (0 * d)) := by
          have hgen : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (a : TensorIndObj P d n₁),
              castObj (tensorIndGChain T P) e (r • a) =
              r • (castObj (tensorIndGChain T P) e a : TensorIndObj P d n₂) := by
            intro n₁ n₂ e a; subst e; rfl
          exact hgen _ u
        rw [hcs]
        exact (cocycleTensorPow_smul hP.aug r _).trans (by rw [tensorIndAug_smul, hu])
    have h0 : cocycleTensorPow (n := 0) (d := d) hP.aug (castObj (tensorIndGChain T P) (Nat.zero_mul d).symm (Φ.toFun 0 x)) =
        tensorIndAug hP.aug (Φ.toFun 0 x) := h0_aug 0 rfl (Φ.toFun 0 x)
    rw [h0, Φ.lifts_aug]; rfl
  · intro P' hP' ψ hψ Φ Φ' n α' norm1 norm2 h1 h2
    let Φ_comp : ComparisonLift T P' Q hP'.aug hQ.aug :=
      { toFun := fun m x => tensorIndMap (d := d) ψ m (Φ.toFun m x)
        map_add := fun m x y => by rw [Φ.map_add, tensorIndMap_add]
        map_smul := fun m r x => by rw [Φ.map_smul, tensorIndMap_smul]
        map_act := fun m g x => by rw [Φ.map_act, tensorIndMap_act]
        comm := fun m x => by rw [tensorIndMap_diff, Φ.comm]
        lifts_aug := fun x => by
          have haug_ψ : ∀ y : TensorIndObj P d 0,
              tensorIndAug (d := d) hP'.aug (tensorIndMap (d := d) ψ 0 y) = tensorIndAug (d := d) hP.aug y := by
            intro y
            refine tensorInd_ind (P := fun y =>
              tensorIndAug (d := d) hP'.aug (tensorIndMap (d := d) ψ 0 y) = tensorIndAug (d := d) hP.aug y)
              ?_ ?_ ?_ ?_ y
            · rw [tensorIndMap, tensorLift_zero, tensorIndAug, tensorLift_zero, tensorIndAug, tensorLift_zero]
            · intro t
              change ((List.finRange d).map fun i =>
                  show k from hP'.aug.toFun (castObj P' _ ((ψ.f (t.deg i)).toFun (t.vec i)))).prod =
                ((List.finRange d).map fun i => show k from hP.aug.toFun (castObj P _ (t.vec i))).prod
              congr 1; refine List.map_congr_left fun i _ => ?_
              have hcast_ψ : ∀ {n₁ n₂ : ℕ} (e : n₁ = n₂) (u : (P.obj n₁).carrier),
                  castObj P' e ((ψ.f n₁).toFun u) = (ψ.f n₂).toFun (castObj P e u) := by
                intro n₁ n₂ e u; subst e; rfl
              rw [hcast_ψ, hψ]
            · intro u v hu hv; rw [tensorIndMap_add, tensorIndAug_add, tensorIndAug_add, hu, hv]
            · intro r u hu; rw [tensorIndMap_smul, tensorIndAug_smul, tensorIndAug_smul, hu]
          rw [haug_ψ, Φ.lifts_aug] }
    refine evensNorm_indep_lift hP' hQ Φ_comp Φ' α' norm1 norm2 (fun x => ?_) h2
    rw [h1 x]
    unfold evensNormFun
    exact cocycleTensorPow_comp_tensorIndMap ψ α'.map (Φ.toFun (n * d) x)

/-! ### 7. Part 4: Concrete `ℤ`-Witness on `C_2 ≤ C_4` & Final Assembly -/

private def c4_0 : C4 := ⟨⟨0, by decide⟩⟩
private def c4_1 : C4 := ⟨⟨1, by decide⟩⟩
private def c4_2 : C4 := ⟨⟨2, by decide⟩⟩
private def c4_3 : C4 := ⟨⟨3, by decide⟩⟩

private def h2_0 : HSub subC2 := ⟨c4_0, Or.inl rfl⟩
private def h2_1 : HSub subC2 := ⟨c4_2, Or.inr rfl⟩

private theorem c4_eq_iff (a b : C4) : a = b ↔ a.val.val = b.val.val :=
  ⟨fun h => congrArg (fun c : C4 => c.val.val) h,
   fun h => by cases a with | mk av => cases b with | mk bv => cases av; cases bv; simp at h; subst h; rfl⟩

private theorem c4_cases (g : C4) : g = c4_0 ∨ g = c4_1 ∨ g = c4_2 ∨ g = c4_3 := by
  have hlt := g.val.isLt
  have h : g.val.val = 0 ∨ g.val.val = 1 ∨ g.val.val = 2 ∨ g.val.val = 3 := by omega
  rcases h with h | h | h | h
  · left; exact (c4_eq_iff g c4_0).mpr h
  · right; left; exact (c4_eq_iff g c4_1).mpr h
  · right; right; left; exact (c4_eq_iff g c4_2).mpr h
  · right; right; right; exact (c4_eq_iff g c4_3).mpr h

private theorem hsubC2_cases (h : HSub subC2) : h = h2_0 ∨ h = h2_1 := by
  rcases h.2 with hh | hh
  · left; exact Subtype.ext ((c4_eq_iff h.1 c4_0).mpr hh)
  · right; exact Subtype.ext ((c4_eq_iff h.1 c4_2).mpr hh)

private def deltaC2 (a : HSub subC2) : (RegGMod (HSub subC2)).carrier :=
  fun x => if x.1.val.val = a.1.val.val then 1 else 0

private def deltaC4 (a : C4) : (RegGMod C4).carrier :=
  fun x => if x.val.val = a.val.val then 1 else 0

private theorem regC2_act_delta (g a : HSub subC2) :
    (RegGMod (HSub subC2)).act g (deltaC2 a) = deltaC2 (g * a) := by
  funext x
  change (if (g⁻¹ * x).1.val.val = a.1.val.val then (1 : ℤ) else 0) =
    if x.1.val.val = (g * a).1.val.val then 1 else 0
  rcases hsubC2_cases g with rfl | rfl <;> rcases hsubC2_cases a with rfl | rfl <;>
    rcases hsubC2_cases x with rfl | rfl <;> rfl

private theorem regC4_act_delta (g a : C4) :
    (RegGMod C4).act g (deltaC4 a) = deltaC4 (g * a) := by
  funext x
  change (if (g⁻¹ * x).val.val = a.val.val then (1 : ℤ) else 0) =
    if x.val.val = (g * a).val.val then 1 else 0
  rcases c4_cases g with rfl | rfl | rfl | rfl <;> rcases c4_cases a with rfl | rfl | rfl | rfl <;>
    rcases c4_cases x with rfl | rfl | rfl | rfl <;> rfl

private abbrev zsmulE {G : Type} [Group G] (E : GMod ℤ G) (r : ℤ) (x : E.carrier) : E.carrier :=
  @HSMul.hSMul ℤ E.carrier E.carrier (@instHSMul ℤ E.carrier E.module.toSMul) r x

private theorem zsmulE_add_smul {G : Type} [Group G] (E : GMod ℤ G) (r s : ℤ) (x : E.carrier) :
    zsmulE E (r + s) x = zsmulE E r x + zsmulE E s x :=
  E.module.add_smul r s x

private theorem zsmulE_smul_add {G : Type} [Group G] (E : GMod ℤ G) (r : ℤ) (x y : E.carrier) :
    zsmulE E r (x + y) = zsmulE E r x + zsmulE E r y :=
  E.module.smul_add r x y

private theorem zsmulE_mul_smul {G : Type} [Group G] (E : GMod ℤ G) (r s : ℤ) (x : E.carrier) :
    zsmulE E (r * s) x = zsmulE E r (zsmulE E s x) :=
  E.module.mul_smul r s x

private theorem zsmulE_act {G : Type} [Group G] (E : GMod ℤ G) (g : G) (r : ℤ) (x : E.carrier) :
    E.act g (zsmulE E r x) = zsmulE E r (E.act g x) :=
  E.act_smul g r x

private theorem zsmulE_map {G : Type} [Group G] {M N : GMod ℤ G} (f : GLinearMap M N) (r : ℤ) (x : M.carrier) :
    f.toFun (zsmulE M r x) = zsmulE N r (f.toFun x) :=
  f.map_smul r x

private theorem isGProj_regC2 : IsGProj (RegGMod (HSub subC2)) := by
  intro E B π hπ f
  rcases hπ (f.toFun (deltaC2 h2_0)) with ⟨e₀, he₀⟩
  let g : GLinearMap (RegGMod (HSub subC2)) E :=
    { toFun := fun u => zsmulE E (u h2_0) e₀ + zsmulE E (u h2_1) (E.act h2_1 e₀)
      map_add := fun u v => by
        change zsmulE E (u h2_0 + v h2_0) e₀ + zsmulE E (u h2_1 + v h2_1) (E.act h2_1 e₀) =
          (zsmulE E (u h2_0) e₀ + zsmulE E (u h2_1) (E.act h2_1 e₀)) +
          (zsmulE E (v h2_0) e₀ + zsmulE E (v h2_1) (E.act h2_1 e₀))
        rw [zsmulE_add_smul, zsmulE_add_smul]; abel
      map_smul := fun r u => by
        change zsmulE E (r * u h2_0) e₀ + zsmulE E (r * u h2_1) (E.act h2_1 e₀) =
          zsmulE E r (zsmulE E (u h2_0) e₀ + zsmulE E (u h2_1) (E.act h2_1 e₀))
        rw [zsmulE_smul_add, zsmulE_mul_smul, zsmulE_mul_smul]
      map_act := fun a u => by
        let u0 : ℤ := u h2_0; let u1 : ℤ := u h2_1
        rcases hsubC2_cases a with rfl | rfl
        · have h1 : h2_0 = (1 : HSub subC2) := rfl
          have k0 : h2_0⁻¹ * h2_0 = h2_0 := rfl
          have k1 : h2_0⁻¹ * h2_1 = h2_1 := rfl
          change zsmulE E (u (h2_0⁻¹ * h2_0)) e₀ + zsmulE E (u (h2_0⁻¹ * h2_1)) (E.act h2_1 e₀) =
            E.act h2_0 (zsmulE E u0 e₀ + zsmulE E u1 (E.act h2_1 e₀))
          rw [k0, k1]
          change zsmulE E u0 e₀ + zsmulE E u1 (E.act h2_1 e₀) =
            E.act h2_0 (zsmulE E u0 e₀ + zsmulE E u1 (E.act h2_1 e₀))
          rw [h1, E.act_one]
        · have h1 : h2_1⁻¹ * h2_0 = h2_1 := rfl
          have h2 : h2_1⁻¹ * h2_1 = h2_0 := rfl
          have h3 : h2_1 * h2_1 = (1 : HSub subC2) := rfl
          change zsmulE E (u (h2_1⁻¹ * h2_0)) e₀ + zsmulE E (u (h2_1⁻¹ * h2_1)) (E.act h2_1 e₀) =
            E.act h2_1 (zsmulE E u0 e₀ + zsmulE E u1 (E.act h2_1 e₀))
          rw [h1, h2]
          change zsmulE E u1 e₀ + zsmulE E u0 (E.act h2_1 e₀) =
            E.act h2_1 (zsmulE E u0 e₀ + zsmulE E u1 (E.act h2_1 e₀))
          rw [E.act_add, zsmulE_act, zsmulE_act, ← E.act_mul, h3, E.act_one, add_comm] }
  refine ⟨g, fun u => ?_⟩
  let u0 : ℤ := u h2_0; let u1 : ℤ := u h2_1
  have hu : u = zsmulE (RegGMod (HSub subC2)) u0 (deltaC2 h2_0) +
      zsmulE (RegGMod (HSub subC2)) u1 (deltaC2 h2_1) := by
    funext x
    rcases hsubC2_cases x with rfl | rfl
    · change u0 = u0 * 1 + u1 * 0; ring
    · change u1 = u0 * 0 + u1 * 1; ring
  conv_rhs => rw [hu]
  rw [f.map_add, zsmulE_map, zsmulE_map]
  have hd1 : deltaC2 h2_1 = (RegGMod (HSub subC2)).act h2_1 (deltaC2 h2_0) := by
    rw [regC2_act_delta]; rfl
  rw [hd1, f.map_act, ← he₀]
  change π.toFun (zsmulE E u0 e₀ + zsmulE E u1 (E.act h2_1 e₀)) =
    zsmulE B u0 (π.toFun e₀) + zsmulE B u1 (B.act h2_1 (π.toFun e₀))
  rw [π.map_add, zsmulE_map, zsmulE_map, π.map_act]

private def regC4Map {E : GMod ℤ C4} (e₀ : E.carrier) : GLinearMap (RegGMod C4) E where
  toFun u :=
    zsmulE E (u c4_0) e₀ + zsmulE E (u c4_1) (E.act c4_1 e₀) +
    zsmulE E (u c4_2) (E.act c4_2 e₀) + zsmulE E (u c4_3) (E.act c4_3 e₀)
  map_add u v := by
    change zsmulE E (u c4_0 + v c4_0) e₀ + zsmulE E (u c4_1 + v c4_1) (E.act c4_1 e₀) +
      zsmulE E (u c4_2 + v c4_2) (E.act c4_2 e₀) + zsmulE E (u c4_3 + v c4_3) (E.act c4_3 e₀) = _
    rw [zsmulE_add_smul, zsmulE_add_smul, zsmulE_add_smul, zsmulE_add_smul]; abel
  map_smul r u := by
    change zsmulE E (r * u c4_0) e₀ + zsmulE E (r * u c4_1) (E.act c4_1 e₀) +
      zsmulE E (r * u c4_2) (E.act c4_2 e₀) + zsmulE E (r * u c4_3) (E.act c4_3 e₀) =
      zsmulE E r (zsmulE E (u c4_0) e₀ + zsmulE E (u c4_1) (E.act c4_1 e₀) +
        zsmulE E (u c4_2) (E.act c4_2 e₀) + zsmulE E (u c4_3) (E.act c4_3 e₀))
    rw [zsmulE_smul_add, zsmulE_smul_add, zsmulE_smul_add,
        zsmulE_mul_smul, zsmulE_mul_smul, zsmulE_mul_smul, zsmulE_mul_smul]
  map_act a u := by
    let u0 : ℤ := u c4_0; let u1 : ℤ := u c4_1; let u2 : ℤ := u c4_2; let u3 : ℤ := u c4_3
    rcases c4_cases a with rfl | rfl | rfl | rfl
    · have h1 : c4_0 = (1 : C4) := rfl
      have k0 : c4_0⁻¹ * c4_0 = c4_0 := rfl
      have k1 : c4_0⁻¹ * c4_1 = c4_1 := rfl
      have k2 : c4_0⁻¹ * c4_2 = c4_2 := rfl
      have k3 : c4_0⁻¹ * c4_3 = c4_3 := rfl
      change zsmulE E (u (c4_0⁻¹ * c4_0)) e₀ + zsmulE E (u (c4_0⁻¹ * c4_1)) (E.act c4_1 e₀) +
        zsmulE E (u (c4_0⁻¹ * c4_2)) (E.act c4_2 e₀) + zsmulE E (u (c4_0⁻¹ * c4_3)) (E.act c4_3 e₀) =
        E.act c4_0 (zsmulE E u0 e₀ + zsmulE E u1 (E.act c4_1 e₀) +
          zsmulE E u2 (E.act c4_2 e₀) + zsmulE E u3 (E.act c4_3 e₀))
      rw [k0, k1, k2, k3]
      change zsmulE E u0 e₀ + zsmulE E u1 (E.act c4_1 e₀) +
        zsmulE E u2 (E.act c4_2 e₀) + zsmulE E u3 (E.act c4_3 e₀) =
        E.act c4_0 (zsmulE E u0 e₀ + zsmulE E u1 (E.act c4_1 e₀) +
          zsmulE E u2 (E.act c4_2 e₀) + zsmulE E u3 (E.act c4_3 e₀))
      rw [h1, E.act_one]
    · have h0 : c4_1⁻¹ * c4_0 = c4_3 := rfl
      have h1 : c4_1⁻¹ * c4_1 = c4_0 := rfl
      have h2 : c4_1⁻¹ * c4_2 = c4_1 := rfl
      have h3 : c4_1⁻¹ * c4_3 = c4_2 := rfl
      have m1 : c4_1 * c4_1 = c4_2 := rfl
      have m2 : c4_1 * c4_2 = c4_3 := rfl
      have m3 : c4_1 * c4_3 = (1 : C4) := rfl
      change zsmulE E (u (c4_1⁻¹ * c4_0)) e₀ + zsmulE E (u (c4_1⁻¹ * c4_1)) (E.act c4_1 e₀) +
        zsmulE E (u (c4_1⁻¹ * c4_2)) (E.act c4_2 e₀) + zsmulE E (u (c4_1⁻¹ * c4_3)) (E.act c4_3 e₀) =
        E.act c4_1 (zsmulE E u0 e₀ + zsmulE E u1 (E.act c4_1 e₀) +
          zsmulE E u2 (E.act c4_2 e₀) + zsmulE E u3 (E.act c4_3 e₀))
      rw [h0, h1, h2, h3]
      change zsmulE E u3 e₀ + zsmulE E u0 (E.act c4_1 e₀) +
        zsmulE E u1 (E.act c4_2 e₀) + zsmulE E u2 (E.act c4_3 e₀) =
        E.act c4_1 (zsmulE E u0 e₀ + zsmulE E u1 (E.act c4_1 e₀) +
          zsmulE E u2 (E.act c4_2 e₀) + zsmulE E u3 (E.act c4_3 e₀))
      rw [E.act_add, E.act_add, E.act_add,
          zsmulE_act, zsmulE_act, zsmulE_act, zsmulE_act,
          ← E.act_mul, ← E.act_mul, ← E.act_mul, m1, m2, m3, E.act_one]
      abel
    · have h0 : c4_2⁻¹ * c4_0 = c4_2 := rfl
      have h1 : c4_2⁻¹ * c4_1 = c4_3 := rfl
      have h2 : c4_2⁻¹ * c4_2 = c4_0 := rfl
      have h3 : c4_2⁻¹ * c4_3 = c4_1 := rfl
      have m1 : c4_2 * c4_1 = c4_3 := rfl
      have m2 : c4_2 * c4_2 = (1 : C4) := rfl
      have m3 : c4_2 * c4_3 = c4_1 := rfl
      change zsmulE E (u (c4_2⁻¹ * c4_0)) e₀ + zsmulE E (u (c4_2⁻¹ * c4_1)) (E.act c4_1 e₀) +
        zsmulE E (u (c4_2⁻¹ * c4_2)) (E.act c4_2 e₀) + zsmulE E (u (c4_2⁻¹ * c4_3)) (E.act c4_3 e₀) =
        E.act c4_2 (zsmulE E u0 e₀ + zsmulE E u1 (E.act c4_1 e₀) +
          zsmulE E u2 (E.act c4_2 e₀) + zsmulE E u3 (E.act c4_3 e₀))
      rw [h0, h1, h2, h3]
      change zsmulE E u2 e₀ + zsmulE E u3 (E.act c4_1 e₀) +
        zsmulE E u0 (E.act c4_2 e₀) + zsmulE E u1 (E.act c4_3 e₀) =
        E.act c4_2 (zsmulE E u0 e₀ + zsmulE E u1 (E.act c4_1 e₀) +
          zsmulE E u2 (E.act c4_2 e₀) + zsmulE E u3 (E.act c4_3 e₀))
      rw [E.act_add, E.act_add, E.act_add,
          zsmulE_act, zsmulE_act, zsmulE_act, zsmulE_act,
          ← E.act_mul, ← E.act_mul, ← E.act_mul, m1, m2, m3, E.act_one]
      abel
    · have h0 : c4_3⁻¹ * c4_0 = c4_1 := rfl
      have h1 : c4_3⁻¹ * c4_1 = c4_2 := rfl
      have h2 : c4_3⁻¹ * c4_2 = c4_3 := rfl
      have h3 : c4_3⁻¹ * c4_3 = c4_0 := rfl
      have m1 : c4_3 * c4_1 = (1 : C4) := rfl
      have m2 : c4_3 * c4_2 = c4_1 := rfl
      have m3 : c4_3 * c4_3 = c4_2 := rfl
      change zsmulE E (u (c4_3⁻¹ * c4_0)) e₀ + zsmulE E (u (c4_3⁻¹ * c4_1)) (E.act c4_1 e₀) +
        zsmulE E (u (c4_3⁻¹ * c4_2)) (E.act c4_2 e₀) + zsmulE E (u (c4_3⁻¹ * c4_3)) (E.act c4_3 e₀) =
        E.act c4_3 (zsmulE E u0 e₀ + zsmulE E u1 (E.act c4_1 e₀) +
          zsmulE E u2 (E.act c4_2 e₀) + zsmulE E u3 (E.act c4_3 e₀))
      rw [h0, h1, h2, h3]
      change zsmulE E u1 e₀ + zsmulE E u2 (E.act c4_1 e₀) +
        zsmulE E u3 (E.act c4_2 e₀) + zsmulE E u0 (E.act c4_3 e₀) =
        E.act c4_3 (zsmulE E u0 e₀ + zsmulE E u1 (E.act c4_1 e₀) +
          zsmulE E u2 (E.act c4_2 e₀) + zsmulE E u3 (E.act c4_3 e₀))
      rw [E.act_add, E.act_add, E.act_add,
          zsmulE_act, zsmulE_act, zsmulE_act, zsmulE_act,
          ← E.act_mul, ← E.act_mul, ← E.act_mul, m1, m2, m3, E.act_one]
      abel

private theorem regC4Map_delta0 {E : GMod ℤ C4} (e₀ : E.carrier) :
    (regC4Map e₀).toFun (deltaC4 c4_0) = e₀ := by
  change zsmulE E 1 e₀ + zsmulE E 0 (E.act c4_1 e₀) +
    zsmulE E 0 (E.act c4_2 e₀) + zsmulE E 0 (E.act c4_3 e₀) = e₀
  rw [show zsmulE E 1 e₀ = e₀ from E.module.one_smul e₀,
      show zsmulE E 0 (E.act c4_1 e₀) = 0 from E.module.zero_smul _,
      show zsmulE E 0 (E.act c4_2 e₀) = 0 from E.module.zero_smul _,
      show zsmulE E 0 (E.act c4_3 e₀) = 0 from E.module.zero_smul _]
  abel

private theorem regC4_eq_of_delta0 {E : GMod ℤ C4} (f₁ f₂ : GLinearMap (RegGMod C4) E)
    (h : f₁.toFun (deltaC4 c4_0) = f₂.toFun (deltaC4 c4_0)) : ∀ u, f₁.toFun u = f₂.toFun u := by
  intro u
  let u0 : ℤ := u c4_0; let u1 : ℤ := u c4_1; let u2 : ℤ := u c4_2; let u3 : ℤ := u c4_3
  have hu : u = zsmulE (RegGMod C4) u0 (deltaC4 c4_0) + zsmulE (RegGMod C4) u1 (deltaC4 c4_1) +
      zsmulE (RegGMod C4) u2 (deltaC4 c4_2) + zsmulE (RegGMod C4) u3 (deltaC4 c4_3) := by
    funext x
    rcases c4_cases x with rfl | rfl | rfl | rfl
    · change u0 = u0 * 1 + u1 * 0 + u2 * 0 + u3 * 0; ring
    · change u1 = u0 * 0 + u1 * 1 + u2 * 0 + u3 * 0; ring
    · change u2 = u0 * 0 + u1 * 0 + u2 * 1 + u3 * 0; ring
    · change u3 = u0 * 0 + u1 * 0 + u2 * 0 + u3 * 1; ring
  rw [hu]
  rw [f₁.map_add, f₁.map_add, f₁.map_add, zsmulE_map, zsmulE_map, zsmulE_map, zsmulE_map]
  rw [f₂.map_add, f₂.map_add, f₂.map_add, zsmulE_map, zsmulE_map, zsmulE_map, zsmulE_map]
  have hd1 : deltaC4 c4_1 = (RegGMod C4).act c4_1 (deltaC4 c4_0) := by rw [regC4_act_delta]; rfl
  have hd2 : deltaC4 c4_2 = (RegGMod C4).act c4_2 (deltaC4 c4_0) := by rw [regC4_act_delta]; rfl
  have hd3 : deltaC4 c4_3 = (RegGMod C4).act c4_3 (deltaC4 c4_0) := by rw [regC4_act_delta]; rfl
  rw [hd1, hd2, hd3, f₁.map_act, f₁.map_act, f₁.map_act, f₂.map_act, f₂.map_act, f₂.map_act, h]

private theorem isGProj_regC4 : IsGProj (RegGMod C4) := by
  intro E B π hπ f
  rcases hπ (f.toFun (deltaC4 c4_0)) with ⟨e₀, he₀⟩
  refine ⟨regC4Map e₀, regC4_eq_of_delta0 (π.comp (regC4Map e₀)) f ?_⟩
  change π.toFun ((regC4Map e₀).toFun (deltaC4 c4_0)) = f.toFun (deltaC4 c4_0)
  rw [regC4Map_delta0, he₀]

private def isKSplitProjRes_resC2 : IsKSplitProjRes resC2 (TrivialGMod ℤ (HSub subC2)) where
  proj _ := isGProj_regC2
  aug := augC2
  aug_surj c := by
    let c' : ℤ := c
    refine ⟨c' • deltaC2 h2_0, ?_⟩
    change c' * 1 + c' * 0 = c'; ring
  exact_zero f := by
    constructor
    · intro hf
      refine ⟨(f h2_1) • deltaC2 h2_0, ?_⟩
      funext x
      rcases hsubC2_cases x with rfl | rfl
      · change (f h2_1) * 0 - (f h2_1) * 1 = f h2_0
        have : f h2_0 + f h2_1 = 0 := hf
        omega
      · change (f h2_1) * 1 - (f h2_1) * 0 = f h2_1; ring
    · rintro ⟨g, rfl⟩
      change (g (h2_1 * h2_0) - g h2_0) + (g (h2_1 * h2_1) - g h2_1) = 0
      have h1 : h2_1 * h2_0 = h2_1 := rfl
      have h2 : h2_1 * h2_1 = h2_0 := rfl
      rw [h1, h2]; ring
  exact_succ n f := by
    constructor
    · intro hf
      refine ⟨(f h2_1) • deltaC2 h2_0, ?_⟩
      funext x
      have hf0 := congrFun hf h2_0
      have h1 : h2_1 * h2_0 = h2_1 := rfl
      by_cases hn : n % 2 = 0
      · have hn1 : (n + 1) % 2 ≠ 0 := by omega
        change (if n % 2 = 0 then f (h2_1 * h2_0) - f h2_0 else f (h2_1 * h2_0) + f h2_0) = 0 at hf0
        rw [h1, if_pos hn] at hf0
        rcases hsubC2_cases x with rfl | rfl
        · change (if (n + 1) % 2 = 0 then _ else (f h2_1) * 0 + (f h2_1) * 1) = f h2_0
          rw [if_neg hn1]; omega
        · change (if (n + 1) % 2 = 0 then _ else (f h2_1) * 1 + (f h2_1) * 0) = f h2_1
          rw [if_neg hn1]; ring
      · have hn1 : (n + 1) % 2 = 0 := by omega
        change (if n % 2 = 0 then f (h2_1 * h2_0) - f h2_0 else f (h2_1 * h2_0) + f h2_0) = 0 at hf0
        rw [h1, if_neg hn] at hf0
        rcases hsubC2_cases x with rfl | rfl
        · change (if (n + 1) % 2 = 0 then (f h2_1) * 0 - (f h2_1) * 1 else _) = f h2_0
          rw [if_pos hn1]; omega
        · change (if (n + 1) % 2 = 0 then (f h2_1) * 1 - (f h2_1) * 0 else _) = f h2_1
          rw [if_pos hn1]; ring
    · rintro ⟨g, rfl⟩
      exact resC2.d_sq n g
  sec c := (show ℤ from c) • deltaC2 h2_0
  sec_add c₁ c₂ := by
    let a : ℤ := c₁; let b : ℤ := c₂
    funext x; change (a + b) * _ = a * _ + b * _; ring
  sec_smul r c := by
    let a : ℤ := c
    funext x; change (r * a) * _ = r * (a * _); ring
  aug_sec c := by
    let a : ℤ := c
    change a * 1 + a * 0 = a; ring
  contr _ f := (-(f h2_1)) • deltaC2 h2_0
  contr_add _ f₁ f₂ := by funext x; change (-(f₁ h2_1 + f₂ h2_1)) * _ = -(f₁ h2_1) * _ + -(f₂ h2_1) * _; ring
  contr_smul _ r f := by funext x; change (-(r * f h2_1)) * _ = r * (-(f h2_1) * _); ring
  contr_zero f := by
    funext x
    rcases hsubC2_cases x with rfl | rfl
    · change (f h2_0 + f h2_1) * 1 - f h2_0 = (-(f h2_1)) * 0 - (-(f h2_1)) * 1; ring
    · change (f h2_0 + f h2_1) * 0 - f h2_1 = (-(f h2_1)) * 1 - (-(f h2_1)) * 0; ring
  contr_succ n f := by
    funext x
    have h2 : h2_1 * h2_1 = h2_0 := rfl
    by_cases hn : n % 2 = 0
    · have hn1 : (n + 1) % 2 ≠ 0 := by omega
      rcases hsubC2_cases x with rfl | rfl
      · change -(f h2_0) =
          (if (n + 1) % 2 = 0 then _ else (-(f h2_1)) * 0 + (-(f h2_1)) * 1) +
          (-(if n % 2 = 0 then f (h2_1 * h2_1) - f h2_1 else _) * 1)
        rw [if_neg hn1, if_pos hn, h2]; ring
      · change -(f h2_1) =
          (if (n + 1) % 2 = 0 then _ else (-(f h2_1)) * 1 + (-(f h2_1)) * 0) +
          (-(if n % 2 = 0 then f (h2_1 * h2_1) - f h2_1 else _) * 0)
        rw [if_neg hn1, if_pos hn]; ring
    · have hn1 : (n + 1) % 2 = 0 := by omega
      rcases hsubC2_cases x with rfl | rfl
      · change -(f h2_0) =
          (if (n + 1) % 2 = 0 then (-(f h2_1)) * 0 - (-(f h2_1)) * 1 else _) +
          (-(if n % 2 = 0 then _ else f (h2_1 * h2_1) + f h2_1) * 1)
        rw [if_pos hn1, if_neg hn, h2]; ring
      · change -(f h2_1) =
          (if (n + 1) % 2 = 0 then (-(f h2_1)) * 1 - (-(f h2_1)) * 0 else _) +
          (-(if n % 2 = 0 then _ else f (h2_1 * h2_1) + f h2_1) * 0)
        rw [if_pos hn1, if_neg hn]; ring

private def isProjRes_resC4 : IsProjRes resC4 (TrivialGMod ℤ C4) where
  proj _ := isGProj_regC4
  aug := augC4
  aug_surj c := by
    let c' : ℤ := c
    refine ⟨c' • deltaC4 c4_0, ?_⟩
    change c' * 1 + c' * 0 + c' * 0 + c' * 0 = c'; ring
  exact_zero f := by
    constructor
    · intro hf
      let g : C4 → ℤ := fun x =>
        if x.val.val = 0 then 0
        else if x.val.val = 1 then f c4_0
        else if x.val.val = 2 then f c4_0 + f c4_1
        else f c4_0 + f c4_1 + f c4_2
      refine ⟨g, ?_⟩
      funext x
      have hsum : f c4_0 + f c4_1 + f c4_2 + f c4_3 = 0 := hf
      have hg0 : g c4_0 = 0 := rfl
      have hg1 : g c4_1 = f c4_0 := rfl
      have hg2 : g c4_2 = f c4_0 + f c4_1 := rfl
      have hg3 : g c4_3 = f c4_0 + f c4_1 + f c4_2 := rfl
      rcases c4_cases x with rfl | rfl | rfl | rfl
      · change g c4_1 - g c4_0 = f c4_0; rw [hg1, hg0]; omega
      · change g c4_2 - g c4_1 = f c4_1; rw [hg2, hg1]; omega
      · change g c4_3 - g c4_2 = f c4_2; rw [hg3, hg2]; omega
      · change g c4_0 - g c4_3 = f c4_3; rw [hg0, hg3]; omega
    · rintro ⟨g, rfl⟩
      change (g c4_1 - g c4_0) + (g c4_2 - g c4_1) + (g c4_3 - g c4_2) + (g c4_0 - g c4_3) = 0
      ring
  exact_succ n f := by
    constructor
    · intro hf
      by_cases hn : n % 2 = 0
      · have hn1 : (n + 1) % 2 ≠ 0 := by omega
        have hf0 := congrFun hf c4_0
        have hf1 := congrFun hf c4_1
        have hf2 := congrFun hf c4_2
        change (if n % 2 = 0 then f c4_1 - f c4_0 else _) = 0 at hf0
        change (if n % 2 = 0 then f c4_2 - f c4_1 else _) = 0 at hf1
        change (if n % 2 = 0 then f c4_3 - f c4_2 else _) = 0 at hf2
        rw [if_pos hn] at hf0 hf1 hf2
        refine ⟨(f c4_0) • deltaC4 c4_0, ?_⟩
        funext x
        rcases c4_cases x with rfl | rfl | rfl | rfl
        · change (if (n + 1) % 2 = 0 then _ else f c4_0 * 1 + f c4_0 * 0 + f c4_0 * 0 + f c4_0 * 0) = f c4_0
          rw [if_neg hn1]; omega
        · change (if (n + 1) % 2 = 0 then _ else f c4_0 * 0 + f c4_0 * 0 + f c4_0 * 0 + f c4_0 * 1) = f c4_1
          rw [if_neg hn1]; omega
        · change (if (n + 1) % 2 = 0 then _ else f c4_0 * 0 + f c4_0 * 0 + f c4_0 * 1 + f c4_0 * 0) = f c4_2
          rw [if_neg hn1]; omega
        · change (if (n + 1) % 2 = 0 then _ else f c4_0 * 0 + f c4_0 * 1 + f c4_0 * 0 + f c4_0 * 0) = f c4_3
          rw [if_neg hn1]; omega
      · have hn1 : (n + 1) % 2 = 0 := by omega
        have hf0 := congrFun hf c4_0
        change (if n % 2 = 0 then _ else f c4_0 + f c4_1 + f c4_2 + f c4_3) = 0 at hf0
        rw [if_neg hn] at hf0
        let g : C4 → ℤ := fun x =>
          if x.val.val = 0 then 0
          else if x.val.val = 1 then f c4_0
          else if x.val.val = 2 then f c4_0 + f c4_1
          else f c4_0 + f c4_1 + f c4_2
        have hg0 : g c4_0 = 0 := rfl
        have hg1 : g c4_1 = f c4_0 := rfl
        have hg2 : g c4_2 = f c4_0 + f c4_1 := rfl
        have hg3 : g c4_3 = f c4_0 + f c4_1 + f c4_2 := rfl
        refine ⟨g, ?_⟩
        funext x
        rcases c4_cases x with rfl | rfl | rfl | rfl
        · change (if (n + 1) % 2 = 0 then g c4_1 - g c4_0 else _) = f c4_0; rw [if_pos hn1, hg1, hg0]; omega
        · change (if (n + 1) % 2 = 0 then g c4_2 - g c4_1 else _) = f c4_1; rw [if_pos hn1, hg2, hg1]; omega
        · change (if (n + 1) % 2 = 0 then g c4_3 - g c4_2 else _) = f c4_2; rw [if_pos hn1, hg3, hg2]; omega
        · change (if (n + 1) % 2 = 0 then g c4_0 - g c4_3 else _) = f c4_3; rw [if_pos hn1, hg0, hg3]; omega
    · rintro ⟨g, rfl⟩
      exact resC4.d_sq n g

private theorem cohomRel_two_alphaC2 :
    CohomRel (alphaC2.add alphaC2) (Cocycle.zero resC2 (TrivialGMod ℤ (HSub subC2)) 2) := by
  refine ⟨augC2, fun f => ?_⟩
  change ((f h2_0 + f h2_1) + (f h2_0 + f h2_1)) + -0 =
    (f (h2_1 * h2_0) + f h2_0) + (f (h2_1 * h2_1) + f h2_1)
  have h1 : h2_1 * h2_0 = h2_1 := rfl
  have h2 : h2_1 * h2_1 = h2_0 := rfl
  rw [h1, h2]; ring

/-! #### Explicit Truncated Comparison Lift `Ψ_0 .. Ψ_4` for `C_2 ≤ C_4` -/

private theorem tensorTuple_ext {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}
    {C : GChainComplex k (HSub H)} {d m : ℕ} {t₁ t₂ : TensorTuple C d m}
    (hdeg : t₁.deg = t₂.deg)
    (hvec : ∀ i : Fin d, castObj C (congrFun hdeg i) (t₁.vec i) = t₂.vec i) :
    t₁ = t₂ := by
  cases t₁ with
  | mk deg₁ sum₁ vec₁ =>
    cases t₂ with
    | mk deg₂ sum₂ vec₂ =>
      dsimp only at hdeg hvec
      subst hdeg
      congr 1
      funext i
      exact hvec i

private theorem castObj_self {k : Type} [CommRing k] {G : Type} [Group G]
    (C : GChainComplex k G) {n : ℕ} (h : n = n) (x : (C.obj n).carrier) :
    castObj C h x = x := rfl

private def castInd {m₁ m₂ : ℕ} (hm : m₁ = m₂) (x : TensorIndObj resC2 2 m₁) :
    TensorIndObj resC2 2 m₂ :=
  castObj (tensorIndGChain transC2C4 resC2) hm x

private theorem castInd_self {m : ℕ} (hm : m = m) (x : TensorIndObj resC2 2 m) :
    castInd hm x = x := rfl

private theorem castInd_trans {m₁ m₂ m₃ : ℕ} (h1 : m₁ = m₂) (h2 : m₂ = m₃)
    (x : TensorIndObj resC2 2 m₁) :
    castInd h2 (castInd h1 x) = castInd (h1.trans h2) x := by
  subst h1; subst h2; rfl

private theorem castInd_pure {m₁ m₂ : ℕ} (hm : m₁ = m₂) (t : TensorTuple resC2 2 m₁) :
    castInd hm (tensorPure t) = tensorPure ⟨t.deg, t.sum_eq.trans hm, t.vec⟩ := by
  subst hm; rfl

private theorem tensorInd_neg_one_smul (m : ℕ) (x : TensorIndObj resC2 2 m) :
    zsmulE ((tensorIndGChain transC2C4 resC2).obj m) (-1 : ℤ) x = -x :=
  @neg_one_smul ℤ ((tensorIndGChain transC2C4 resC2).obj m).carrier _ _
    ((tensorIndGChain transC2C4 resC2).obj m).module x

private theorem tensorInd_one_smul (m : ℕ) (x : TensorIndObj resC2 2 m) :
    zsmulE ((tensorIndGChain transC2C4 resC2).obj m) (1 : ℤ) x = x :=
  ((tensorIndGChain transC2C4 resC2).obj m).module.one_smul x

private theorem tensorIndDiff_neg_Z (m : ℕ) (x : TensorIndObj resC2 2 (m + 1)) :
    tensorIndDiff resC2 m (-x) = -(tensorIndDiff resC2 m x) := by
  have h : tensorIndDiff resC2 m (zsmulE ((tensorIndGChain transC2C4 resC2).obj (m + 1)) (-1 : ℤ) x) =
      zsmulE ((tensorIndGChain transC2C4 resC2).obj m) (-1 : ℤ) (tensorIndDiff resC2 m x) :=
    tensorIndDiff_smul resC2 m (-1 : ℤ) x
  rw [tensorInd_neg_one_smul, tensorInd_neg_one_smul] at h
  exact h

private theorem tensorIndAct_neg_Z (m : ℕ) (g : C4) (x : TensorIndObj resC2 2 m) :
    tensorIndAct transC2C4 resC2 m g (-x) = -(tensorIndAct transC2C4 resC2 m g x) := by
  have h : tensorIndAct transC2C4 resC2 m g (zsmulE ((tensorIndGChain transC2C4 resC2).obj m) (-1 : ℤ) x) =
      zsmulE ((tensorIndGChain transC2C4 resC2).obj m) (-1 : ℤ) (tensorIndAct transC2C4 resC2 m g x) :=
    tensorIndAct_smul transC2C4 resC2 m g (-1 : ℤ) x
  rw [tensorInd_neg_one_smul, tensorInd_neg_one_smul] at h
  exact h

private def pureC2 (a b : ℕ) (u v : (RegGMod (HSub subC2)).carrier) : TensorIndObj resC2 2 (a + b) :=
  tensorPure (C := resC2) (d := 2) (m := a + b)
    { deg := fun i => if i.val = 0 then a else b
      sum_eq := by
        change (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map (fun i : Fin 2 => if i.val = 0 then a else b)).sum = a + b
        simp
      vec := fun i =>
        if h : i.val = 0 then
          castObj resC2 (show a = (if i.val = 0 then a else b) by simp [h]) u
        else
          castObj resC2 (show b = (if i.val = 0 then a else b) by simp [h]) v }

private def basisC2 (a b : ℕ) (h1 h2 : HSub subC2) : TensorIndObj resC2 2 (a + b) :=
  pureC2 a b (deltaC2 h1) (deltaC2 h2)

private theorem basisC2_act_c1 (a b : ℕ) (h1 h2 : HSub subC2) :
    tensorIndAct transC2C4 resC2 (a + b) c4_1 (basisC2 a b h1 h2) =
    zsmulE ((tensorIndGChain transC2C4 resC2).obj (a + b)) (if (a * b) % 2 = 0 then (1 : ℤ) else -1)
      (castInd (Nat.add_comm b a) (basisC2 b a (h2_1 * h2) h1)) := by
  have hks : koszulSign (transC2C4.perm c4_1) (fun i : Fin 2 => if i.val = 0 then a else b) =
      if (a * b) % 2 = 0 then (1 : ℤ) else -1 := by
    unfold koszulSign degSign
    change (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map fun i =>
      (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map fun j =>
        if i.val < j.val ∧ (transC2C4.perm c4_1 j).val < (transC2C4.perm c4_1 i).val then
          if ((if i.val = 0 then a else b) * (if j.val = 0 then a else b)) % 2 = 0 then (1 : ℤ) else -1
        else 1).prod).prod = _
    simp [transC2C4, c4_1]
  unfold basisC2 pureC2
  rw [castInd_pure]
  change zsmulE ((tensorIndGChain transC2C4 resC2).obj (a + b))
    (koszulSign (transC2C4.perm c4_1) (fun i : Fin 2 => if i.val = 0 then a else b)) (tensorPure _) = _
  rw [hks]
  congr 1; apply congrArg tensorPure
  refine tensorTuple_ext ?_ ?_
  · funext i
    have hp0 : transC2C4.perm c4_1⁻¹ 0 = 1 := by decide
    have hp1 : transC2C4.perm c4_1⁻¹ 1 = 0 := by decide
    match i with
    | ⟨0, _⟩ => simp [hp0]
    | ⟨1, _⟩ => simp [hp1]
  · intro i
    have hcast_eq : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : (resC2.obj n₁).carrier),
        castObj resC2 h u = u := by intro n₁ n₂ h u; subst h; rfl
    have hcast_reg : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : (RegGMod (HSub subC2)).carrier),
        castObj resC2 h u = u := by intro n₁ n₂ h u; subst h; rfl
    have hp0 : transC2C4.perm c4_1⁻¹ ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
    have hs0 : transC2C4.sub c4_1 ⟨1, by decide⟩ = h2_1 := by decide
    have hp1 : transC2C4.perm c4_1⁻¹ ⟨1, by decide⟩ = ⟨0, by decide⟩ := by decide
    have hs1 : transC2C4.sub c4_1 ⟨0, by decide⟩ = h2_0 := by decide
    match i with
    | ⟨0, _⟩ =>
      dsimp only
      rw [hcast_eq]
      simp only [hp0, hs0, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte]
      rw [hcast_reg, hcast_reg]
      exact regC2_act_delta h2_1 h2
    | ⟨1, _⟩ =>
      dsimp only
      rw [hcast_eq]
      simp only [hp1, hs1, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte]
      rw [hcast_reg, hcast_reg]
      have hact := regC2_act_delta h2_0 h1
      have hmul : h2_0 * h1 = h1 := by rcases hsubC2_cases h1 with rfl | rfl <;> rfl
      rw [hmul] at hact; exact hact

private theorem tensorInd_mul_smul (m : ℕ) (r s : ℤ) (u : TensorIndObj resC2 2 m) :
    zsmulE ((tensorIndGChain transC2C4 resC2).obj m) r
      (zsmulE ((tensorIndGChain transC2C4 resC2).obj m) s u) =
    zsmulE ((tensorIndGChain transC2C4 resC2).obj m) (r * s) u :=
  (zsmulE_mul_smul ((tensorIndGChain transC2C4 resC2).obj m) r s u).symm

private theorem basisC2_act_c2 (a b : ℕ) (h1 h2 : HSub subC2) :
    tensorIndAct transC2C4 resC2 (a + b) c4_2 (basisC2 a b h1 h2) =
    basisC2 a b (h2_1 * h1) (h2_1 * h2) := by
  have hc2 : c4_2 = c4_1 * c4_1 := rfl
  rw [hc2, tensorIndAct_mul, basisC2_act_c1]
  have hcast_act : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (g : C4) (u : TensorIndObj resC2 2 m₁),
      tensorIndAct transC2C4 resC2 m₂ g (castInd hm u) =
      castInd hm (tensorIndAct transC2C4 resC2 m₁ g u) := by
    intro m₁ m₂ hm g u; subst hm; rfl
  have hcast_smul : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (c : ℤ) (u : TensorIndObj resC2 2 m₁),
      castInd hm (zsmulE ((tensorIndGChain transC2C4 resC2).obj m₁) c u) =
      zsmulE ((tensorIndGChain transC2C4 resC2).obj m₂) c (castInd hm u) := by
    intro m₁ m₂ hm c u; subst hm; rfl
  let s1 : ℤ := if (a * b) % 2 = 0 then 1 else -1
  let w : TensorIndObj resC2 2 (a + b) :=
    castInd (Nat.add_comm b a) (basisC2 b a (h2_1 * h2) h1)
  have hsm : tensorIndAct transC2C4 resC2 (a + b) c4_1
      (zsmulE ((tensorIndGChain transC2C4 resC2).obj (a + b)) s1 w) =
      zsmulE ((tensorIndGChain transC2C4 resC2).obj (a + b)) s1
        (tensorIndAct transC2C4 resC2 (a + b) c4_1 w) :=
    tensorIndAct_smul transC2C4 resC2 (a + b) c4_1 s1 w
  refine hsm.trans ?_
  dsimp only [w]
  rw [hcast_act, basisC2_act_c1, hcast_smul, tensorInd_mul_smul, castInd_trans, castInd_self]
  have hsgn : s1 * (if (b * a) % 2 = 0 then (1 : ℤ) else -1) = 1 := by
    dsimp only [s1]; rw [Nat.mul_comm b a]; split_ifs <;> ring
  rw [hsgn, tensorInd_one_smul]

private theorem basisC2_act_c3 (a b : ℕ) (h1 h2 : HSub subC2) :
    tensorIndAct transC2C4 resC2 (a + b) c4_3 (basisC2 a b h1 h2) =
    zsmulE ((tensorIndGChain transC2C4 resC2).obj (a + b)) (if (a * b) % 2 = 0 then (1 : ℤ) else -1)
      (castInd (Nat.add_comm b a) (basisC2 b a h2 (h2_1 * h1))) := by
  have hc3 : c4_3 = c4_1 * c4_2 := rfl
  rw [hc3, tensorIndAct_mul, basisC2_act_c2, basisC2_act_c1]
  have h22 : h2_1 * (h2_1 * h2) = h2 := by rcases hsubC2_cases h2 with rfl | rfl <;> rfl
  rw [h22]

private theorem resC2_d_delta_even (n : ℕ) (hn : n % 2 = 0) (h : HSub subC2) :
    (resC2.d n).toFun (deltaC2 h) = deltaC2 (h2_1 * h) - deltaC2 h := by
  funext x
  change (if n % 2 = 0 then deltaC2 h (h2_1 * x) - deltaC2 h x else _) =
    deltaC2 (h2_1 * h) x - deltaC2 h x
  rw [if_pos hn]
  rcases hsubC2_cases h with rfl | rfl <;> rcases hsubC2_cases x with rfl | rfl <;> rfl

private theorem resC2_d_delta_odd (n : ℕ) (hn : n % 2 = 1) (h : HSub subC2) :
    (resC2.d n).toFun (deltaC2 h) = deltaC2 (h2_1 * h) + deltaC2 h := by
  funext x
  have hne : n % 2 ≠ 0 := by omega
  change (if n % 2 = 0 then _ else deltaC2 h (h2_1 * x) + deltaC2 h x) =
    deltaC2 (h2_1 * h) x + deltaC2 h x
  rw [if_neg hne]
  rcases hsubC2_cases h with rfl | rfl <;> rcases hsubC2_cases x with rfl | rfl <;> rfl

private theorem pureC2_add_left (a b : ℕ) (u₁ u₂ v : (RegGMod (HSub subC2)).carrier) :
    pureC2 a b (u₁ + u₂) v = pureC2 a b u₁ v + pureC2 a b u₂ v := by
  let deg : Fin 2 → ℕ := fun i => if i.val = 0 then a else b
  have hsum : ((List.finRange 2).map deg).sum = a + b := by
    change (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map deg).sum = a + b; simp [deg]
  let vec : ∀ i : Fin 2, (resC2.obj (deg i)).carrier :=
    fun i => if h : i.val = 0 then castObj resC2 (show a = deg i by dsimp [deg]; rw [if_pos h]) u₁
             else castObj resC2 (show b = deg i by dsimp [deg]; rw [if_neg h]) v
  have hrel := tensorPure_add (C := resC2) (d := 2) (m := a + b) deg hsum vec ⟨0, by decide⟩ u₁ u₂
  have hL : pureC2 a b (u₁ + u₂) v = tensorPure ⟨deg, hsum, depUpdate (M := fun n => (resC2.obj n).carrier) vec ⟨0, by decide⟩ (u₁ + u₂)⟩ := by
    unfold pureC2; apply congrArg tensorPure
    refine tensorTuple_ext rfl fun i => ?_; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hR1 : tensorPure ⟨deg, hsum, depUpdate (M := fun n => (resC2.obj n).carrier) vec ⟨0, by decide⟩ u₁⟩ = pureC2 a b u₁ v := by
    unfold pureC2; apply congrArg tensorPure
    refine tensorTuple_ext rfl fun i => ?_; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hR2 : tensorPure ⟨deg, hsum, depUpdate (M := fun n => (resC2.obj n).carrier) vec ⟨0, by decide⟩ u₂⟩ = pureC2 a b u₂ v := by
    unfold pureC2; apply congrArg tensorPure
    refine tensorTuple_ext rfl fun i => ?_; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  exact hL.trans (hrel.trans (congrArg₂ (· + ·) hR1 hR2))

private theorem pureC2_add_right (a b : ℕ) (u v₁ v₂ : (RegGMod (HSub subC2)).carrier) :
    pureC2 a b u (v₁ + v₂) = pureC2 a b u v₁ + pureC2 a b u v₂ := by
  let deg : Fin 2 → ℕ := fun i => if i.val = 0 then a else b
  have hsum : ((List.finRange 2).map deg).sum = a + b := by
    change (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map deg).sum = a + b; simp [deg]
  let vec : ∀ i : Fin 2, (resC2.obj (deg i)).carrier :=
    fun i => if h : i.val = 0 then castObj resC2 (show a = deg i by dsimp [deg]; rw [if_pos h]) u
             else castObj resC2 (show b = deg i by dsimp [deg]; rw [if_neg h]) v₁
  have hrel := tensorPure_add (C := resC2) (d := 2) (m := a + b) deg hsum vec ⟨1, by decide⟩ v₁ v₂
  have hL : pureC2 a b u (v₁ + v₂) = tensorPure ⟨deg, hsum, depUpdate (M := fun n => (resC2.obj n).carrier) vec ⟨1, by decide⟩ (v₁ + v₂)⟩ := by
    unfold pureC2; apply congrArg tensorPure
    refine tensorTuple_ext rfl fun i => ?_; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hR1 : tensorPure ⟨deg, hsum, depUpdate (M := fun n => (resC2.obj n).carrier) vec ⟨1, by decide⟩ v₁⟩ = pureC2 a b u v₁ := by
    unfold pureC2; apply congrArg tensorPure
    refine tensorTuple_ext rfl fun i => ?_; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hR2 : tensorPure ⟨deg, hsum, depUpdate (M := fun n => (resC2.obj n).carrier) vec ⟨1, by decide⟩ v₂⟩ = pureC2 a b u v₂ := by
    unfold pureC2; apply congrArg tensorPure
    refine tensorTuple_ext rfl fun i => ?_; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  exact hL.trans (hrel.trans (congrArg₂ (· + ·) hR1 hR2))

private theorem pureC2_neg_left (a b : ℕ) (u v : (RegGMod (HSub subC2)).carrier) :
    pureC2 a b (-u) v = -(pureC2 a b u v) := by
  have hrel := tensorPure_smul (C := resC2) (d := 2) (m := a + b)
    (fun i : Fin 2 => if i.val = 0 then a else b)
    (by change (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map (fun i : Fin 2 => if i.val = 0 then a else b)).sum = a + b; simp)
    (fun i => if h : i.val = 0 then castObj resC2 (show a = _ by simp [h]) u else castObj resC2 (show b = _ by simp [h]) v)
    ⟨0, by decide⟩ (-1 : ℤ) u
  have hsm_rhs : zsmulE ((tensorIndGChain transC2C4 resC2).obj (a + b)) (-1 : ℤ)
      (tensorPure (C := resC2) (d := 2) (m := a + b)
        { deg := fun i => if i.val = 0 then a else b
          sum_eq := by change (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map _).sum = a + b; simp
          vec := depUpdate (M := fun n => (resC2.obj n).carrier)
            (fun i => if h : i.val = 0 then castObj resC2 (show a = _ by simp [h]) u else castObj resC2 (show b = _ by simp [h]) v)
            ⟨0, by decide⟩ u }) = -(pureC2 a b u v) := by
    rw [tensorInd_neg_one_smul]; congr 1; unfold pureC2; apply congrArg tensorPure
    refine tensorTuple_ext rfl fun i => ?_; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hsm_lhs : pureC2 a b (-u) v = tensorPure (C := resC2) (d := 2) (m := a + b)
      { deg := fun i => if i.val = 0 then a else b
        sum_eq := by change (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map _).sum = a + b; simp
        vec := depUpdate (M := fun n => (resC2.obj n).carrier)
          (fun i => if h : i.val = 0 then castObj resC2 (show a = _ by simp [h]) u else castObj resC2 (show b = _ by simp [h]) v)
          ⟨0, by decide⟩ (zsmulE (resC2.obj a) (-1 : ℤ) u) } := by
    unfold pureC2; apply congrArg tensorPure
    refine tensorTuple_ext rfl fun i => ?_
    match i with
    | ⟨0, _⟩ =>
      exact (@neg_one_smul ℤ (resC2.obj a).carrier _ _ (resC2.obj a).module u).symm
    | ⟨1, _⟩ => rfl
  exact hsm_lhs.trans (hrel.trans hsm_rhs)

private theorem pureC2_neg_right (a b : ℕ) (u v : (RegGMod (HSub subC2)).carrier) :
    pureC2 a b u (-v) = -(pureC2 a b u v) := by
  have hrel := tensorPure_smul (C := resC2) (d := 2) (m := a + b)
    (fun i : Fin 2 => if i.val = 0 then a else b)
    (by change (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map (fun i : Fin 2 => if i.val = 0 then a else b)).sum = a + b; simp)
    (fun i => if h : i.val = 0 then castObj resC2 (show a = _ by simp [h]) u else castObj resC2 (show b = _ by simp [h]) v)
    ⟨1, by decide⟩ (-1 : ℤ) v
  have hsm_rhs : zsmulE ((tensorIndGChain transC2C4 resC2).obj (a + b)) (-1 : ℤ)
      (tensorPure (C := resC2) (d := 2) (m := a + b)
        { deg := fun i => if i.val = 0 then a else b
          sum_eq := by change (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map _).sum = a + b; simp
          vec := depUpdate (M := fun n => (resC2.obj n).carrier)
            (fun i => if h : i.val = 0 then castObj resC2 (show a = _ by simp [h]) u else castObj resC2 (show b = _ by simp [h]) v)
            ⟨1, by decide⟩ v }) = -(pureC2 a b u v) := by
    rw [tensorInd_neg_one_smul]; congr 1; unfold pureC2; apply congrArg tensorPure
    refine tensorTuple_ext rfl fun i => ?_; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hsm_lhs : pureC2 a b u (-v) = tensorPure (C := resC2) (d := 2) (m := a + b)
      { deg := fun i => if i.val = 0 then a else b
        sum_eq := by change (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map _).sum = a + b; simp
        vec := depUpdate (M := fun n => (resC2.obj n).carrier)
          (fun i => if h : i.val = 0 then castObj resC2 (show a = _ by simp [h]) u else castObj resC2 (show b = _ by simp [h]) v)
          ⟨1, by decide⟩ (zsmulE (resC2.obj b) (-1 : ℤ) v) } := by
    unfold pureC2; apply congrArg tensorPure
    refine tensorTuple_ext rfl fun i => ?_
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      exact (@neg_one_smul ℤ (resC2.obj b).carrier _ _ (resC2.obj b).module v).symm
  exact hsm_lhs.trans (hrel.trans hsm_rhs)

private def zsmulInd (m : ℕ) (c : ℤ) (u : TensorIndObj resC2 2 m) : TensorIndObj resC2 2 m :=
  zsmulE ((tensorIndGChain transC2C4 resC2).obj m) c u

private theorem zsmulInd_one (m : ℕ) (u : TensorIndObj resC2 2 m) :
    zsmulInd m 1 u = u := tensorInd_one_smul m u

private theorem zsmulInd_neg_one (m : ℕ) (u : TensorIndObj resC2 2 m) :
    zsmulInd m (-1) u = -u := tensorInd_neg_one_smul m u

private theorem basisC2_diff_zero_succ (b : ℕ) (h1 h2 : HSub subC2) :
    tensorIndDiff resC2 b (castInd (Nat.zero_add (b + 1)) (basisC2 0 (b + 1) h1 h2)) =
    castInd (Nat.zero_add b)
      (if b % 2 = 0 then basisC2 0 b h1 (h2_1 * h2) - basisC2 0 b h1 h2
       else basisC2 0 b h1 (h2_1 * h2) + basisC2 0 b h1 h2) := by
  let dv : (RegGMod (HSub subC2)).carrier := (resC2.d b).toFun (deltaC2 h2)
  have hstep : tensorIndDiff resC2 b (castInd (Nat.zero_add (b + 1)) (basisC2 0 (b + 1) h1 h2)) =
      castInd (Nat.zero_add b) (pureC2 0 b (deltaC2 h1) dv) := by
    unfold basisC2 pureC2
    rw [castInd_pure, castInd_pure]
    unfold tensorIndDiff
    rw [@tensorLift_pure ℤ _ C4 _ subC2 2 (b + 1) resC2 (TensorIndObj resC2 2 b) _ (instModuleTensorIndObj resC2 2 b)]
    change (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map _ : List (TensorIndObj resC2 2 b)).sum = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change 0 + zsmulInd b (1 : ℤ) (tensorPure _) = _
    rw [zero_add, zsmulInd_one]
    apply congrArg tensorPure
    refine tensorTuple_ext ?_ ?_
    · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  refine hstep.trans (congrArg (castInd (Nat.zero_add b)) ?_)
  by_cases hb : b % 2 = 0
  · rw [if_pos hb]
    have hd : dv = deltaC2 (h2_1 * h2) - deltaC2 h2 := resC2_d_delta_even b hb h2
    rw [hd, sub_eq_add_neg, pureC2_add_right, pureC2_neg_right, ← sub_eq_add_neg]; rfl
  · have hb1 : b % 2 = 1 := by omega
    rw [if_neg hb]
    have hd : dv = deltaC2 (h2_1 * h2) + deltaC2 h2 := resC2_d_delta_odd b hb1 h2
    rw [hd, pureC2_add_right]; rfl

private theorem basisC2_diff_succ_zero (a : ℕ) (h1 h2 : HSub subC2) :
    tensorIndDiff resC2 a (basisC2 (a + 1) 0 h1 h2) =
    if a % 2 = 0 then basisC2 a 0 (h2_1 * h1) h2 - basisC2 a 0 h1 h2
    else basisC2 a 0 (h2_1 * h1) h2 + basisC2 a 0 h1 h2 := by
  let du : (RegGMod (HSub subC2)).carrier := (resC2.d a).toFun (deltaC2 h1)
  have hstep : tensorIndDiff resC2 a (basisC2 (a + 1) 0 h1 h2) =
      pureC2 a 0 du (deltaC2 h2) := by
    unfold basisC2 pureC2
    unfold tensorIndDiff
    rw [@tensorLift_pure ℤ _ C4 _ subC2 2 (a + 1) resC2 (TensorIndObj resC2 2 a) _ (instModuleTensorIndObj resC2 2 a)]
    change (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map _ : List (TensorIndObj resC2 2 a)).sum = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change zsmulInd a (1 : ℤ) (tensorPure _) + 0 = _
    rw [add_zero, zsmulInd_one]
    apply congrArg tensorPure
    refine tensorTuple_ext ?_ ?_
    · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hstep]
  by_cases ha : a % 2 = 0
  · rw [if_pos ha]
    have hd : du = deltaC2 (h2_1 * h1) - deltaC2 h1 := resC2_d_delta_even a ha h1
    rw [hd, sub_eq_add_neg, pureC2_add_left, pureC2_neg_left, ← sub_eq_add_neg]; rfl
  · have ha1 : a % 2 = 1 := by omega
    rw [if_neg ha]
    have hd : du = deltaC2 (h2_1 * h1) + deltaC2 h1 := resC2_d_delta_odd a ha1 h1
    rw [hd, pureC2_add_left]; rfl

private theorem basisC2_diff_succ_succ (a b : ℕ) (h1 h2 : HSub subC2) :
    tensorIndDiff resC2 (a + b + 1)
      (castInd (by omega : (a + 1) + (b + 1) = a + b + 1 + 1) (basisC2 (a + 1) (b + 1) h1 h2)) =
    castInd (by omega : a + (b + 1) = a + b + 1)
      (if a % 2 = 0 then basisC2 a (b + 1) (h2_1 * h1) h2 - basisC2 a (b + 1) h1 h2
       else basisC2 a (b + 1) (h2_1 * h1) h2 + basisC2 a (b + 1) h1 h2) +
    zsmulInd (a + b + 1) (if (a + 1) % 2 = 0 then (1 : ℤ) else -1)
      (castInd (by omega : (a + 1) + b = a + b + 1)
        (if b % 2 = 0 then basisC2 (a + 1) b h1 (h2_1 * h2) - basisC2 (a + 1) b h1 h2
         else basisC2 (a + 1) b h1 (h2_1 * h2) + basisC2 (a + 1) b h1 h2)) := by
  let du : (RegGMod (HSub subC2)).carrier := (resC2.d a).toFun (deltaC2 h1)
  let dv : (RegGMod (HSub subC2)).carrier := (resC2.d b).toFun (deltaC2 h2)
  have hleft_step :
      tensorIndDiff resC2 (a + b + 1)
        (castInd (by omega : (a + 1) + (b + 1) = a + b + 1 + 1) (basisC2 (a + 1) (b + 1) h1 h2)) =
      castInd (by omega : a + (b + 1) = a + b + 1) (pureC2 a (b + 1) du (deltaC2 h2)) +
      zsmulInd (a + b + 1) (if (a + 1) % 2 = 0 then (1 : ℤ) else -1)
        (castInd (by omega : (a + 1) + b = a + b + 1) (pureC2 (a + 1) b (deltaC2 h1) dv)) := by
    unfold basisC2 pureC2
    rw [castInd_pure, castInd_pure, castInd_pure]
    unfold tensorIndDiff
    rw [@tensorLift_pure ℤ _ C4 _ subC2 2 (a + b + 1 + 1) resC2 (TensorIndObj resC2 2 (a + b + 1)) _ (instModuleTensorIndObj resC2 2 (a + b + 1))]
    change (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map _ : List (TensorIndObj resC2 2 (a + b + 1))).sum = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine congrArg₂ (· + ·) ?_ ?_
    · change zsmulInd (a + b + 1) (1 : ℤ) (tensorPure _) = _
      rw [zsmulInd_one]
      apply congrArg tensorPure
      refine tensorTuple_ext ?_ ?_
      · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    · change zsmulInd (a + b + 1)
        (if (a + 1) % 2 = 0 then (1 : ℤ) else -1) (tensorPure _) = _
      congr 1; apply congrArg tensorPure
      refine tensorTuple_ext ?_ ?_
      · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  refine hleft_step.trans (congrArg₂ (· + ·) ?_ ?_)
  · refine congrArg (castInd (by omega : a + (b + 1) = a + b + 1)) ?_
    by_cases ha : a % 2 = 0
    · rw [if_pos ha]
      have hd : du = deltaC2 (h2_1 * h1) - deltaC2 h1 := resC2_d_delta_even a ha h1
      rw [hd, sub_eq_add_neg, pureC2_add_left, pureC2_neg_left, ← sub_eq_add_neg]; rfl
    · have ha1 : a % 2 = 1 := by omega
      rw [if_neg ha]
      have hd : du = deltaC2 (h2_1 * h1) + deltaC2 h1 := resC2_d_delta_odd a ha1 h1
      rw [hd, pureC2_add_left]; rfl
  · refine congrArg (zsmulInd (a + b + 1) _)
      (congrArg (castInd (by omega : (a + 1) + b = a + b + 1)) ?_)
    by_cases hb : b % 2 = 0
    · rw [if_pos hb]
      have hd : dv = deltaC2 (h2_1 * h2) - deltaC2 h2 := resC2_d_delta_even b hb h2
      rw [hd, sub_eq_add_neg, pureC2_add_right, pureC2_neg_right, ← sub_eq_add_neg]; rfl
    · have hb1 : b % 2 = 1 := by omega
      rw [if_neg hb]
      have hd : dv = deltaC2 (h2_1 * h2) + deltaC2 h2 := resC2_d_delta_odd b hb1 h2
      rw [hd, pureC2_add_right]; rfl

private def psiGen0 : TensorIndObj resC2 2 0 := basisC2 0 0 h2_0 h2_0
private def psiGen1 : TensorIndObj resC2 2 1 := basisC2 0 1 h2_0 h2_0
private def psiGen2 : TensorIndObj resC2 2 2 :=
  basisC2 2 0 h2_0 h2_0 + basisC2 1 1 h2_0 h2_1 + basisC2 0 2 h2_0 h2_0
private def psiGen3 : TensorIndObj resC2 2 3 :=
  basisC2 0 3 h2_0 h2_0 - basisC2 2 1 h2_0 h2_1
private def psiGen4 : TensorIndObj resC2 2 4 :=
  basisC2 4 0 h2_0 h2_0 - basisC2 3 1 h2_0 h2_0 - basisC2 2 2 h2_0 h2_1 +
  basisC2 1 3 h2_0 h2_1 + basisC2 0 4 h2_0 h2_0

private theorem psiGen0_aug : tensorIndAug (d := 2) augC2 psiGen0 = 1 := by
  unfold psiGen0 basisC2 pureC2
  change (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map fun i =>
    show ℤ from augC2.toFun (castObj resC2 _ _)).prod = 1
  rfl

private theorem psiGen1_diff :
    tensorIndDiff resC2 0 psiGen1 =
    tensorIndAct transC2C4 resC2 0 c4_3 psiGen0 - psiGen0 := by
  unfold psiGen1 psiGen0
  have hd : tensorIndDiff resC2 0 (basisC2 0 1 h2_0 h2_0) =
      basisC2 0 0 h2_0 h2_1 - basisC2 0 0 h2_0 h2_0 := by
    have h := basisC2_diff_zero_succ 0 h2_0 h2_0
    rw [castInd_self, castInd_self, if_pos (by decide)] at h
    exact h
  have ha : tensorIndAct transC2C4 resC2 0 c4_3 (basisC2 0 0 h2_0 h2_0) =
      basisC2 0 0 h2_0 h2_1 := by
    have h := basisC2_act_c3 0 0 h2_0 h2_0
    rw [castInd_self, if_pos (by decide), tensorInd_one_smul] at h
    exact h
  rw [hd, ha]

private theorem psiGen2_diff :
    tensorIndDiff resC2 1 psiGen2 =
    psiGen1 + tensorIndAct transC2C4 resC2 1 c4_1 psiGen1 +
    tensorIndAct transC2C4 resC2 1 c4_2 psiGen1 +
    tensorIndAct transC2C4 resC2 1 c4_3 psiGen1 := by
  unfold psiGen2 psiGen1
  rw [tensorIndDiff_add, tensorIndDiff_add]
  have hd20 : tensorIndDiff resC2 1 (basisC2 2 0 h2_0 h2_0) =
      basisC2 1 0 h2_1 h2_0 + basisC2 1 0 h2_0 h2_0 := by
    have h := basisC2_diff_succ_zero 1 h2_0 h2_0; rw [if_neg (by decide)] at h; exact h
  have hd11 : tensorIndDiff resC2 1 (basisC2 1 1 h2_0 h2_1) =
      (basisC2 0 1 h2_1 h2_1 - basisC2 0 1 h2_0 h2_1) +
      -(basisC2 1 0 h2_0 h2_0 - basisC2 1 0 h2_0 h2_1) := by
    have h := basisC2_diff_succ_succ 0 0 h2_0 h2_1
    rw [castInd_self, castInd_self, castInd_self, if_pos (by decide), if_neg (by decide),
        zsmulInd_neg_one] at h; exact h
  have hd02 : tensorIndDiff resC2 1 (basisC2 0 2 h2_0 h2_0) =
      basisC2 0 1 h2_0 h2_1 + basisC2 0 1 h2_0 h2_0 := by
    have h := basisC2_diff_zero_succ 1 h2_0 h2_0
    rw [castInd_self, castInd_self, if_neg (by decide)] at h; exact h
  have ha1 : tensorIndAct transC2C4 resC2 1 c4_1 (basisC2 0 1 h2_0 h2_0) =
      basisC2 1 0 h2_1 h2_0 := by
    have h := basisC2_act_c1 0 1 h2_0 h2_0
    rw [castInd_self, if_pos (by decide), tensorInd_one_smul] at h; exact h
  have ha2 : tensorIndAct transC2C4 resC2 1 c4_2 (basisC2 0 1 h2_0 h2_0) =
      basisC2 0 1 h2_1 h2_1 := basisC2_act_c2 0 1 h2_0 h2_0
  have ha3 : tensorIndAct transC2C4 resC2 1 c4_3 (basisC2 0 1 h2_0 h2_0) =
      basisC2 1 0 h2_0 h2_1 := by
    have h := basisC2_act_c3 0 1 h2_0 h2_0
    rw [castInd_self, if_pos (by decide), tensorInd_one_smul] at h; exact h
  rw [hd20, hd11, hd02, ha1, ha2, ha3]
  abel

private theorem psiGen3_diff :
    tensorIndDiff resC2 2 psiGen3 =
    tensorIndAct transC2C4 resC2 2 c4_3 psiGen2 - psiGen2 := by
  unfold psiGen3 psiGen2
  rw [sub_eq_add_neg, tensorIndDiff_add, tensorIndDiff_neg_Z]
  rw [tensorIndAct_add, tensorIndAct_add]
  have hd03 : tensorIndDiff resC2 2 (basisC2 0 3 h2_0 h2_0) =
      basisC2 0 2 h2_0 h2_1 - basisC2 0 2 h2_0 h2_0 := by
    have h := basisC2_diff_zero_succ 2 h2_0 h2_0
    rw [castInd_self, castInd_self, if_pos (by decide)] at h; exact h
  have hd21 : tensorIndDiff resC2 2 (basisC2 2 1 h2_0 h2_1) =
      (basisC2 1 1 h2_1 h2_1 + basisC2 1 1 h2_0 h2_1) +
      (basisC2 2 0 h2_0 h2_0 - basisC2 2 0 h2_0 h2_1) := by
    have h := basisC2_diff_succ_succ 1 0 h2_0 h2_1
    rw [castInd_self, castInd_self, castInd_self, if_neg (by decide), if_pos (by decide),
        if_pos (by decide), zsmulInd_one] at h; exact h
  have ha20 : tensorIndAct transC2C4 resC2 2 c4_3 (basisC2 2 0 h2_0 h2_0) =
      basisC2 0 2 h2_0 h2_1 := by
    have h := basisC2_act_c3 2 0 h2_0 h2_0
    rw [castInd_self, if_pos (by decide), tensorInd_one_smul] at h; exact h
  have ha11 : tensorIndAct transC2C4 resC2 2 c4_3 (basisC2 1 1 h2_0 h2_1) =
      -(basisC2 1 1 h2_1 h2_1) := by
    have h := basisC2_act_c3 1 1 h2_0 h2_1
    rw [castInd_self, if_neg (by decide), tensorInd_neg_one_smul] at h; exact h
  have ha02 : tensorIndAct transC2C4 resC2 2 c4_3 (basisC2 0 2 h2_0 h2_0) =
      basisC2 2 0 h2_0 h2_1 := by
    have h := basisC2_act_c3 0 2 h2_0 h2_0
    rw [castInd_self, if_pos (by decide), tensorInd_one_smul] at h; exact h
  rw [hd03, hd21, ha20, ha11, ha02]
  abel

private theorem psiGen4_diff :
    tensorIndDiff resC2 3 psiGen4 =
    psiGen3 + tensorIndAct transC2C4 resC2 3 c4_1 psiGen3 +
    tensorIndAct transC2C4 resC2 3 c4_2 psiGen3 +
    tensorIndAct transC2C4 resC2 3 c4_3 psiGen3 := by
  unfold psiGen4 psiGen3
  have hsub_diff : ∀ (u v : TensorIndObj resC2 2 4),
      tensorIndDiff resC2 3 (u - v) = tensorIndDiff resC2 3 u - tensorIndDiff resC2 3 v := fun u v => by
    rw [sub_eq_add_neg, tensorIndDiff_add, tensorIndDiff_neg_Z, ← sub_eq_add_neg]
  have hsub_act : ∀ (g : C4) (u v : TensorIndObj resC2 2 3),
      tensorIndAct transC2C4 resC2 3 g (u - v) =
      tensorIndAct transC2C4 resC2 3 g u - tensorIndAct transC2C4 resC2 3 g v := fun g u v => by
    rw [sub_eq_add_neg, tensorIndAct_add, tensorIndAct_neg_Z, ← sub_eq_add_neg]
  rw [tensorIndDiff_add, tensorIndDiff_add, hsub_diff, hsub_diff,
      hsub_act, hsub_act, hsub_act]
  have hd40 : tensorIndDiff resC2 3 (basisC2 4 0 h2_0 h2_0) =
      basisC2 3 0 h2_1 h2_0 + basisC2 3 0 h2_0 h2_0 := by
    have h := basisC2_diff_succ_zero 3 h2_0 h2_0; rw [if_neg (by decide)] at h; exact h
  have hd31 : tensorIndDiff resC2 3 (basisC2 3 1 h2_0 h2_0) =
      (basisC2 2 1 h2_1 h2_0 - basisC2 2 1 h2_0 h2_0) +
      -(basisC2 3 0 h2_0 h2_1 - basisC2 3 0 h2_0 h2_0) := by
    have h := basisC2_diff_succ_succ 2 0 h2_0 h2_0
    rw [castInd_self, castInd_self, castInd_self, if_pos (by decide), if_neg (by decide),
        if_pos (by decide), zsmulInd_neg_one] at h; exact h
  have hd22 : tensorIndDiff resC2 3 (basisC2 2 2 h2_0 h2_1) =
      (basisC2 1 2 h2_1 h2_1 + basisC2 1 2 h2_0 h2_1) +
      (basisC2 2 1 h2_0 h2_0 + basisC2 2 1 h2_0 h2_1) := by
    have h := basisC2_diff_succ_succ 1 1 h2_0 h2_1
    rw [castInd_self, castInd_self, castInd_self, if_neg (by decide), if_pos (by decide),
        zsmulInd_one] at h; exact h
  have hd13 : tensorIndDiff resC2 3 (basisC2 1 3 h2_0 h2_1) =
      (basisC2 0 3 h2_1 h2_1 - basisC2 0 3 h2_0 h2_1) +
      -(basisC2 1 2 h2_0 h2_0 - basisC2 1 2 h2_0 h2_1) := by
    have h := basisC2_diff_succ_succ 0 2 h2_0 h2_1
    rw [castInd_self, castInd_self, castInd_self, if_pos (by decide), if_neg (by decide),
        if_pos (by decide), zsmulInd_neg_one] at h; exact h
  have hd04 : tensorIndDiff resC2 3 (basisC2 0 4 h2_0 h2_0) =
      basisC2 0 3 h2_0 h2_1 + basisC2 0 3 h2_0 h2_0 := by
    have h := basisC2_diff_zero_succ 3 h2_0 h2_0
    rw [castInd_self, castInd_self, if_neg (by decide)] at h; exact h
  have ha03_1 : tensorIndAct transC2C4 resC2 3 c4_1 (basisC2 0 3 h2_0 h2_0) =
      basisC2 3 0 h2_1 h2_0 := by
    have h := basisC2_act_c1 0 3 h2_0 h2_0
    rw [castInd_self, if_pos (by decide), tensorInd_one_smul] at h; exact h
  have ha21_1 : tensorIndAct transC2C4 resC2 3 c4_1 (basisC2 2 1 h2_0 h2_1) =
      basisC2 1 2 h2_0 h2_0 := by
    have h := basisC2_act_c1 2 1 h2_0 h2_1
    rw [castInd_self, if_pos (by decide), tensorInd_one_smul] at h; exact h
  have ha03_2 : tensorIndAct transC2C4 resC2 3 c4_2 (basisC2 0 3 h2_0 h2_0) =
      basisC2 0 3 h2_1 h2_1 := basisC2_act_c2 0 3 h2_0 h2_0
  have ha21_2 : tensorIndAct transC2C4 resC2 3 c4_2 (basisC2 2 1 h2_0 h2_1) =
      basisC2 2 1 h2_1 h2_0 := basisC2_act_c2 2 1 h2_0 h2_1
  have ha03_3 : tensorIndAct transC2C4 resC2 3 c4_3 (basisC2 0 3 h2_0 h2_0) =
      basisC2 3 0 h2_0 h2_1 := by
    have h := basisC2_act_c3 0 3 h2_0 h2_0
    rw [castInd_self, if_pos (by decide), tensorInd_one_smul] at h; exact h
  have ha21_3 : tensorIndAct transC2C4 resC2 3 c4_3 (basisC2 2 1 h2_0 h2_1) =
      basisC2 1 2 h2_1 h2_1 := by
    have h := basisC2_act_c3 2 1 h2_0 h2_1
    rw [castInd_self, if_pos (by decide), tensorInd_one_smul] at h; exact h
  rw [hd40, hd31, hd22, hd13, hd04, ha03_1, ha21_1, ha03_2, ha21_2, ha03_3, ha21_3]
  abel

private theorem resC4_d_delta0_even (n : ℕ) (hn : n % 2 = 0) :
    (resC4.d n).toFun (deltaC4 c4_0) = (RegGMod C4).act c4_3 (deltaC4 c4_0) - deltaC4 c4_0 := by
  funext x
  change (if n % 2 = 0 then deltaC4 c4_0 (c4_1 * x) - deltaC4 c4_0 x else _) =
    deltaC4 c4_0 (c4_3⁻¹ * x) - deltaC4 c4_0 x
  rw [if_pos hn]
  rcases c4_cases x with rfl | rfl | rfl | rfl <;> rfl

private theorem resC4_d_delta0_odd (n : ℕ) (hn : n % 2 = 1) :
    (resC4.d n).toFun (deltaC4 c4_0) =
    deltaC4 c4_0 + (RegGMod C4).act c4_1 (deltaC4 c4_0) +
    (RegGMod C4).act c4_2 (deltaC4 c4_0) + (RegGMod C4).act c4_3 (deltaC4 c4_0) := by
  funext x
  have hne : n % 2 ≠ 0 := by omega
  change (if n % 2 = 0 then _ else
      deltaC4 c4_0 x + deltaC4 c4_0 (c4_1 * x) + deltaC4 c4_0 (c4_1 * (c4_1 * x)) +
      deltaC4 c4_0 (c4_1 * (c4_1 * (c4_1 * x)))) =
    deltaC4 c4_0 x + deltaC4 c4_0 (c4_1⁻¹ * x) + deltaC4 c4_0 (c4_2⁻¹ * x) + deltaC4 c4_0 (c4_3⁻¹ * x)
  rw [if_neg hne]
  rcases c4_cases x with rfl | rfl | rfl | rfl <;> rfl

private theorem explicit_comparisonLift_exists :
    ∃ Ψ : ComparisonLift transC2C4 resC2 resC4 augC2 augC4,
      Ψ.toFun 4 (deltaC4 c4_0) = psiGen4 := by
  let E := tensorIndGChain transC2C4 resC2
  let p0 : (E.obj 0).carrier := psiGen0
  let p1 : (E.obj 1).carrier := psiGen1
  let p2 : (E.obj 2).carrier := psiGen2
  let p3 : (E.obj 3).carrier := psiGen3
  let p4 : (E.obj 4).carrier := psiGen4
  let f0 : GLinearMap (RegGMod C4) (E.obj 0) := regC4Map p0
  let f1 : GLinearMap (RegGMod C4) (E.obj 1) := regC4Map p1
  let f2 : GLinearMap (RegGMod C4) (E.obj 2) := regC4Map p2
  let f3 : GLinearMap (RegGMod C4) (E.obj 3) := regC4Map p3
  let f4 : GLinearMap (RegGMod C4) (E.obj 4) := regC4Map p4
  have haug : ∀ x, tensorIndAug (d := 2) augC2 (f0.toFun x) = augC4.toFun x := by
    refine regC4_eq_of_delta0 ((tensorIndAugGMap transC2C4 resC2 augC2).comp f0) augC4 ?_
    change tensorIndAug (d := 2) augC2 ((regC4Map p0).toFun (deltaC4 c4_0)) = augC4.toFun (deltaC4 c4_0)
    rw [regC4Map_delta0 p0]
    exact psiGen0_aug
  have hc0 : ∀ x, (E.d 0).toFun (f1.toFun x) = f0.toFun ((resC4.d 0).toFun x) := by
    refine regC4_eq_of_delta0 ((E.d 0).comp f1) (f0.comp (resC4.d 0)) ?_
    change tensorIndDiff resC2 0 ((regC4Map p1).toFun (deltaC4 c4_0)) =
      f0.toFun ((resC4.d 0).toFun (deltaC4 c4_0))
    rw [regC4Map_delta0 p1, resC4_d_delta0_even 0 rfl, sub_eq_add_neg, f0.map_add]
    have hneg : f0.toFun (-(deltaC4 c4_0)) = -f0.toFun (deltaC4 c4_0) := by
      have h := zsmulE_map f0 (-1 : ℤ) (deltaC4 c4_0)
      have h1 : zsmulE (RegGMod C4) (-1 : ℤ) (deltaC4 c4_0) = -(deltaC4 c4_0) :=
        @neg_one_smul ℤ (RegGMod C4).carrier _ _ (RegGMod C4).module _
      have h2 : zsmulE (E.obj 0) (-1 : ℤ) (f0.toFun (deltaC4 c4_0)) = -(f0.toFun (deltaC4 c4_0)) :=
        @neg_one_smul ℤ (E.obj 0).carrier _ _ (E.obj 0).module _
      rw [h1, h2] at h; exact h
    rw [hneg, f0.map_act]
    change tensorIndDiff resC2 0 p1 =
      (E.obj 0).act c4_3 ((regC4Map p0).toFun (deltaC4 c4_0)) +
      -((regC4Map p0).toFun (deltaC4 c4_0))
    rw [regC4Map_delta0 p0, ← sub_eq_add_neg]
    exact psiGen1_diff
  have hc1 : ∀ x, (E.d 1).toFun (f2.toFun x) = f1.toFun ((resC4.d 1).toFun x) := by
    refine regC4_eq_of_delta0 ((E.d 1).comp f2) (f1.comp (resC4.d 1)) ?_
    change tensorIndDiff resC2 1 ((regC4Map p2).toFun (deltaC4 c4_0)) =
      f1.toFun ((resC4.d 1).toFun (deltaC4 c4_0))
    rw [regC4Map_delta0 p2, resC4_d_delta0_odd 1 rfl, f1.map_add, f1.map_add, f1.map_add,
        f1.map_act, f1.map_act, f1.map_act]
    change tensorIndDiff resC2 1 p2 =
      (regC4Map p1).toFun (deltaC4 c4_0) +
      (E.obj 1).act c4_1 ((regC4Map p1).toFun (deltaC4 c4_0)) +
      (E.obj 1).act c4_2 ((regC4Map p1).toFun (deltaC4 c4_0)) +
      (E.obj 1).act c4_3 ((regC4Map p1).toFun (deltaC4 c4_0))
    rw [regC4Map_delta0 p1]
    exact psiGen2_diff
  have hc2 : ∀ x, (E.d 2).toFun (f3.toFun x) = f2.toFun ((resC4.d 2).toFun x) := by
    refine regC4_eq_of_delta0 ((E.d 2).comp f3) (f2.comp (resC4.d 2)) ?_
    change tensorIndDiff resC2 2 ((regC4Map p3).toFun (deltaC4 c4_0)) =
      f2.toFun ((resC4.d 2).toFun (deltaC4 c4_0))
    rw [regC4Map_delta0 p3, resC4_d_delta0_even 2 rfl, sub_eq_add_neg, f2.map_add]
    have hneg : f2.toFun (-(deltaC4 c4_0)) = -f2.toFun (deltaC4 c4_0) := by
      have h := zsmulE_map f2 (-1 : ℤ) (deltaC4 c4_0)
      have h1 : zsmulE (RegGMod C4) (-1 : ℤ) (deltaC4 c4_0) = -(deltaC4 c4_0) :=
        @neg_one_smul ℤ (RegGMod C4).carrier _ _ (RegGMod C4).module _
      have h2 : zsmulE (E.obj 2) (-1 : ℤ) (f2.toFun (deltaC4 c4_0)) = -(f2.toFun (deltaC4 c4_0)) :=
        @neg_one_smul ℤ (E.obj 2).carrier _ _ (E.obj 2).module _
      rw [h1, h2] at h; exact h
    rw [hneg, f2.map_act]
    change tensorIndDiff resC2 2 p3 =
      (E.obj 2).act c4_3 ((regC4Map p2).toFun (deltaC4 c4_0)) +
      -((regC4Map p2).toFun (deltaC4 c4_0))
    rw [regC4Map_delta0 p2, ← sub_eq_add_neg]
    exact psiGen3_diff
  have hc3 : ∀ x, (E.d 3).toFun (f4.toFun x) = f3.toFun ((resC4.d 3).toFun x) := by
    refine regC4_eq_of_delta0 ((E.d 3).comp f4) (f3.comp (resC4.d 3)) ?_
    change tensorIndDiff resC2 3 ((regC4Map p4).toFun (deltaC4 c4_0)) =
      f3.toFun ((resC4.d 3).toFun (deltaC4 c4_0))
    rw [regC4Map_delta0 p4, resC4_d_delta0_odd 3 rfl, f3.map_add, f3.map_add, f3.map_add,
        f3.map_act, f3.map_act, f3.map_act]
    change tensorIndDiff resC2 3 p4 =
      (regC4Map p3).toFun (deltaC4 c4_0) +
      (E.obj 3).act c4_1 ((regC4Map p3).toFun (deltaC4 c4_0)) +
      (E.obj 3).act c4_2 ((regC4Map p3).toFun (deltaC4 c4_0)) +
      (E.obj 3).act c4_3 ((regC4Map p3).toFun (deltaC4 c4_0))
    rw [regC4Map_delta0 p3]
    exact psiGen4_diff
  have hex := part2_exact (d := 2) resC2 isKSplitProjRes_resC2
  let Tail (k : ℕ) :=
    { p : GLinearMap (resC4.obj (k + 3)) (E.obj (k + 3)) × GLinearMap (resC4.obj (k + 4)) (E.obj (k + 4)) //
      ∀ x, (E.d (k + 3)).toFun (p.2.toFun x) = p.1.toFun ((resC4.d (k + 3)).toFun x) }
  let buildTail : ∀ k : ℕ, Tail k :=
    Nat.rec (motive := Tail)
      ⟨(f3, f4), hc3⟩
      (fun k prev =>
        have hnext : ∃ g : GLinearMap (resC4.obj (k + 5)) (E.obj (k + 5)),
            ∀ x, (E.d (k + 4)).toFun (g.toFun x) = prev.1.2.toFun ((resC4.d (k + 4)).toFun x) := by
          refine proj_lift_into_im isGProj_regC4 (E.d (k + 4)) (prev.1.2.comp (resC4.d (k + 4))) fun x => ?_
          refine (hex.2.2 (k + 3) _).mp ?_
          let x' : (resC4.obj (k + 5)).carrier := x
          change (E.d (k + 3)).toFun (prev.1.2.toFun ((resC4.d (k + 4)).toFun x')) = 0
          rw [prev.2, resC4.d_sq (k + 3) x', gLinearMap_map_zero]
        ⟨(prev.1.2, Classical.choose hnext), Classical.choose_spec hnext⟩)
  let F : ∀ n : ℕ, GLinearMap (resC4.obj n) (E.obj n)
    | 0 => f0
    | 1 => f1
    | 2 => f2
    | 3 => f3
    | n + 4 => (buildTail n).1.2
  have hcomm : ∀ n x, (E.d n).toFun ((F (n + 1)).toFun x) = (F n).toFun ((resC4.d n).toFun x) := by
    intro n x
    match n with
    | 0 => exact hc0 x
    | 1 => exact hc1 x
    | 2 => exact hc2 x
    | 3 => exact hc3 x
    | m + 4 => exact (buildTail (m + 1)).2 x
  refine ⟨{ toFun := fun n => (F n).toFun
            map_add := fun n => (F n).map_add
            map_smul := fun n => (F n).map_smul
            map_act := fun n => (F n).map_act
            comm := hcomm
            lifts_aug := haug }, ?_⟩
  exact regC4Map_delta0 p4

private theorem cocycleTensorPow_alphaC2_basis (a b : ℕ) (hab : a + b = 4) (h1 h2 : HSub subC2) :
    cocycleTensorPow (n := 2) (d := 2) alphaC2.map (castInd hab (basisC2 a b h1 h2)) =
    if a = 2 ∧ b = 2 then 1 else 0 := by
  unfold basisC2 pureC2
  rw [castInd_pure]
  change (if h : ∀ i : Fin 2, (if i.val = 0 then a else b) = 2 then
      (([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).map fun i =>
        show ℤ from alphaC2.map.toFun (castObj resC2 (h i) _)).prod
    else 0) = if a = 2 ∧ b = 2 then 1 else 0
  by_cases h22 : a = 2 ∧ b = 2
  · rcases h22 with ⟨rfl, rfl⟩
    have hconst : ∀ i : Fin 2, (if i.val = 0 then 2 else 2) = 2 := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [dif_pos hconst, if_pos ⟨rfl, rfl⟩]
    have hval : ∀ h : HSub subC2, (show ℤ from augC2.toFun (deltaC2 h)) = 1 := fun h => by
      rcases hsubC2_cases h with rfl | rfl <;> rfl
    change (show ℤ from augC2.toFun (deltaC2 h1)) * ((show ℤ from augC2.toFun (deltaC2 h2)) * 1) = 1
    rw [hval h1, hval h2]; ring
  · have hnot : ¬ (∀ i : Fin 2, (if i.val = 0 then a else b) = 2) := by
      intro hall; apply h22
      exact ⟨hall ⟨0, by decide⟩, hall ⟨1, by decide⟩⟩
    rw [dif_neg hnot, if_neg h22]

private theorem cocycleTensorPow_alphaC2_psiGen4 :
    cocycleTensorPow (n := 2) (d := 2) alphaC2.map psiGen4 = -1 := by
  unfold psiGen4
  have hsub : ∀ u v : TensorIndObj resC2 2 4,
      cocycleTensorPow (n := 2) (d := 2) alphaC2.map (u - v) =
      cocycleTensorPow (n := 2) (d := 2) alphaC2.map u - cocycleTensorPow (n := 2) (d := 2) alphaC2.map v := by
    intro u v
    rw [sub_eq_add_neg, cocycleTensorPow_add]
    have hneg : cocycleTensorPow (n := 2) (d := 2) alphaC2.map
        (zsmulE ((tensorIndGChain transC2C4 resC2).obj 4) (-1 : ℤ) v) =
        (-1 : ℤ) * cocycleTensorPow (n := 2) (d := 2) alphaC2.map v :=
      cocycleTensorPow_smul (n := 2) (d := 2) alphaC2.map (-1 : ℤ) v
    rw [tensorInd_neg_one_smul] at hneg
    rw [hneg]; ring
  rw [cocycleTensorPow_add, cocycleTensorPow_add, hsub, hsub]
  have h40 : cocycleTensorPow (n := 2) (d := 2) alphaC2.map (basisC2 4 0 h2_0 h2_0) = 0 := by
    have h := cocycleTensorPow_alphaC2_basis 4 0 rfl h2_0 h2_0
    rw [castInd_self] at h; exact h.trans (by decide)
  have h31 : cocycleTensorPow (n := 2) (d := 2) alphaC2.map (basisC2 3 1 h2_0 h2_0) = 0 := by
    have h := cocycleTensorPow_alphaC2_basis 3 1 rfl h2_0 h2_0
    rw [castInd_self] at h; exact h.trans (by decide)
  have h22 : cocycleTensorPow (n := 2) (d := 2) alphaC2.map (basisC2 2 2 h2_0 h2_1) = 1 := by
    have h := cocycleTensorPow_alphaC2_basis 2 2 rfl h2_0 h2_1
    rw [castInd_self] at h; exact h.trans (by decide)
  have h13 : cocycleTensorPow (n := 2) (d := 2) alphaC2.map (basisC2 1 3 h2_0 h2_1) = 0 := by
    have h := cocycleTensorPow_alphaC2_basis 1 3 rfl h2_0 h2_1
    rw [castInd_self] at h; exact h.trans (by decide)
  have h04 : cocycleTensorPow (n := 2) (d := 2) alphaC2.map (basisC2 0 4 h2_0 h2_0) = 0 := by
    have h := cocycleTensorPow_alphaC2_basis 0 4 rfl h2_0 h2_0
    rw [castInd_self] at h; exact h.trans (by decide)
  rw [h40, h31, h22, h13, h04]
  decide

private theorem coboundary_deg4_mod4 (β : GLinearMap (resC4.obj 3) (DetSignGMod transC2C4 2)) :
    (4 : ℤ) ∣ (show ℤ from β.toFun ((resC4.d 3).toFun (deltaC4 c4_0))) := by
  have hdet_act : ∀ (g : C4) (x : (DetSignGMod (k := ℤ) transC2C4 2).carrier),
      (DetSignGMod (k := ℤ) transC2C4 2).act g x = x := by
    intro g x
    let x' : ℤ := x
    change (permSign (transC2C4.perm g) ^ 2) * x' = x'
    have hsq : permSign (transC2C4.perm g) ^ 2 = 1 := by
      rcases c4_cases g with rfl | rfl | rfl | rfl <;> decide
    rw [hsq, one_mul]
  let d0 : (resC4.obj 4).carrier := deltaC4 c4_0
  have hd : (resC4.d 3).toFun d0 =
      deltaC4 c4_0 + (RegGMod C4).act c4_1 (deltaC4 c4_0) +
      (RegGMod C4).act c4_2 (deltaC4 c4_0) + (RegGMod C4).act c4_3 (deltaC4 c4_0) :=
    resC4_d_delta0_odd 3 rfl
  let d0' : (resC4.obj 3).carrier := deltaC4 c4_0
  change (4 : ℤ) ∣ (show ℤ from β.toFun ((resC4.d 3).toFun d0))
  rw [hd]
  change (4 : ℤ) ∣ (show ℤ from β.toFun (d0' + (resC4.obj 3).act c4_1 d0' +
    (resC4.obj 3).act c4_2 d0' + (resC4.obj 3).act c4_3 d0'))
  rw [β.map_add, β.map_add, β.map_add, β.map_act, β.map_act, β.map_act,
      hdet_act, hdet_act, hdet_act]
  let v : ℤ := β.toFun d0'
  refine ⟨v, ?_⟩
  change v + v + v + v = 4 * v
  ring

private theorem part4_main :
    (Nonempty (IsKSplitProjRes resC2 (TrivialGMod ℤ (HSub subC2)))) ∧
    (Nonempty (IsProjRes resC4 (TrivialGMod ℤ C4))) ∧
    CohomRel (alphaC2.add alphaC2) (Cocycle.zero resC2 (TrivialGMod ℤ (HSub subC2)) 2) ∧
    (∀ (Φ : ComparisonLift transC2C4 resC2 resC4 augC2 augC4),
      (∀ (norm2 norm1 : Cocycle resC4 (DetSignGMod transC2C4 0) 0),
        (∀ x, norm2.map.toFun x = evensNormFun Φ (deg0CocycleC2 2) x) →
        (∀ x, norm1.map.toFun x = evensNormFun Φ (deg0CocycleC2 1) x) →
        ¬ CohomRel norm2 (norm1.add norm1)) ∧
      (∀ (normα : Cocycle resC4 (DetSignGMod transC2C4 2) 4),
        (∀ x, normα.map.toFun x = evensNormFun Φ alphaC2 x) →
        ¬ CohomRel normα (Cocycle.zero resC4 (DetSignGMod transC2C4 2) 4) ∧
        ¬ CohomRel (normα.add normα) (Cocycle.zero resC4 (DetSignGMod transC2C4 2) 4))) := by
  refine ⟨⟨isKSplitProjRes_resC2⟩, ⟨isProjRes_resC4⟩, cohomRel_two_alphaC2, ?_⟩
  intro Φ
  have hp3 := part3_main transC2C4 resC2 isKSplitProjRes_resC2 resC4 isProjRes_resC4
  constructor
  · intro norm2 norm1 h2 h1 hrel
    let d0 : (resC4.obj 0).carrier := deltaC4 c4_0
    have heval : norm2.map.toFun d0 + -((norm1.add norm1).map.toFun d0) = 0 := hrel d0
    have hv2 : (show ℤ from norm2.map.toFun d0) = 4 := by
      rw [h2 d0]
      have h := hp3.2.2.1 Φ 2 (deg0CocycleC2 2) (fun _ => rfl) d0
      rw [castObj_self] at h
      exact h.trans rfl
    have hv1 : (show ℤ from norm1.map.toFun d0) = 1 := by
      rw [h1 d0]
      have h := hp3.2.2.1 Φ 1 (deg0CocycleC2 1) (fun _ => rfl) d0
      rw [castObj_self] at h
      exact h.trans rfl
    have hsum : (show ℤ from norm2.map.toFun d0) + -((show ℤ from norm1.map.toFun d0) + (show ℤ from norm1.map.toFun d0)) = 0 := heval
    rw [hv2, hv1] at hsum
    omega
  · intro normα hα
    rcases explicit_comparisonLift_exists with ⟨Ψ, hΨ4⟩
    have hnormΨ : CohomRel normα (evensNormCocycle Ψ alphaC2) :=
      evensNorm_indep_lift isKSplitProjRes_resC2 isProjRes_resC4 Φ Ψ alphaC2
        normα (evensNormCocycle Ψ alphaC2) hα (fun _ => rfl)
    rcases hnormΨ with ⟨β₀, hβ₀⟩
    let d0 : (resC4.obj 4).carrier := deltaC4 c4_0
    let a : ℤ := normα.map.toFun d0
    let b0 : ℤ := β₀.toFun ((resC4.d 3).toFun d0)
    have hdiff : a + -(evensNormFun Ψ alphaC2 d0) = b0 := hβ₀ d0
    have hvalΨ : evensNormFun Ψ alphaC2 d0 = -1 := by
      unfold evensNormFun
      change cocycleTensorPow (n := 2) (d := 2) alphaC2.map (Ψ.toFun 4 (deltaC4 c4_0)) = -1
      rw [hΨ4]
      exact cocycleTensorPow_alphaC2_psiGen4
    rw [hvalΨ] at hdiff
    rcases coboundary_deg4_mod4 β₀ with ⟨k₀, hk₀⟩
    have hb0 : b0 = 4 * k₀ := hk₀
    have ha_mod : a = 4 * k₀ - 1 := by omega
    constructor
    · rintro ⟨β, hβ⟩
      let b1 : ℤ := β.toFun ((resC4.d 3).toFun d0)
      have h0 : a + -0 = b1 := hβ d0
      rcases coboundary_deg4_mod4 β with ⟨k₁, hk₁⟩
      have hb1 : b1 = 4 * k₁ := hk₁
      omega
    · rintro ⟨β, hβ⟩
      let b1 : ℤ := β.toFun ((resC4.d 3).toFun d0)
      have h0 : (a + a) + -0 = b1 := hβ d0
      rcases coboundary_deg4_mod4 β with ⟨k₁, hk₁⟩
      have hb1 : b1 = 4 * k₁ := hk₁
      omega

end OMA

open OMA S_mo_117070 in
/-- Complete proof of the Evens norm as a derived functor of tensor induction. -/
theorem OMA.solution : type_of% @OMA.S_mo_117070.main := by
  refine ⟨?_, ?_, ?_, ?_, part4_main⟩
  · intro k _ G _ H d T C
    refine ⟨tensorIndAct_one T C, tensorIndAct_mul T C, tensorIndAct_add T C, tensorIndAct_smul T C,
            tensorIndDiff_act T C, tensorIndDiff_sq C, ?_, ?_, ?_⟩
    · intro D φ m
      exact ⟨tensorIndMap_act T φ m, tensorIndMap_diff φ m, tensorIndMap_smul_homog φ m⟩
    · intro D E φ ψ m x
      exact tensorIndMap_comp φ ψ m x
    · intro m x
      exact tensorIndMap_id C m x
  · intro k _ G _ H d C D φ hφ
    exact part2_homotopy_equiv hφ
  · intro k _ G _ H d P hP
    exact part2_exact P hP
  · intro k _ G _ H d T P hP Q hQ
    exact part3_main T P hP Q hQ
