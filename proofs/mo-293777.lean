import OMAStatements.S_mo_293777

namespace OMA.S_mo_293777.Proof

open OMA.S_mo_293777

/-! ### Part 1: Finite-Type Utilities -/

private lemma isFiniteType_of_surjective {α β : Type} (hα : IsFiniteType α)
    (f : α → β) (hf : Function.Surjective f) : IsFiniteType β := by
  rcases hα with ⟨n, e, he⟩
  exact ⟨n, f ∘ e, hf.comp he⟩

private lemma isFiniteType_of_injective {α β : Type} (j : α → β)
    (hj : Function.Injective j) (hβ : IsFiniteType β) : IsFiniteType α := by
  classical
  by_cases hne : Nonempty α
  · rcases hne with ⟨a₀⟩
    rcases hβ with ⟨n, e, he⟩
    refine ⟨n, fun k => if h : ∃ a : α, j a = e k then Classical.choose h else a₀, ?_⟩
    intro a
    rcases he (j a) with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hex : ∃ a' : α, j a' = e k := ⟨a, hk.symm⟩
    dsimp only
    rw [dif_pos hex]
    exact hj ((Classical.choose_spec hex).trans hk)
  · refine ⟨0, Fin.elim0, ?_⟩
    intro a
    exact (hne ⟨a⟩).elim

private lemma isFiniteType_prod {α β : Type} (hα : IsFiniteType α) (hβ : IsFiniteType β) :
    IsFiniteType (α × β) := by
  rcases hα with ⟨m, e₁, he₁⟩
  rcases hβ with ⟨n, e₂, he₂⟩
  cases n with
  | zero =>
    refine ⟨0, Fin.elim0, ?_⟩
    intro ⟨_, b⟩
    rcases he₂ b with ⟨k, _⟩
    exact Fin.elim0 k
  | succ n' =>
    have hn : 0 < n' + 1 := Nat.succ_pos n'
    refine ⟨m * (n' + 1), fun k =>
      (e₁ ⟨k.1 / (n' + 1), Nat.div_lt_of_lt_mul (Nat.mul_comm m (n' + 1) ▸ k.2)⟩,
       e₂ ⟨k.1 % (n' + 1), Nat.mod_lt k.1 hn⟩), ?_⟩
    intro ⟨a, b⟩
    rcases he₁ a with ⟨i, rfl⟩
    rcases he₂ b with ⟨j, rfl⟩
    have hlt : i.1 * (n' + 1) + j.1 < m * (n' + 1) := by
      calc
        i.1 * (n' + 1) + j.1 < i.1 * (n' + 1) + (n' + 1) := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * (n' + 1) := by rw [Nat.succ_mul]
        _ ≤ m * (n' + 1) := Nat.mul_le_mul_right (n' + 1) i.2
    refine ⟨⟨i.1 * (n' + 1) + j.1, hlt⟩, ?_⟩
    have hdiv : (i.1 * (n' + 1) + j.1) / (n' + 1) = i.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.2, Nat.add_zero]
    have hmod : (i.1 * (n' + 1) + j.1) % (n' + 1) = j.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    exact Prod.ext (congrArg e₁ (Fin.ext hdiv)) (congrArg e₂ (Fin.ext hmod))

private lemma isFiniteType_fin_fun (k d : ℕ) : IsFiniteType (Fin k → Fin (d + 1)) := by
  induction k with
  | zero =>
    refine ⟨1, fun _ => Fin.elim0, ?_⟩
    intro f
    refine ⟨⟨0, Nat.zero_lt_one⟩, funext fun i => Fin.elim0 i⟩
  | succ k ih =>
    have hfin : IsFiniteType (Fin (d + 1)) := ⟨d + 1, id, Function.surjective_id⟩
    have hprod : IsFiniteType ((Fin k → Fin (d + 1)) × Fin (d + 1)) :=
      isFiniteType_prod ih hfin
    refine isFiniteType_of_surjective hprod
      (fun p i => if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2) ?_
    intro f
    refine ⟨(fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩, f ⟨k, Nat.lt_succ_self k⟩), ?_⟩
    funext i
    by_cases h : i.1 < k
    · simp [h]
    · have hik : i.1 = k := Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.le_of_not_lt h)
      have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
      subst hi
      simp

/-! ### Part 2: Finitely Generated Abelian Groups & Noetherianity of `ℤ^n` -/

private def stdBasis (n : ℕ) (i : Fin n) : Fin n → ℤ :=
  fun j => if j = i then 1 else 0

private lemma fin_fun_eq_sum_stdBasis {n : ℕ} (c : Fin n → ℤ) :
    c = Finset.univ.sum (fun i : Fin n => c i • stdBasis n i) := by
  funext j
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [stdBasis]
  · intro i _ hij
    simp [stdBasis, hij.symm]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private lemma hom_fin_int_eq_sum {G : Type} [AddCommGroup G] {n : ℕ}
    (f : (Fin n → ℤ) →+ G) (c : Fin n → ℤ) :
    f c = Finset.univ.sum (fun i : Fin n => c i • f (stdBasis n i)) := by
  conv_lhs => rw [fin_fun_eq_sum_stdBasis c]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact map_zsmul f (c i) (stdBasis n i)

private def mkFinIntHom {G : Type} [AddCommGroup G] {n : ℕ} (g : Fin n → G) :
    (Fin n → ℤ) →+ G where
  toFun c := Finset.univ.sum (fun i : Fin n => c i • g i)
  map_zero' := by simp
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, add_zsmul]
    exact Finset.sum_add_distrib

private lemma isFinitelyGenerated_of_isFiniteType {G : Type} [AddCommGroup G]
    (hG : IsFiniteType G) : IsFinitelyGenerated G := by
  rcases hG with ⟨n, e, he⟩
  refine ⟨n, mkFinIntHom e, ?_⟩
  intro x
  rcases he x with ⟨i, rfl⟩
  refine ⟨stdBasis n i, ?_⟩
  change Finset.univ.sum (fun j : Fin n => stdBasis n i j • e j) = e i
  rw [Finset.sum_eq_single i]
  · simp [stdBasis]
  · intro j _ hji
    simp [stdBasis, hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma isFinitelyGenerated_of_shortExact {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (p : B →+ C) (hex : IsShortExact i p)
    (hA : IsFinitelyGenerated A) (hC : IsFinitelyGenerated C) :
    IsFinitelyGenerated B := by
  rcases hA with ⟨m, fA, hfA⟩
  rcases hC with ⟨n, fC, hfC⟩
  have hlift : ∀ j : Fin n, ∃ b : B, p b = fC (stdBasis n j) :=
    fun j => hex.2.1 (fC (stdBasis n j))
  let lift : Fin n → B := fun j => Classical.choose (hlift j)
  have hlift_spec : ∀ j : Fin n, p (lift j) = fC (stdBasis n j) :=
    fun j => Classical.choose_spec (hlift j)
  let projL : (Fin (m + n) → ℤ) →+ (Fin m → ℤ) :=
    { toFun := fun c k => c ⟨k.1, Nat.lt_add_right n k.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let projR : (Fin (m + n) → ℤ) →+ (Fin n → ℤ) :=
    { toFun := fun c j => c ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let fB : (Fin (m + n) → ℤ) →+ B :=
    (i.comp (fA.comp projL)) + ((mkFinIntHom lift).comp projR)
  refine ⟨m + n, fB, ?_⟩
  intro b
  rcases hfC (p b) with ⟨c₂, hc₂⟩
  have hp_sub : p (b - mkFinIntHom lift c₂) = 0 := by
    rw [map_sub, ← hc₂, hom_fin_int_eq_sum fC c₂]
    have hplift : p (mkFinIntHom lift c₂) =
        Finset.univ.sum (fun j : Fin n => c₂ j • fC (stdBasis n j)) := by
      change p (Finset.univ.sum (fun j : Fin n => c₂ j • lift j)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, hlift_spec j]
    rw [hplift, sub_self]
  rcases (hex.2.2 (b - mkFinIntHom lift c₂)).mp hp_sub with ⟨a, ha⟩
  rcases hfA a with ⟨c₁, rfl⟩
  let c : Fin (m + n) → ℤ := fun k =>
    if h : k.1 < m then c₁ ⟨k.1, h⟩
    else c₂ ⟨k.1 - m, by omega⟩
  refine ⟨c, ?_⟩
  have hL : projL c = c₁ := by
    funext k
    change (if h : k.1 < m then c₁ ⟨k.1, h⟩ else _) = c₁ k
    rw [dif_pos k.2]
  have hR : projR c = c₂ := by
    funext j
    change (if h : m + j.1 < m then _ else c₂ ⟨m + j.1 - m, _⟩) = c₂ j
    have hnot : ¬ (m + j.1 < m) := Nat.not_lt.mpr (Nat.le_add_right m j.1)
    rw [dif_neg hnot]
    exact congrArg c₂ (Fin.ext (Nat.add_sub_cancel_left m j.1))
  change i (fA (projL c)) + mkFinIntHom lift (projR c) = b
  rw [hL, hR, ha, sub_add_cancel]

private def IsAddSubgroupPred {G : Type} [AddCommGroup G] (K : G → Prop) : Prop :=
  K 0 ∧ (∀ x y, K x → K y → K (x + y)) ∧ (∀ x, K x → K (-x))

private lemma isAddSubgroupPred_sub {G : Type} [AddCommGroup G] {K : G → Prop}
    (hK : IsAddSubgroupPred K) {x y : G} (hx : K x) (hy : K y) : K (x - y) := by
  rw [sub_eq_add_neg]
  exact hK.2.1 x (-y) hx (hK.2.2 y hy)

private lemma isAddSubgroupPred_nsmul {G : Type} [AddCommGroup G] {K : G → Prop}
    (hK : IsAddSubgroupPred K) (n : ℕ) {x : G} (hx : K x) : K (n • x) := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    exact hK.1
  | succ n ih =>
    rw [succ_nsmul]
    exact hK.2.1 (n • x) x ih hx

private lemma isAddSubgroupPred_zsmul {G : Type} [AddCommGroup G] {K : G → Prop}
    (hK : IsAddSubgroupPred K) (q : ℤ) {x : G} (hx : K x) : K (q • x) := by
  cases q with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul]
    exact isAddSubgroupPred_nsmul hK n hx
  | negSucc n =>
    rw [negSucc_zsmul]
    exact hK.2.2 _ (isAddSubgroupPred_nsmul hK (n + 1) hx)

private lemma exists_gen_int_subgroup {S : ℤ → Prop} (hS : IsAddSubgroupPred S) :
    (∀ z, S z → z = 0) ∨
      ∃ d : ℕ, 0 < d ∧ S (d : ℤ) ∧ ∀ z : ℤ, S z → ∃ q : ℤ, z = q * (d : ℤ) := by
  classical
  by_cases hpos : ∃ m : ℕ, 0 < m ∧ S (m : ℤ)
  · right
    let d : ℕ := Nat.find hpos
    have hd_spec : 0 < d ∧ S (d : ℤ) := Nat.find_spec hpos
    have hd_min : ∀ m : ℕ, m < d → ¬ (0 < m ∧ S (m : ℤ)) := fun m hm => Nat.find_min hpos hm
    refine ⟨d, hd_spec.1, hd_spec.2, ?_⟩
    intro z hz
    let q : ℤ := z / (d : ℤ)
    let r : ℤ := z % (d : ℤ)
    have hd_pos_int : (0 : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr hd_spec.1
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg z (Int.ne_of_gt hd_pos_int)
    have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos z hd_pos_int
    have hdiv_eq : (d : ℤ) * q + r = z := Int.mul_ediv_add_emod z (d : ℤ)
    have hr_eq : r = z - q • (d : ℤ) := by
      have hqd : q • (d : ℤ) = (d : ℤ) * q := by
        rw [zsmul_eq_mul, Int.cast_id, mul_comm]
      rw [hqd, ← hdiv_eq, add_sub_cancel_left]
    have hSr : S r := by
      rw [hr_eq]
      exact isAddSubgroupPred_sub hS hz (isAddSubgroupPred_zsmul hS q hd_spec.2)
    have hr_nat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    have hr_nat_lt : r.toNat < d := by
      have : (r.toNat : ℤ) < (d : ℤ) := by rw [hr_nat]; exact hr_lt
      exact Int.ofNat_lt.mp this
    have hr_zero_nat : r.toNat = 0 := by
      by_contra hne
      have hgt : 0 < r.toNat := Nat.pos_of_ne_zero hne
      have hSr_nat : S (r.toNat : ℤ) := by rw [hr_nat]; exact hSr
      exact hd_min r.toNat hr_nat_lt ⟨hgt, hSr_nat⟩
    have hr_zero : r = 0 := by
      rw [← hr_nat, hr_zero_nat]
      rfl
    refine ⟨q, ?_⟩
    rw [← hdiv_eq, hr_zero, add_zero, mul_comm]
  · left
    intro z hz
    by_contra hz0
    have hnat_pos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
    have hSnat : S (z.natAbs : ℤ) := by
      rcases Int.natAbs_eq z with h | h
      · rw [← h]; exact hz
      · have hneg : (z.natAbs : ℤ) = -z := by
          have := congrArg Neg.neg h
          simp at this
          exact this.symm
        rw [hneg]
        exact hS.2.2 z hz
    exact hpos ⟨z.natAbs, hnat_pos, hSnat⟩

private def extendZero (n : ℕ) : (Fin n → ℤ) →+ (Fin (n + 1) → ℤ) where
  toFun y i := if h : i.1 < n then y ⟨i.1, h⟩ else 0
  map_zero' := by
    funext i
    by_cases h : i.1 < n <;> simp [h]
  map_add' y₁ y₂ := by
    funext i
    by_cases h : i.1 < n <;> simp [h]

private def restrictInit (n : ℕ) : (Fin (n + 1) → ℤ) →+ (Fin n → ℤ) where
  toFun x i := x ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma extendZero_restrictInit {n : ℕ} (x : Fin (n + 1) → ℤ)
    (hx : x ⟨n, Nat.lt_succ_self n⟩ = 0) :
    extendZero n (restrictInit n x) = x := by
  funext i
  change (if h : i.1 < n then x ⟨i.1, Nat.lt_succ_of_lt h⟩ else 0) = x i
  by_cases h : i.1 < n
  · rw [dif_pos h]
  · rw [dif_neg h]
    have hik : i.1 = n := Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.le_of_not_lt h)
    have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hik
    rw [hi, hx]

private lemma subgroup_fin_int_fg :
    ∀ (n : ℕ) (K : (Fin n → ℤ) → Prop), IsAddSubgroupPred K →
      ∃ (k : ℕ) (g : (Fin k → ℤ) →+ (Fin n → ℤ)),
        (∀ c, K (g c)) ∧ (∀ x, K x → ∃ c, g c = x)
  | 0, K, hK => by
    refine ⟨0, 0, ?_, ?_⟩
    · intro _
      exact hK.1
    · intro x _
      refine ⟨0, ?_⟩
      funext i
      exact Fin.elim0 i
  | n + 1, K, hK => by
    let lastIdx : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let K' : (Fin n → ℤ) → Prop := fun y => K (extendZero n y)
    have hK' : IsAddSubgroupPred K' :=
      ⟨by change K (extendZero n 0); rw [map_zero]; exact hK.1,
       fun y₁ y₂ hy₁ hy₂ => by
         change K (extendZero n (y₁ + y₂)); rw [map_add]; exact hK.2.1 _ _ hy₁ hy₂,
       fun y hy => by
         change K (extendZero n (-y)); rw [map_neg]; exact hK.2.2 _ hy⟩
    rcases subgroup_fin_int_fg n K' hK' with ⟨k', g', hg'_mem, hg'_surj⟩
    let S : ℤ → Prop := fun z => ∃ x : Fin (n + 1) → ℤ, K x ∧ x lastIdx = z
    have hS : IsAddSubgroupPred S :=
      ⟨⟨0, hK.1, rfl⟩,
       fun z₁ z₂ ⟨x₁, hx₁, heq₁⟩ ⟨x₂, hx₂, heq₂⟩ =>
         ⟨x₁ + x₂, hK.2.1 x₁ x₂ hx₁ hx₂, by simp [heq₁, heq₂]⟩,
       fun z ⟨x, hx, heq⟩ => ⟨-x, hK.2.2 x hx, by simp [heq]⟩⟩
    rcases exists_gen_int_subgroup hS with htriv | ⟨d, _, ⟨u, huK, hu_last⟩, hd_div⟩
    · refine ⟨k', (extendZero n).comp g', fun c => hg'_mem c, ?_⟩
      intro x hx
      have hx_last : x lastIdx = 0 := htriv (x lastIdx) ⟨x, hx, rfl⟩
      have hK'_res : K' (restrictInit n x) := by
        change K (extendZero n (restrictInit n x))
        rw [extendZero_restrictInit x hx_last]
        exact hx
      rcases hg'_surj (restrictInit n x) hK'_res with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      change extendZero n (g' c) = x
      rw [hc, extendZero_restrictInit x hx_last]
    · let lastHom : (Fin (k' + 1) → ℤ) →+ (Fin (n + 1) → ℤ) :=
        { toFun := fun c => c ⟨k', Nat.lt_succ_self k'⟩ • u
          map_zero' := by simp
          map_add' := fun c₁ c₂ => by
            change (c₁ ⟨k', Nat.lt_succ_self k'⟩ + c₂ ⟨k', Nat.lt_succ_self k'⟩) • u = _
            exact add_zsmul _ _ _ }
      let g : (Fin (k' + 1) → ℤ) →+ (Fin (n + 1) → ℤ) :=
        ((extendZero n).comp (g'.comp (restrictInit k'))) + lastHom
      refine ⟨k' + 1, g, ?_, ?_⟩
      · intro c
        exact hK.2.1 _ _ (hg'_mem (restrictInit k' c))
          (isAddSubgroupPred_zsmul hK (c ⟨k', Nat.lt_succ_self k'⟩) huK)
      · intro x hx
        rcases hd_div (x lastIdx) ⟨x, hx, rfl⟩ with ⟨q, hq⟩
        have hsubK : K (x - q • u) :=
          isAddSubgroupPred_sub hK hx (isAddSubgroupPred_zsmul hK q huK)
        have hsub_last : (x - q • u) lastIdx = 0 := by
          change x lastIdx - q * u lastIdx = 0
          rw [hu_last, hq, sub_self]
        have hK'_res : K' (restrictInit n (x - q • u)) := by
          change K (extendZero n (restrictInit n (x - q • u)))
          rw [extendZero_restrictInit (x - q • u) hsub_last]
          exact hsubK
        rcases hg'_surj (restrictInit n (x - q • u)) hK'_res with ⟨c', hc'⟩
        let c : Fin (k' + 1) → ℤ := fun i =>
          if h : i.1 < k' then c' ⟨i.1, h⟩ else q
        refine ⟨c, ?_⟩
        have hres_c : restrictInit k' c = c' := by
          funext i
          change (if h : i.1 < k' then c' ⟨i.1, h⟩ else q) = c' i
          rw [dif_pos i.2]
        have hlast_c : c ⟨k', Nat.lt_succ_self k'⟩ = q := by
          change (if h : k' < k' then _ else q) = q
          rw [dif_neg (Nat.lt_irrefl k')]
        change extendZero n (g' (restrictInit k' c)) + c ⟨k', Nat.lt_succ_self k'⟩ • u = x
        rw [hres_c, hlast_c, hc', extendZero_restrictInit (x - q • u) hsub_last, sub_add_cancel]

private lemma isFinitelyGenerated_of_injective {A B : Type}
    [AddCommGroup A] [AddCommGroup B] (j : A →+ B) (hj : Function.Injective j)
    (hB : IsFinitelyGenerated B) : IsFinitelyGenerated A := by
  rcases hB with ⟨n, f, hf⟩
  let K : (Fin n → ℤ) → Prop := fun c => ∃ a : A, j a = f c
  have hK : IsAddSubgroupPred K :=
    ⟨⟨0, by rw [map_zero, map_zero]⟩,
     fun c₁ c₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ => ⟨a₁ + a₂, by rw [map_add, map_add, ha₁, ha₂]⟩,
     fun c ⟨a, ha⟩ => ⟨-a, by rw [map_neg, map_neg, ha]⟩⟩
  rcases subgroup_fin_int_fg n K hK with ⟨k, g, hg_mem, hg_surj⟩
  let genA : Fin k → A := fun m => Classical.choose (hg_mem (stdBasis k m))
  have hgenA : ∀ m : Fin k, j (genA m) = f (g (stdBasis k m)) :=
    fun m => Classical.choose_spec (hg_mem (stdBasis k m))
  refine ⟨k, mkFinIntHom genA, ?_⟩
  intro a
  rcases hf (j a) with ⟨x, hx⟩
  rcases hg_surj x ⟨a, hx.symm⟩ with ⟨c, hc⟩
  refine ⟨c, hj ?_⟩
  have hcomm : j (mkFinIntHom genA c) = f (g c) := by
    change j (Finset.univ.sum (fun m : Fin k => c m • genA m)) = (f.comp g) c
    rw [map_sum, hom_fin_int_eq_sum (f.comp g) c]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_zsmul, hgenA m]
    rfl
  rw [hcomm, hc, hx]

/-! ### Part 3: Effective Divisors & Curve Picard Group over a Finite Field -/

private lemma finset_sum_nonneg_int {α : Type} {s : Finset α} {f : α → ℤ}
    (hf : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ s.sum f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact le_refl 0
  | @insert b t hbt ih =>
    rw [Finset.sum_insert hbt]
    have hb : 0 ≤ f b := hf b (Finset.mem_insert_self b t)
    have ht : 0 ≤ t.sum f := ih (fun a ha => hf a (Finset.mem_insert_of_mem ha))
    exact Int.add_nonneg hb ht

private lemma finset_single_le_sum_int {α : Type} {s : Finset α} {f : α → ℤ}
    (hf : ∀ a ∈ s, 0 ≤ f a) {a : α} (ha : a ∈ s) : f a ≤ s.sum f := by
  classical
  rw [← Finset.add_sum_erase s f ha]
  have hrest : 0 ≤ (s.erase a).sum f :=
    finset_sum_nonneg_int (fun b hb => hf b (Finset.mem_of_mem_erase hb))
  exact Int.le_add_of_nonneg_right hrest

private lemma divDegree_single {P : Type} (deg : P → ℕ) (v : P) (n : ℤ) :
    divDegree deg (Finsupp.single v n) = n * (deg v : ℤ) := by
  change (Finsupp.single v n).sum (fun u k => k * (deg u : ℤ)) = n * (deg v : ℤ)
  exact Finsupp.sum_single_index (zero_mul _)

private lemma effDiv_isFiniteType {P : Type} (deg : P → ℕ)
    (hpos : ∀ v : P, 0 < deg v)
    (hfin : ∀ d : ℕ, ∃ S : Finset P, ∀ v : P, deg v ≤ d → v ∈ S)
    (d : ℕ) : IsFiniteType (EffDiv deg d) := by
  classical
  by_cases hne : Nonempty (EffDiv deg d)
  · rcases hne with ⟨D₀⟩
    rcases hfin d with ⟨S, hS⟩
    let L : List P := S.toList
    let k : ℕ := L.length
    let eS : Fin k → P := fun i => L[i]
    have heS_inj : Function.Injective eS := by
      intro i j hij
      have hnd : L.Nodup := Finset.nodup_toList S
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
    let mkDiv : (Fin k → Fin (d + 1)) → (P →₀ ℤ) := fun w =>
      Finset.univ.sum (fun i : Fin k => Finsupp.single (eS i) ((w i).1 : ℤ))
    let φ : (Fin k → Fin (d + 1)) → EffDiv deg d := fun w =>
      if h : IsEffective (mkDiv w) ∧ divDegree deg (mkDiv w) = (d : ℤ) then
        ⟨mkDiv w, h⟩
      else D₀
    refine isFiniteType_of_surjective (isFiniteType_fin_fun k d) φ ?_
    intro ⟨D, hEff, hDeg⟩
    have hterm_nonneg : ∀ v : P, 0 ≤ D v * (deg v : ℤ) := fun v =>
      Int.mul_nonneg (hEff v) (Int.natCast_nonneg (deg v))
    have hterm_le : ∀ v ∈ D.support, D v * (deg v : ℤ) ≤ (d : ℤ) := by
      intro v hv
      rw [← hDeg]
      change D v * (deg v : ℤ) ≤ D.support.sum (fun u => D u * (deg u : ℤ))
      exact finset_single_le_sum_int (fun u _ => hterm_nonneg u) hv
    have hcoeff_le : ∀ v : P, D v ≤ (d : ℤ) := by
      intro v
      by_cases hv : v ∈ D.support
      · have hle := hterm_le v hv
        have hd1 : (1 : ℤ) ≤ (deg v : ℤ) := Int.ofNat_le.mpr (hpos v)
        have hmul : D v * 1 ≤ D v * (deg v : ℤ) :=
          Int.mul_le_mul_of_nonneg_left hd1 (hEff v)
        omega
      · have h0 : D v = 0 := Finsupp.notMem_support_iff.mp hv
        rw [h0]
        exact Int.natCast_nonneg d
    have hsupp_sub : ∀ v ∈ D.support, v ∈ S := by
      intro v hv
      have hle := hterm_le v hv
      have hDv_pos : (1 : ℤ) ≤ D v := by
        have hne0 : D v ≠ 0 := Finsupp.mem_support_iff.mp hv
        have hge0 : 0 ≤ D v := hEff v
        omega
      have hmul : 1 * (deg v : ℤ) ≤ D v * (deg v : ℤ) :=
        Int.mul_le_mul_of_nonneg_right hDv_pos (Int.natCast_nonneg (deg v))
      have hdeg_le_int : (deg v : ℤ) ≤ (d : ℤ) := by omega
      exact hS v (Int.ofNat_le.mp hdeg_le_int)
    let w : Fin k → Fin (d + 1) := fun i =>
      ⟨(D (eS i)).toNat, by
        have h1 : ((D (eS i)).toNat : ℤ) = D (eS i) := Int.toNat_of_nonneg (hEff (eS i))
        have h2 : ((D (eS i)).toNat : ℤ) ≤ (d : ℤ) := by rw [h1]; exact hcoeff_le (eS i)
        exact Nat.lt_succ_of_le (Int.ofNat_le.mp h2)⟩
    have hmk_eq : mkDiv w = D := by
      ext v
      change (Finset.univ.sum (fun i : Fin k => Finsupp.single (eS i) ((w i).1 : ℤ))) v = D v
      rw [Finsupp.finsetSum_apply]
      by_cases hv : v ∈ S
      · have hvL : v ∈ L := (Finset.mem_toList).mpr hv
        rcases List.getElem_of_mem hvL with ⟨idx, hidx, hv_eq⟩
        let i₀ : Fin k := ⟨idx, hidx⟩
        have heS_i₀ : eS i₀ = v := hv_eq
        rw [Finset.sum_eq_single i₀]
        · rw [heS_i₀, Finsupp.single_eq_same]
          change ((D (eS i₀)).toNat : ℤ) = D v
          rw [heS_i₀]
          exact Int.toNat_of_nonneg (hEff v)
        · intro j _ hji
          have hne_v : eS j ≠ v := fun heq => hji (heS_inj (heq.trans heS_i₀.symm))
          rw [Finsupp.single_eq_of_ne hne_v.symm]
        · intro hi₀
          exact (hi₀ (Finset.mem_univ i₀)).elim
      · have hDv0 : D v = 0 := by
          by_contra hne0
          exact hv (hsupp_sub v (Finsupp.mem_support_iff.mpr hne0))
        rw [hDv0]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne_v : eS j ≠ v := by
          intro heq
          have hmemL : eS j ∈ L := List.getElem_mem j.2
          rw [heq] at hmemL
          exact hv ((Finset.mem_toList).mp hmemL)
        rw [Finsupp.single_eq_of_ne hne_v.symm]
    refine ⟨w, ?_⟩
    have hcond : IsEffective (mkDiv w) ∧ divDegree deg (mkDiv w) = (d : ℤ) := by
      rw [hmk_eq]
      exact ⟨hEff, hDeg⟩
    have hφ : φ w = ⟨mkDiv w, hcond⟩ := dif_pos hcond
    rw [hφ]
    exact Subtype.ext hmk_eq
  · refine ⟨0, Fin.elim0, ?_⟩
    intro D
    exact (hne ⟨D⟩).elim

private lemma picardZero_isFiniteType {P : Type} (deg : P → ℕ) (Prin : PrincipalSubgroup deg)
    (hpos : ∀ v : P, 0 < deg v)
    (hfin : ∀ d : ℕ, ∃ S : Finset P, ∀ v : P, deg v ≤ d → v ∈ S)
    (v₀ : P) (g : ℕ) (hRR : HasRiemannRochBound Prin g) :
    IsFiniteType (PicardZero Prin) := by
  let d₀ : ℕ := g * deg v₀
  let D₀ : P →₀ ℤ := Finsupp.single v₀ (g : ℤ)
  have hD₀_deg : divDegree deg D₀ = (d₀ : ℤ) := by
    rw [divDegree_single]
    exact (Int.natCast_mul g (deg v₀)).symm
  let ψ : EffDiv deg d₀ → PicardZero Prin := fun ⟨E, _, hEdeg⟩ =>
    ⟨Quotient.mk (linEquivSetoid Prin) (E - D₀), by
      change divDegree deg (E - D₀) = 0
      rw [map_sub, hEdeg, hD₀_deg, sub_self]⟩
  refine isFiniteType_of_surjective (effDiv_isFiniteType deg hpos hfin d₀) ψ ?_
  intro ⟨x, hx0⟩
  refine Quotient.inductionOn x (fun D hD0 => ?_) hx0
  have hD_deg : divDegree deg D = 0 := hD0
  have hge : (g : ℤ) ≤ divDegree deg (D + D₀) := by
    rw [map_add, hD_deg, zero_add, hD₀_deg]
    have hg_le : g ≤ g * deg v₀ := Nat.le_mul_of_pos_right g (hpos v₀)
    exact Int.ofNat_le.mpr hg_le
  rcases hRR (D + D₀) hge with ⟨E, hEffE, hPrin⟩
  have hEdeg : divDegree deg E = (d₀ : ℤ) := by
    have h0 : divDegree deg ((D + D₀) - E) = 0 := Prin.deg_eq_zero hPrin
    rw [map_sub, sub_eq_zero, map_add, hD_deg, zero_add, hD₀_deg] at h0
    exact h0.symm
  refine ⟨⟨E, hEffE, hEdeg⟩, Subtype.ext ?_⟩
  change Quotient.mk (linEquivSetoid Prin) (E - D₀) = Quotient.mk (linEquivSetoid Prin) D
  apply Quotient.sound
  change Prin.mem ((E - D₀) - D)
  have heq : (E - D₀) - D = -((D + D₀) - E) := by
    rw [neg_sub, sub_sub, add_comm D₀ D]
  rw [heq]
  exact Prin.neg_mem hPrin

private lemma picard_splitting_and_fg {P : Type} (deg : P → ℕ) (Prin : PrincipalSubgroup deg)
    (hpos : ∀ v : P, 0 < deg v) (v₀ : P)
    (hPic0_fin : IsFiniteType (PicardZero Prin)) :
    IsFinitelyGenerated (PicardGroup Prin) ∧
      ∃ e : PicardGroup Prin, ∀ x : PicardGroup Prin,
        ∃ (k : ℤ) (t : PicardZero Prin),
          x = k • e + t.1 ∧ ∀ k' t', x = k' • e + t'.1 → k' = k ∧ t' = t := by
  let S : ℤ → Prop := fun z => ∃ x : PicardGroup Prin, picDegree Prin x = z
  have hS : IsAddSubgroupPred S :=
    ⟨⟨0, map_zero (picDegree Prin)⟩,
     fun z₁ z₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩,
     fun z ⟨x, hx⟩ => ⟨-x, by rw [map_neg, hx]⟩⟩
  have hnon_triv : ¬ ∀ z, S z → z = 0 := by
    intro hall
    let x₀ : PicardGroup Prin := Quotient.mk (linEquivSetoid Prin) (Finsupp.single v₀ 1)
    have hx₀ : picDegree Prin x₀ = (deg v₀ : ℤ) := by
      change divDegree deg (Finsupp.single v₀ 1) = (deg v₀ : ℤ)
      rw [divDegree_single, one_mul]
    have h0 : (deg v₀ : ℤ) = 0 := hall (deg v₀ : ℤ) ⟨x₀, hx₀⟩
    have h0nat : deg v₀ = 0 := Int.ofNat_eq_zero.mp h0
    exact (Nat.ne_of_gt (hpos v₀)) h0nat
  rcases exists_gen_int_subgroup hS with htriv | ⟨δ, hδ_pos, ⟨e, he_deg⟩, hδ_div⟩
  · exact (hnon_triv htriv).elim
  · have hsplit : ∀ x : PicardGroup Prin,
        ∃ (k : ℤ) (t : PicardZero Prin),
          x = k • e + t.1 ∧ ∀ k' t', x = k' • e + t'.1 → k' = k ∧ t' = t := by
      intro x
      rcases hδ_div (picDegree Prin x) ⟨x, rfl⟩ with ⟨k, hk⟩
      let t : PicardZero Prin :=
        ⟨x - k • e, by
          rw [map_sub, map_zsmul, he_deg, zsmul_eq_mul, Int.cast_id, hk, sub_self]⟩
      refine ⟨k, t, ?_, ?_⟩
      · change x = k • e + (x - k • e)
        rw [add_sub_cancel]
      · intro k' t' hEq
        have hdeg_eq : picDegree Prin (k' • e + t'.1) = picDegree Prin (k • e + t.1) := by
          rw [← hEq]
          change picDegree Prin x = picDegree Prin (k • e + (x - k • e))
          rw [add_sub_cancel]
        rw [map_add, map_add, map_zsmul, map_zsmul, he_deg, t'.2, t.2, add_zero, add_zero,
            zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id] at hdeg_eq
        have hk' : k' = k :=
          mul_right_cancel₀ (Int.ne_of_gt (Int.ofNat_lt.mpr hδ_pos)) hdeg_eq
        subst hk'
        have ht' : t'.1 = t.1 := by
          have h1 : k' • e + t'.1 = k' • e + t.1 := by
            rw [← hEq]
            change x = k' • e + (x - k' • e)
            rw [add_sub_cancel]
          exact add_left_cancel h1
        exact ⟨rfl, Subtype.ext ht'⟩
    have hPic0_fg : IsFinitelyGenerated (PicardZero Prin) :=
      isFinitelyGenerated_of_isFiniteType hPic0_fin
    rcases hPic0_fg with ⟨m, f₀, hf₀⟩
    let incl : PicardZero Prin →+ PicardGroup Prin :=
      { toFun := Subtype.val
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let lastHom : (Fin (m + 1) → ℤ) →+ PicardGroup Prin :=
      { toFun := fun c => c ⟨m, Nat.lt_succ_self m⟩ • e
        map_zero' := by simp
        map_add' := fun c₁ c₂ => by
          change (c₁ ⟨m, Nat.lt_succ_self m⟩ + c₂ ⟨m, Nat.lt_succ_self m⟩) • e = _
          exact add_zsmul _ _ _ }
    let f : (Fin (m + 1) → ℤ) →+ PicardGroup Prin :=
      lastHom + incl.comp (f₀.comp (restrictInit m))
    refine ⟨⟨m + 1, f, ?_⟩, e, hsplit⟩
    intro x
    rcases hsplit x with ⟨k, t, hxt, _⟩
    rcases hf₀ t with ⟨c₀, hc₀⟩
    let c : Fin (m + 1) → ℤ := fun i => if h : i.1 < m then c₀ ⟨i.1, h⟩ else k
    refine ⟨c, ?_⟩
    have hres : restrictInit m c = c₀ := by
      funext i
      change (if h : i.1 < m then c₀ ⟨i.1, h⟩ else k) = c₀ i
      rw [dif_pos i.2]
    have hlast : c ⟨m, Nat.lt_succ_self m⟩ = k := by
      change (if h : m < m then _ else k) = k
      rw [dif_neg (Nat.lt_irrefl m)]
    change c ⟨m, Nat.lt_succ_self m⟩ • e + (f₀ (restrictInit m c)).1 = x
    rw [hlast, hres, hc₀, ← hxt]

end OMA.S_mo_293777.Proof

theorem OMA.solution : type_of% @OMA.S_mo_293777.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Pic0 Pic NS _ _ _ i p hex hNS
    exact ⟨fun hPic => OMA.S_mo_293777.Proof.isFinitelyGenerated_of_injective i hex.1 hPic,
           fun hPic0 => OMA.S_mo_293777.Proof.isFinitelyGenerated_of_shortExact i p hex hPic0 hNS⟩
  · intro Pic0 Pic NS A_k NS_bar _ _ _ _ i p j₀ j₁ hex hj₀ hAk hj₁ hNSbar
    have hPic0_fin : OMA.S_mo_293777.IsFiniteType Pic0 :=
      OMA.S_mo_293777.Proof.isFiniteType_of_injective j₀ hj₀ hAk
    have hPic0_fg : OMA.S_mo_293777.IsFinitelyGenerated Pic0 :=
      OMA.S_mo_293777.Proof.isFinitelyGenerated_of_isFiniteType hPic0_fin
    have hNS_fg : OMA.S_mo_293777.IsFinitelyGenerated NS :=
      OMA.S_mo_293777.Proof.isFinitelyGenerated_of_injective j₁ hj₁ hNSbar
    exact ⟨hPic0_fin,
           OMA.S_mo_293777.Proof.isFinitelyGenerated_of_shortExact i p hex hPic0_fg hNS_fg⟩
  · intro P deg Prin hpos hfin
    refine ⟨fun d => OMA.S_mo_293777.Proof.effDiv_isFiniteType deg hpos hfin d, ?_⟩
    intro v₀ g hRR
    have hPic0_fin : OMA.S_mo_293777.IsFiniteType (OMA.S_mo_293777.PicardZero Prin) :=
      OMA.S_mo_293777.Proof.picardZero_isFiniteType deg Prin hpos hfin v₀ g hRR
    obtain ⟨hPic_fg, hsplit⟩ :=
      OMA.S_mo_293777.Proof.picard_splitting_and_fg deg Prin hpos v₀ hPic0_fin
    exact ⟨hPic0_fin, hPic_fg, hsplit⟩
