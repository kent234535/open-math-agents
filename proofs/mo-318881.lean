import OMAStatements.S_mo_318881
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OMA.P_mo_318881

open LinearMap

section Part1

private lemma exists_separating_fin {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    {M : Type} [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [Module.Finite K M] {I : Type} (ι : M →ₗ[A] (I → A)) (hι : Function.Injective ι) :
    ∀ (d : ℕ) (W : Submodule K M), Module.finrank K W ≤ d →
      ∃ f : M →ₗ[A] (Fin d → A), ∀ x ∈ W, f x = 0 → x = 0 := by
  intro d
  induction d with
  | zero =>
    intro W hW
    have hW0 : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
    refine ⟨0, fun x hx _ => ?_⟩
    rw [hW0] at hx
    exact hx
  | succ d ih =>
    intro W hW
    by_cases hbot : W = ⊥
    · refine ⟨0, fun x hx _ => ?_⟩
      rw [hbot] at hx
      exact hx
    · obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
        by_contra h
        push Not at h
        apply hbot
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨fun hx => h x hx, fun hx => hx ▸ W.zero_mem⟩
      have hιw : ι w ≠ 0 := fun h0 => hw0 (hι (by rw [h0, map_zero]))
      have hex : ∃ i : I, ι w i ≠ 0 := by
        by_contra h
        push Not at h
        exact hιw (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      let φ : M →ₗ[A] A := (LinearMap.proj i₀).comp ι
      let W' : Submodule K M := W ⊓ (LinearMap.ker φ).restrictScalars K
      have hW'lt : W' < W := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro heq
        have hwW' : w ∈ W' := heq ▸ hwW
        have hwker : φ w = 0 := hwW'.2
        exact hi₀ hwker
      have hfinlt : Module.finrank K W' < Module.finrank K W :=
        Submodule.finrank_lt_finrank_of_lt hW'lt
      have hW'le : Module.finrank K W' ≤ d := Nat.le_of_lt_succ (lt_of_lt_of_le hfinlt hW)
      obtain ⟨f', hf'⟩ := ih W' hW'le
      let f : M →ₗ[A] (Fin (d + 1) → A) :=
        { toFun := fun x => Fin.cons (φ x) (f' x)
          map_add' := fun x y => by
            funext j
            refine Fin.cases ?_ ?_ j <;> simp
          map_smul' := fun a x => by
            funext j
            refine Fin.cases ?_ ?_ j <;> simp }
      refine ⟨f, fun x hxW hfx => ?_⟩
      have hφx : φ x = 0 := by
        have h0 := congr_fun hfx 0
        simpa [f] using h0
      have hf'x : f' x = 0 := by
        funext j
        have hj := congr_fun hfx j.succ
        simpa [f] using hj
      exact hf' x ⟨hxW, hφx⟩ hf'x

private lemma essential_upper_bound {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    {M : Type} [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [Module.Finite K M] {I : Type} (ι : M →ₗ[A] (I → A)) (hι : Function.Injective ι)
    (S : Submodule A M) (hS : ∀ N : Submodule A M, N ≠ ⊥ → N ⊓ S ≠ ⊥) :
    ∃ f : M →ₗ[A] (Fin (Module.finrank K (S.restrictScalars K)) → A),
      Function.Injective f := by
  obtain ⟨f, hf⟩ := exists_separating_fin ι hι (Module.finrank K (S.restrictScalars K))
    (S.restrictScalars K) le_rfl
  refine ⟨f, ?_⟩
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  have hinter : LinearMap.ker f ⊓ S ≠ ⊥ := hS (LinearMap.ker f) hne
  apply hinter
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_bot]
  exact ⟨fun ⟨hfx, hxS⟩ => hf x hxS hfx, fun hx => by subst hx; exact ⟨map_zero f, S.zero_mem⟩⟩

private lemma full_upper_bound {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    {M : Type} [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [Module.Finite K M] {I : Type} (ι : M →ₗ[A] (I → A)) (hι : Function.Injective ι) :
    ∃ f : M →ₗ[A] (Fin (Module.finrank K M) → A), Function.Injective f := by
  have htop : ∀ N : Submodule A M, N ≠ ⊥ → N ⊓ (⊤ : Submodule A M) ≠ ⊥ := by
    intro N hN
    simpa using hN
  obtain ⟨f, hf⟩ := essential_upper_bound (K := K) ι hι ⊤ htop
  have heq : Module.finrank K ((⊤ : Submodule A M).restrictScalars K) = Module.finrank K M :=
    (Submodule.topEquiv (R := K) (M := M)).finrank_eq
  refine ⟨(LinearEquiv.funCongrLeft A A (finCongr heq.symm)).toLinearMap.comp f, ?_⟩
  exact (LinearEquiv.funCongrLeft A A (finCongr heq.symm)).injective.comp hf

private lemma projective_submodule_bound {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    {P : Type} [AddCommGroup P] [Module A P] [Module K P] [IsScalarTower K A P]
    {I : Type} (p : (I → A) →ₗ[A] P) (s : P →ₗ[A] (I → A)) (hps : p.comp s = LinearMap.id)
    (M : Submodule A P) [Module.Finite K (M.restrictScalars K)] :
    ∃ f : M →ₗ[A] (Fin (Module.finrank K (M.restrictScalars K)) → A),
      Function.Injective f := by
  have hs : Function.Injective s := by
    intro x y hxy
    have hx : p (s x) = x := LinearMap.congr_fun hps x
    have hy : p (s y) = y := LinearMap.congr_fun hps y
    rw [← hx, ← hy, hxy]
  have hι : Function.Injective (s.comp M.subtype) := hs.comp Subtype.val_injective
  exact @full_upper_bound K _ A _ _ M _ _ (M.restrictScalars K).module
    ⟨fun c a x => Subtype.ext (smul_assoc c a (x : P))⟩
    ‹Module.Finite K (M.restrictScalars K)› I (s.comp M.subtype) hι

end Part1

section Part2

private lemma annihilator_lower_bound {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    [Module.Finite K A] {M : Type} [AddCommGroup M] [Module A M] [Module K M]
    [IsScalarTower K A M] [Module.Finite K M] (J : Set A) (n : ℕ)
    (f : M →ₗ[A] (Fin n → A)) (hf : Function.Injective f) :
    let annM : Submodule K M :=
      { carrier := {x : M | ∀ a ∈ J, a • x = 0}
        add_mem' := fun hx hy a ha => by rw [smul_add, hx a ha, hy a ha, add_zero]
        zero_mem' := fun a _ => smul_zero a
        smul_mem' := fun c x hx a ha => by
          rw [← algebraMap_smul A c x, ← mul_smul, ← Algebra.commutes, mul_smul,
            hx a ha, smul_zero] }
    let annA : Submodule K A :=
      { carrier := {r : A | ∀ a ∈ J, a * r = 0}
        add_mem' := fun hx hy a ha => by rw [mul_add, hx a ha, hy a ha, add_zero]
        zero_mem' := fun a _ => mul_zero a
        smul_mem' := fun c r hr a ha => by
          rw [Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc,
            hr a ha, mul_zero] }
    Module.finrank K annM ≤ n * Module.finrank K annA := by
  intro annM annA
  let g : annM →ₗ[K] (Fin n → annA) :=
    { toFun := fun x i =>
        ⟨f x.1 i, fun a ha => by
          have h1 : a • f x.1 = f (a • x.1) := (f.map_smul a x.1).symm
          have h2 : a • x.1 = 0 := x.2 a ha
          have h3 : (a • f x.1) i = 0 := by rw [h1, h2, map_zero]; rfl
          simpa [Pi.smul_apply, smul_eq_mul] using h3⟩
      map_add' := fun x y => by
        funext i
        apply Subtype.ext
        simp
      map_smul' := fun c x => by
        funext i
        apply Subtype.ext
        have hsm : f (c • x.1) = c • f x.1 := by
          rw [← algebraMap_smul A c x.1, f.map_smul]
          funext j
          simp [Pi.smul_apply, Algebra.smul_def]
        exact congr_fun hsm i }
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply hf
    funext i
    have hi := congr_fun hxy i
    exact congr_arg Subtype.val hi
  have hle : Module.finrank K annM ≤ Module.finrank K (Fin n → annA) :=
    LinearMap.finrank_le_finrank_of_injective hg
  have hpi : Module.finrank K (Fin n → annA) = n * Module.finrank K annA := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  exact hpi ▸ hle

end Part2

section Part3

private abbrev D2 (K : Type) [Field K] := DualNumber (DualNumber K)

private def D2_mk {K : Type} [Field K] (a0 a1 a2 a3 : K) : D2 K :=
  TrivSqZeroExt.inl (TrivSqZeroExt.inl a0 + TrivSqZeroExt.inr a1) +
  TrivSqZeroExt.inr (TrivSqZeroExt.inl a2 + TrivSqZeroExt.inr a3)

private lemma D2_fst_fst_mk {K : Type} [Field K] (a0 a1 a2 a3 : K) :
    (D2_mk a0 a1 a2 a3).fst.fst = a0 := by simp [D2_mk]

private lemma D2_fst_snd_mk {K : Type} [Field K] (a0 a1 a2 a3 : K) :
    (D2_mk a0 a1 a2 a3).fst.snd = a1 := by simp [D2_mk]

private lemma D2_snd_fst_mk {K : Type} [Field K] (a0 a1 a2 a3 : K) :
    (D2_mk a0 a1 a2 a3).snd.fst = a2 := by simp [D2_mk]

private lemma D2_snd_snd_mk {K : Type} [Field K] (a0 a1 a2 a3 : K) :
    (D2_mk a0 a1 a2 a3).snd.snd = a3 := by simp [D2_mk]

private lemma D2_fst_fst_sum {K : Type} [Field K] {ι : Type} (s : Finset ι) (f : ι → D2 K) :
    (∑ i ∈ s, f i).fst.fst = ∑ i ∈ s, (f i).fst.fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; simp [ih]

private lemma D2_fst_snd_sum {K : Type} [Field K] {ι : Type} (s : Finset ι) (f : ι → D2 K) :
    (∑ i ∈ s, f i).fst.snd = ∑ i ∈ s, (f i).fst.snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; simp [ih]

private lemma D2_snd_fst_sum {K : Type} [Field K] {ι : Type} (s : Finset ι) (f : ι → D2 K) :
    (∑ i ∈ s, f i).snd.fst = ∑ i ∈ s, (f i).snd.fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; simp [ih]

private lemma D2_snd_snd_sum {K : Type} [Field K] {ι : Type} (s : Finset ι) (f : ι → D2 K) :
    (∑ i ∈ s, f i).snd.snd = ∑ i ∈ s, (f i).snd.snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; simp [ih]

private lemma D2_ext {K : Type} [Field K] {a b : D2 K}
    (h0 : a.fst.fst = b.fst.fst) (h1 : a.fst.snd = b.fst.snd)
    (h2 : a.snd.fst = b.snd.fst) (h3 : a.snd.snd = b.snd.snd) : a = b := by
  apply TrivSqZeroExt.ext
  · exact TrivSqZeroExt.ext h0 h1
  · exact TrivSqZeroExt.ext h2 h3

private lemma D2_finrank {K : Type} [Field K] : Module.finrank K (D2 K) = 4 := by
  let e : (Fin 4 → K) ≃ₗ[K] D2 K :=
    { toFun := fun c => D2_mk (c 0) (c 1) (c 2) (c 3)
      invFun := fun a i =>
        match i with
        | ⟨0, _⟩ => a.fst.fst
        | ⟨1, _⟩ => a.fst.snd
        | ⟨2, _⟩ => a.snd.fst
        | ⟨3, _⟩ => a.snd.snd
      map_add' := fun c d => by
        apply D2_ext <;> simp [D2_mk]
      map_smul' := fun r c => by
        apply D2_ext <;> simp [D2_mk]
      left_inv := fun c => by
        funext i
        fin_cases i <;> simp [D2_mk]
      right_inv := fun a => by
        apply D2_ext <;> simp [D2_mk] }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

private def xA {K : Type} [Field K] : D2 K := D2_mk 0 1 0 0
private def yA {K : Type} [Field K] : D2 K := D2_mk 0 0 1 0

private lemma xA_mul_coords {K : Type} [Field K] (a : D2 K) :
    (xA * a).fst.fst = 0 ∧ (xA * a).fst.snd = a.fst.fst ∧
    (xA * a).snd.fst = 0 ∧ (xA * a).snd.snd = a.snd.fst := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [xA, D2_mk]

private lemma yA_mul_coords {K : Type} [Field K] (a : D2 K) :
    (yA * a).fst.fst = 0 ∧ (yA * a).fst.snd = 0 ∧
    (yA * a).snd.fst = a.fst.fst ∧ (yA * a).snd.snd = a.fst.snd := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [yA, D2_mk]

private lemma mul_coords_of_fst_fst_zero {K : Type} [Field K] (a b : D2 K)
    (hb : b.fst.fst = 0) :
    (a * b).fst.fst = 0 ∧
    (a * b).fst.snd = a.fst.fst * b.fst.snd ∧
    (a * b).snd.fst = a.fst.fst * b.snd.fst := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [hb]

private lemma algebraMap_D2_mul {K : Type} [Field K] (r : K) (a : D2 K) :
    algebraMap K (D2 K) r * a = r • a := by
  rw [← Algebra.smul_def]

private def M_pred {K : Type} [Field K] (m : ℕ) (v : Fin m → D2 K) : Prop :=
  (∀ i : Fin m, (v i).fst.fst = 0) ∧
  (∀ (i : ℕ) (hi : i + 1 < m),
    (v ⟨i, Nat.lt_of_succ_lt hi⟩).fst.snd = (v ⟨i + 1, hi⟩).snd.fst)

private def M_sub (K : Type) [Field K] (m : ℕ) : Submodule (D2 K) (Fin m → D2 K) where
  carrier := {v | M_pred m v}
  add_mem' := fun {u v} hu hv =>
    ⟨fun i => by simp [hu.1 i, hv.1 i],
     fun i hi => by simp [hu.2 i hi, hv.2 i hi]⟩
  zero_mem' := ⟨fun _ => by simp, fun _ _ => by simp⟩
  smul_mem' := fun a {v} hv =>
    ⟨fun i => (mul_coords_of_fst_fst_zero a (v i) (hv.1 i)).1,
     fun i hi => by
       have h1 := (mul_coords_of_fst_fst_zero a (v ⟨i, Nat.lt_of_succ_lt hi⟩)
         (hv.1 ⟨i, Nat.lt_of_succ_lt hi⟩)).2.1
       have h2 := (mul_coords_of_fst_fst_zero a (v ⟨i + 1, hi⟩) (hv.1 ⟨i + 1, hi⟩)).2.2
       simp only [Pi.smul_apply, smul_eq_mul]
       rw [h1, h2, hv.2 i hi]⟩

private def M_sub_K (K : Type) [Field K] (m : ℕ) : Submodule K (Fin m → D2 K) where
  carrier := {v | M_pred m v}
  add_mem' := fun {u v} hu hv =>
    ⟨fun i => by simp [hu.1 i, hv.1 i],
     fun i hi => by simp [hu.2 i hi, hv.2 i hi]⟩
  zero_mem' := ⟨fun _ => by simp, fun _ _ => by simp⟩
  smul_mem' := fun r {v} hv =>
    ⟨fun i => by simp [hv.1 i],
     fun i hi => by simp [hv.2 i hi]⟩

private def coeff_c {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m) (v : M_sub K m)
    (j : Fin (m + 1)) : K :=
  if h : j.1 < m then (v.1 ⟨j.1, h⟩).snd.fst
  else (v.1 ⟨m - 1, by omega⟩).fst.snd

private lemma coeff_c_castSucc {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m) (v : M_sub K m)
    (i : Fin m) : coeff_c hm v i.castSucc = (v.1 i).snd.fst := by
  simp [coeff_c, i.isLt]

private lemma coeff_c_succ {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m) (v : M_sub K m)
    (i : Fin m) : coeff_c hm v i.succ = (v.1 i).fst.snd := by
  unfold coeff_c
  by_cases h : i.1 + 1 < m
  · simp only [Fin.val_succ, dif_pos h]
    exact (v.2.2 i.1 h).symm
  · simp only [Fin.val_succ, dif_neg h]
    have hi : (⟨m - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
    rw [hi]

private lemma M_sub_K_finrank {K : Type} [Field K] (m : ℕ) (hm : 1 ≤ m) :
    Module.finrank K (M_sub_K K m) = 2 * m + 1 := by
  let e : ((Fin (m + 1) → K) × (Fin m → K)) ≃ₗ[K] M_sub_K K m :=
    { toFun := fun p =>
        ⟨fun i => D2_mk 0 (p.1 i.succ) (p.1 i.castSucc) (p.2 i),
         ⟨fun i => D2_fst_fst_mk _ _ _ _,
          fun i hi => by
            rw [D2_fst_snd_mk, D2_snd_fst_mk]
            rfl⟩⟩
      invFun := fun v =>
        (fun j => if h : j.1 < m then (v.1 ⟨j.1, h⟩).snd.fst
                  else (v.1 ⟨m - 1, by omega⟩).fst.snd,
         fun i => (v.1 i).snd.snd)
      map_add' := fun p q => by
        apply Subtype.ext
        funext i
        apply D2_ext <;> simp [D2_mk]
      map_smul' := fun r p => by
        apply Subtype.ext
        funext i
        apply D2_ext <;> simp [D2_mk]
      left_inv := fun ⟨c, d⟩ => by
        apply Prod.ext
        · funext j
          by_cases h : j.1 < m
          · simp only [dif_pos h, D2_snd_fst_mk]
            rfl
          · simp only [dif_neg h, D2_fst_snd_mk]
            congr 1
            apply Fin.ext
            simp only [Fin.val_succ]
            omega
        · funext i
          simp [D2_snd_snd_mk]
      right_inv := fun v => by
        apply Subtype.ext
        funext i
        apply D2_ext
        · rw [D2_fst_fst_mk, v.2.1 i]
        · rw [D2_fst_snd_mk]
          exact coeff_c_succ hm ⟨v.1, v.2⟩ i
        · rw [D2_snd_fst_mk]
          exact coeff_c_castSucc hm ⟨v.1, v.2⟩ i
        · rw [D2_snd_snd_mk] }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  omega

private def u_vec {K : Type} [Field K] {m : ℕ} (j : Fin (m + 1)) : M_sub K m :=
  ⟨fun i => D2_mk 0 (if i.succ = j then 1 else 0) (if i.castSucc = j then 1 else 0) 0,
   ⟨fun _ => D2_fst_fst_mk _ _ _ _,
    fun i hi => by
      rw [D2_fst_snd_mk, D2_snd_fst_mk]
      congr 1⟩⟩

private def s_vec {K : Type} [Field K] {m : ℕ} (i : Fin m) : M_sub K m :=
  ⟨fun k => D2_mk 0 0 0 (if k = i then 1 else 0),
   ⟨fun _ => D2_fst_fst_mk _ _ _ _,
    fun _ _ => by rw [D2_fst_snd_mk, D2_snd_fst_mk]⟩⟩

private lemma yA_smul_u_zero {K : Type} [Field K] {m : ℕ} :
    (yA : D2 K) • (u_vec (K := K) (m := m) 0) = 0 := by
  apply Subtype.ext
  funext i
  have hy := yA_mul_coords ((u_vec (K := K) (m := m) 0).1 i)
  apply D2_ext
  · simpa using hy.1
  · simpa using hy.2.1
  · simpa [u_vec, D2_fst_fst_mk] using hy.2.2.1
  · have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
    simpa [u_vec, D2_fst_snd_mk, hne] using hy.2.2.2

private lemma xA_smul_u_last {K : Type} [Field K] {m : ℕ} :
    (xA : D2 K) • (u_vec (K := K) (m := m) (Fin.last m)) = 0 := by
  apply Subtype.ext
  funext i
  have hx := xA_mul_coords ((u_vec (K := K) (m := m) (Fin.last m)).1 i)
  apply D2_ext
  · simpa using hx.1
  · simpa [u_vec, D2_fst_fst_mk] using hx.2.1
  · simpa using hx.2.2.1
  · have hne : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
    simpa [u_vec, D2_snd_fst_mk, hne] using hx.2.2.2

private lemma xA_smul_u_castSucc {K : Type} [Field K] {m : ℕ} (j : Fin m) :
    (xA : D2 K) • (u_vec (K := K) j.castSucc) = s_vec j := by
  apply Subtype.ext
  funext i
  have hx := xA_mul_coords ((u_vec (K := K) j.castSucc).1 i)
  apply D2_ext
  · simpa [s_vec, D2_fst_fst_mk] using hx.1
  · simpa [u_vec, s_vec, D2_fst_fst_mk, D2_fst_snd_mk] using hx.2.1
  · simpa [s_vec, D2_snd_fst_mk] using hx.2.2.1
  · have heq : (i.castSucc = j.castSucc) ↔ (i = j) := Fin.castSucc_inj
    simpa [u_vec, s_vec, D2_snd_fst_mk, D2_snd_snd_mk, heq] using hx.2.2.2

private lemma yA_smul_u_succ {K : Type} [Field K] {m : ℕ} (j : Fin m) :
    (yA : D2 K) • (u_vec (K := K) j.succ) = s_vec j := by
  apply Subtype.ext
  funext i
  have hy := yA_mul_coords ((u_vec (K := K) j.succ).1 i)
  apply D2_ext
  · simpa [s_vec, D2_fst_fst_mk] using hy.1
  · simpa [s_vec, D2_fst_snd_mk] using hy.2.1
  · simpa [u_vec, s_vec, D2_fst_fst_mk, D2_snd_fst_mk] using hy.2.2.1
  · have heq : (i.succ = j.succ) ↔ (i = j) := Fin.succ_inj
    simpa [u_vec, s_vec, D2_fst_snd_mk, D2_snd_snd_mk, heq] using hy.2.2.2

private lemma coeff_c_eq_xA_snd_snd {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (v : M_sub K m) (i : Fin m) :
    (((xA : D2 K) • v).1 i).snd.snd = coeff_c hm v i.castSucc := by
  rw [coeff_c_castSucc]
  exact (xA_mul_coords (v.1 i)).2.2.2

private lemma coeff_c_eq_yA_snd_snd {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (v : M_sub K m) (i : Fin m) :
    (((yA : D2 K) • v).1 i).snd.snd = coeff_c hm v i.succ := by
  rw [coeff_c_succ]
  exact (yA_mul_coords (v.1 i)).2.2.2

private lemma M_sub_decomp {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m) (v : M_sub K m) :
    v = (∑ j : Fin (m + 1), algebraMap K (D2 K) (coeff_c hm v j) • u_vec j) +
        (∑ i : Fin m, algebraMap K (D2 K) ((v.1 i).snd.snd) • s_vec i) := by
  apply Subtype.ext
  funext i
  simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, algebraMap_D2_mul]
  apply D2_ext
  · rw [v.2.1 i, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_add, D2_fst_fst_sum, D2_fst_fst_sum]
    simp [u_vec, s_vec, D2_fst_fst_mk]
  · rw [← coeff_c_succ hm v i, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      D2_fst_snd_sum, D2_fst_snd_sum]
    simp [u_vec, s_vec, D2_fst_snd_mk]
  · rw [← coeff_c_castSucc hm v i, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
      D2_snd_fst_sum, D2_snd_fst_sum]
    simp [u_vec, s_vec, D2_snd_fst_mk]
  · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, D2_snd_snd_sum, D2_snd_snd_sum]
    simp [u_vec, s_vec, D2_snd_snd_mk]

private lemma map_finset_sum_M {K : Type} [Field K] {m : ℕ}
    (e : M_sub K m →ₗ[D2 K] M_sub K m) {ι : Type} (s : Finset ι) (g : ι → M_sub K m) :
    e (∑ a ∈ s, g a) = ∑ a ∈ s, e (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, e.map_add, ih]

private lemma M_sub_endo_diag_coeff {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (e : M_sub K m →ₗ[D2 K] M_sub K m) :
    ∀ (j k : Fin (m + 1)), coeff_c hm (e (u_vec j)) k =
      if j = k then coeff_c hm (e (u_vec 0)) 0 else 0 := by
  let C : Fin (m + 1) → Fin (m + 1) → K := fun j k => coeff_c hm (e (u_vec j)) k
  have hC0 : ∀ i : Fin m, C 0 i.succ = 0 := by
    intro i
    change coeff_c hm (e (u_vec 0)) i.succ = 0
    rw [← coeff_c_eq_yA_snd_snd hm, ← e.map_smul, yA_smul_u_zero, map_zero]
    rfl
  have hCm : ∀ i : Fin m, C (Fin.last m) i.castSucc = 0 := by
    intro i
    change coeff_c hm (e (u_vec (Fin.last m))) i.castSucc = 0
    rw [← coeff_c_eq_xA_snd_snd hm, ← e.map_smul, xA_smul_u_last, map_zero]
    rfl
  have hCstep : ∀ (j i : Fin m), C j.castSucc i.castSucc = C j.succ i.succ := by
    intro j i
    change coeff_c hm (e (u_vec j.castSucc)) i.castSucc =
      coeff_c hm (e (u_vec j.succ)) i.succ
    rw [← coeff_c_eq_xA_snd_snd hm, ← coeff_c_eq_yA_snd_snd hm,
      ← e.map_smul, ← e.map_smul, xA_smul_u_castSucc, yA_smul_u_succ]
  have hC_gt : ∀ (j k : ℕ) (hj : j < m + 1) (hk : k < m + 1),
      j < k → C ⟨j, hj⟩ ⟨k, hk⟩ = 0 := by
    intro j
    induction j with
    | zero =>
      intro k hj hk hjk
      let i : Fin m := ⟨k - 1, by omega⟩
      have hi : i.succ = ⟨k, hk⟩ := Fin.ext (by simp [i]; omega)
      have h0 : (⟨0, hj⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
      rw [h0, ← hi]
      exact hC0 i
    | succ j ih =>
      intro k hj hk hjk
      let j₀ : Fin m := ⟨j, by omega⟩
      let i₀ : Fin m := ⟨k - 1, by omega⟩
      have hj_eq : j₀.succ = ⟨j + 1, hj⟩ := Fin.ext rfl
      have hk_eq : i₀.succ = ⟨k, hk⟩ := Fin.ext (by simp [i₀]; omega)
      rw [← hj_eq, ← hk_eq, ← hCstep j₀ i₀]
      exact ih (k - 1) (by omega) (by omega) (by omega)
  have hC_lt : ∀ (j k : ℕ) (hj : j < m + 1) (hk : k < m + 1),
      k < j → C ⟨j, hj⟩ ⟨k, hk⟩ = 0 := by
    have hd : ∀ (t : ℕ) (ht : t ≤ m) (k : ℕ) (hk : k < m + 1),
        k < m - t → C ⟨m - t, by omega⟩ ⟨k, hk⟩ = 0 := by
      intro t
      induction t with
      | zero =>
        intro _ k hk hkm
        let i : Fin m := ⟨k, by omega⟩
        have hi : i.castSucc = ⟨k, hk⟩ := Fin.ext rfl
        have hlast : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
        rw [hlast, ← hi]
        exact hCm i
      | succ t ih =>
        intro ht k hk hkm
        let j₀ : Fin m := ⟨m - (t + 1), by omega⟩
        let i₀ : Fin m := ⟨k, by omega⟩
        have hj_eq : j₀.castSucc = ⟨m - (t + 1), by omega⟩ := Fin.ext rfl
        have hi_eq : i₀.castSucc = ⟨k, hk⟩ := Fin.ext rfl
        rw [← hj_eq, ← hi_eq, hCstep j₀ i₀]
        have hj_succ : j₀.succ = ⟨m - t, by omega⟩ := Fin.ext (by simp [j₀]; omega)
        rw [hj_succ]
        exact ih (by omega) (k + 1) (by omega) (by omega)
    intro j k hj hk hkj
    have hfin : (⟨j, hj⟩ : Fin (m + 1)) = ⟨m - (m - j), by omega⟩ := Fin.ext (by simp; omega)
    rw [hfin]
    exact hd (m - j) (by omega) k hk (by omega)
  let α : K := C 0 0
  have hC_diag : ∀ (j : ℕ) (hj : j < m + 1), C ⟨j, hj⟩ ⟨j, hj⟩ = α := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      let j₀ : Fin m := ⟨j, by omega⟩
      have hj_eq : j₀.succ = ⟨j + 1, hj⟩ := Fin.ext rfl
      rw [← hj_eq, ← hCstep j₀ j₀]
      exact ih (by omega)
  have hC_all : ∀ (j k : Fin (m + 1)), C j k = if j = k then α else 0 := by
    intro ⟨j, hj⟩ ⟨k, hk⟩
    by_cases hjk : (⟨j, hj⟩ : Fin (m + 1)) = ⟨k, hk⟩
    · rw [hjk, if_pos rfl, hC_diag k hk]
    · simp only [hjk, ↓reduceIte]
      have hne : j ≠ k := fun h => hjk (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hC_gt j k hj hk hlt
      · exact hC_lt j k hj hk hgt
  exact hC_all

private lemma M_sub_endo_on_socle {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (e : M_sub K m →ₗ[D2 K] M_sub K m) :
    let α : K := coeff_c hm (e (u_vec 0)) 0
    (∀ i : Fin m, e (s_vec i) = algebraMap K (D2 K) α • s_vec i) ∧
    (∀ w : M_sub K m, (∀ j : Fin (m + 1), coeff_c hm w j = 0) →
      e w = algebraMap K (D2 K) α • w) := by
  intro α
  have hC_all : ∀ (j k : Fin (m + 1)),
      coeff_c hm (e (u_vec j)) k = if j = k then α else 0 :=
    M_sub_endo_diag_coeff hm e
  have he_s : ∀ (i : Fin m), e (s_vec i) = algebraMap K (D2 K) α • s_vec i := by
    intro i
    conv_lhs => rw [← xA_smul_u_castSucc i, e.map_smul]
    apply Subtype.ext
    funext k
    have hx := xA_mul_coords ((e (u_vec i.castSucc)).1 k)
    have hfst0 : ((e (u_vec i.castSucc)).1 k).fst.fst = 0 := (e (u_vec i.castSucc)).2.1 k
    apply D2_ext
    · change (xA * (e (u_vec i.castSucc)).1 k).fst.fst =
        (algebraMap K (D2 K) α * (s_vec i).1 k).fst.fst
      rw [hx.1, algebraMap_D2_mul]
      simp [s_vec, D2_fst_fst_mk]
    · change (xA * (e (u_vec i.castSucc)).1 k).fst.snd =
        (algebraMap K (D2 K) α * (s_vec i).1 k).fst.snd
      rw [hx.2.1, hfst0, algebraMap_D2_mul]
      simp [s_vec, D2_fst_snd_mk]
    · change (xA * (e (u_vec i.castSucc)).1 k).snd.fst =
        (algebraMap K (D2 K) α * (s_vec i).1 k).snd.fst
      rw [hx.2.2.1, algebraMap_D2_mul]
      simp [s_vec, D2_snd_fst_mk]
    · have h1 : (((xA : D2 K) • e (u_vec i.castSucc)).1 k).snd.snd = coeff_c hm (e (u_vec i.castSucc)) k.castSucc :=
        coeff_c_eq_xA_snd_snd hm (e (u_vec i.castSucc)) k
      rw [h1, hC_all i.castSucc k.castSucc]
      change (if i.castSucc = k.castSucc then α else 0) =
        (algebraMap K (D2 K) α * (s_vec i).1 k).snd.snd
      rw [algebraMap_D2_mul]
      have heq : (i.castSucc = k.castSucc) ↔ (k = i) := by
        rw [Fin.castSucc_inj, eq_comm]
      simp [s_vec, D2_snd_snd_mk, heq]
  have he_s_general : ∀ (w : M_sub K m), (∀ j : Fin (m + 1), coeff_c hm w j = 0) →
      e w = algebraMap K (D2 K) α • w := by
    intro w hw
    have hdecomp : w = ∑ i : Fin m, algebraMap K (D2 K) ((w.1 i).snd.snd) • s_vec i := by
      have hd := M_sub_decomp hm w
      have hsum0 : (∑ j : Fin (m + 1), algebraMap K (D2 K) (coeff_c hm w j) • u_vec (K := K) j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hw j, map_zero, zero_smul]
      simpa [hsum0] using hd
    conv_lhs => rw [hdecomp]
    rw [map_finset_sum_M e]
    conv_rhs => rw [hdecomp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e.map_smul, he_s i, ← mul_smul, ← mul_smul, ← map_mul, mul_comm, map_mul]
  exact ⟨he_s, he_s_general⟩

private lemma M_sub_endo_diff_in_socle {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (e : M_sub K m →ₗ[D2 K] M_sub K m) (α : K)
    (he_s_general : ∀ w : M_sub K m, (∀ j : Fin (m + 1), coeff_c hm w j = 0) →
      e w = algebraMap K (D2 K) α • w)
    (v : M_sub K m) (k : Fin (m + 1)) :
    coeff_c hm (e v - algebraMap K (D2 K) α • v) k = 0 := by
  have hx_soc : ∀ j : Fin (m + 1), coeff_c hm ((xA : D2 K) • v) j = 0 := by
    intro j
    unfold coeff_c
    split_ifs with h
    · exact (xA_mul_coords (v.1 ⟨j.1, h⟩)).2.2.1
    · change ((xA : D2 K) * v.1 ⟨m - 1, by omega⟩).fst.snd = 0
      rw [(xA_mul_coords (v.1 ⟨m - 1, by omega⟩)).2.1, v.2.1]
  have hy_soc : ∀ j : Fin (m + 1), coeff_c hm ((yA : D2 K) • v) j = 0 := by
    intro j
    unfold coeff_c
    split_ifs with h
    · change ((yA : D2 K) * v.1 ⟨j.1, h⟩).snd.fst = 0
      rw [(yA_mul_coords (v.1 ⟨j.1, h⟩)).2.2.1, v.2.1]
    · exact (yA_mul_coords (v.1 ⟨m - 1, by omega⟩)).2.1
  have hx0 : (xA : D2 K) • (e v - algebraMap K (D2 K) α • v) = 0 := by
    rw [smul_sub, ← e.map_smul, he_s_general _ hx_soc, ← mul_smul, ← mul_smul,
      Algebra.commutes α (xA : D2 K), sub_self]
  have hy0 : (yA : D2 K) • (e v - algebraMap K (D2 K) α • v) = 0 := by
    rw [smul_sub, ← e.map_smul, he_s_general _ hy_soc, ← mul_smul, ← mul_smul,
      Algebra.commutes α (yA : D2 K), sub_self]
  by_cases hk : k.1 < m
  · let i : Fin m := ⟨k.1, hk⟩
    have hi : i.castSucc = k := Fin.ext rfl
    rw [← hi, ← coeff_c_eq_xA_snd_snd hm, hx0]
    rfl
  · let i : Fin m := ⟨m - 1, by omega⟩
    have hi : i.succ = k := Fin.ext (by simp [i]; omega)
    rw [← hi, ← coeff_c_eq_yA_snd_snd hm, hy0]
    rfl

private lemma M_sub_indecomposable {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (e : M_sub K m →ₗ[D2 K] M_sub K m) (he : e.comp e = e) :
    e = 0 ∨ e = LinearMap.id := by
  obtain ⟨α, he_s, he_s_general⟩ :
      ∃ α : K,
        (∀ i : Fin m, e (s_vec i) = algebraMap K (D2 K) α • s_vec i) ∧
        (∀ w : M_sub K m, (∀ j : Fin (m + 1), coeff_c hm w j = 0) →
          e w = algebraMap K (D2 K) α • w) :=
    ⟨coeff_c hm (e (u_vec 0)) 0, M_sub_endo_on_socle hm e⟩
  have hα_idem : α * α = α := by
    let i0 : Fin m := ⟨0, hm⟩
    have h1 : e (e (s_vec i0)) = e (s_vec i0) := LinearMap.congr_fun he (s_vec i0)
    rw [he_s i0, e.map_smul, he_s i0] at h1
    have h2 := congr_arg (fun w : M_sub K m => (w.1 i0).snd.snd) h1
    simpa [s_vec, D2_snd_snd_mk, algebraMap_D2_mul] using h2
  have hα_cases : α = 0 ∨ α = 1 := by
    have hmul : α * (α - 1) = 0 := by
      rw [mul_sub, mul_one, hα_idem, sub_self]
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hdiff_c := fun v k => M_sub_endo_diff_in_socle hm e α he_s_general v k
  rcases hα_cases with h0 | h1
  · left
    apply LinearMap.ext
    intro v
    have hmem := he_s_general (e v - algebraMap K (D2 K) α • v) (hdiff_c v)
    rw [h0, RingHom.map_zero, zero_smul, sub_zero, zero_smul] at hmem
    have hee : e (e v) = e v := LinearMap.congr_fun he v
    rw [hee] at hmem
    exact hmem
  · right
    apply LinearMap.ext
    intro v
    have hmem := he_s_general (e v - algebraMap K (D2 K) α • v) (hdiff_c v)
    rw [h1, RingHom.map_one, one_smul, one_smul, e.map_sub] at hmem
    have hee : e (e v) = e v := LinearMap.congr_fun he v
    rw [hee, sub_self] at hmem
    exact sub_eq_zero.mp hmem.symm

private lemma M_sub_no_small_embedding {K : Type} [Field K] {m n : ℕ} (hnm : n < m) :
    ¬ ∃ f : M_sub K m →ₗ[D2 K] (Fin n → D2 K), Function.Injective f := by
  rintro ⟨f, hf⟩
  let w : (Fin m → K) → M_sub K m := fun d =>
    ⟨fun i => D2_mk 0 0 0 (d i),
     ⟨fun _ => D2_fst_fst_mk _ _ _ _,
      fun _ _ => by rw [D2_fst_snd_mk, D2_snd_fst_mk]⟩⟩
  have hw_add : ∀ d1 d2 : Fin m → K, w (d1 + d2) = w d1 + w d2 := by
    intro d1 d2
    apply Subtype.ext
    funext i
    apply D2_ext <;> simp [w, D2_mk]
  have hw_smul : ∀ (r : K) (d : Fin m → K), w (r • d) = algebraMap K (D2 K) r • w d := by
    intro r d
    apply Subtype.ext
    funext i
    apply D2_ext <;> simp [w, D2_mk]
  have hw_xA : ∀ d : Fin m → K, (xA : D2 K) • w d = 0 := by
    intro d
    apply Subtype.ext
    funext i
    have hx := xA_mul_coords ((w d).1 i)
    apply D2_ext
    · simpa using hx.1
    · simpa [w, D2_fst_fst_mk] using hx.2.1
    · simpa using hx.2.2.1
    · simpa [w, D2_snd_fst_mk] using hx.2.2.2
  have hw_yA : ∀ d : Fin m → K, (yA : D2 K) • w d = 0 := by
    intro d
    apply Subtype.ext
    funext i
    have hy := yA_mul_coords ((w d).1 i)
    apply D2_ext
    · simpa using hy.1
    · simpa using hy.2.1
    · simpa [w, D2_fst_fst_mk] using hy.2.2.1
    · simpa [w, D2_fst_snd_mk] using hy.2.2.2
  let g : (Fin m → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun d j => (f (w d) j).snd.snd
      map_add' := fun d1 d2 => by
        funext j
        simp [hw_add, map_add]
      map_smul' := fun r d => by
        funext j
        simp [hw_smul, f.map_smul, algebraMap_D2_mul] }
  have hg : Function.Injective g := by
    intro d1 d2 hgd
    have hfw : f (w d1) = f (w d2) := by
      funext j
      have h1x : (xA : D2 K) * f (w d1) j = 0 := by
        have h := congr_fun (by rw [← f.map_smul, hw_xA d1, map_zero] : (xA : D2 K) • f (w d1) = 0) j
        simpa [Pi.smul_apply, smul_eq_mul] using h
      have h1y : (yA : D2 K) * f (w d1) j = 0 := by
        have h := congr_fun (by rw [← f.map_smul, hw_yA d1, map_zero] : (yA : D2 K) • f (w d1) = 0) j
        simpa [Pi.smul_apply, smul_eq_mul] using h
      have h2x : (xA : D2 K) * f (w d2) j = 0 := by
        have h := congr_fun (by rw [← f.map_smul, hw_xA d2, map_zero] : (xA : D2 K) • f (w d2) = 0) j
        simpa [Pi.smul_apply, smul_eq_mul] using h
      have h2y : (yA : D2 K) * f (w d2) j = 0 := by
        have h := congr_fun (by rw [← f.map_smul, hw_yA d2, map_zero] : (yA : D2 K) • f (w d2) = 0) j
        simpa [Pi.smul_apply, smul_eq_mul] using h
      have hx1 := xA_mul_coords (f (w d1) j)
      have hy1 := yA_mul_coords (f (w d1) j)
      have hx2 := xA_mul_coords (f (w d2) j)
      have hy2 := yA_mul_coords (f (w d2) j)
      apply D2_ext
      · have a1 : (f (w d1) j).fst.fst = 0 := by rw [← hx1.2.1, h1x]; rfl
        have a2 : (f (w d2) j).fst.fst = 0 := by rw [← hx2.2.1, h2x]; rfl
        rw [a1, a2]
      · have a1 : (f (w d1) j).fst.snd = 0 := by rw [← hy1.2.2.2, h1y]; rfl
        have a2 : (f (w d2) j).fst.snd = 0 := by rw [← hy2.2.2.2, h2y]; rfl
        rw [a1, a2]
      · have a1 : (f (w d1) j).snd.fst = 0 := by rw [← hx1.2.2.2, h1x]; rfl
        have a2 : (f (w d2) j).snd.fst = 0 := by rw [← hx2.2.2.2, h2x]; rfl
        rw [a1, a2]
      · exact congr_fun hgd j
    have hw_eq : w d1 = w d2 := hf hfw
    funext i
    have hi := congr_arg (fun v : M_sub K m => (v.1 i).snd.snd) hw_eq
    simpa [w, D2_snd_snd_mk] using hi
  have hle : Module.finrank K (Fin m → K) ≤ Module.finrank K (Fin n → K) :=
    LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
  omega

end Part3

end OMA.P_mo_318881

open OMA.P_mo_318881 in
theorem OMA.solution : type_of% @OMA.S_mo_318881.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ A _ _ M _ _ _ _ _ I ι hι
    exact ⟨fun S hS => essential_upper_bound ι hι S hS, full_upper_bound ι hι⟩
  · intro K _ A _ _ P _ _ _ _ I p s hps M _
    exact projective_submodule_bound p s hps M
  · intro K _ A _ _ _ M _ _ _ _ _ J n f hf
    exact annihilator_lower_bound J n f hf
  · intro K _
    refine ⟨D2_finrank, fun m hm => ?_⟩
    exact ⟨M_sub K m, M_sub_K K m, rfl, M_sub_K_finrank m hm,
      fun e he => M_sub_indecomposable hm e he,
      fun n hnm => M_sub_no_small_embedding hnm⟩
