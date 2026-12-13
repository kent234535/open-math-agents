import OMAStatements.S_mo_410220

namespace OMA_mo_410220_Proof

-- ============================================================
-- 1. Constructive List.foldl & Int-range summation lemmas
-- ============================================================

private lemma foldl_shift {R α : Type} (add : R → R → R)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (l : List α) (f : α → R) (init1 init2 : R) :
    l.foldl (fun acc x => add acc (f x)) (add init1 init2) =
      add init1 (l.foldl (fun acc x => add acc (f x)) init2) := by
  induction l generalizing init2 with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [hassoc, ih]

private lemma foldl_zero {R α : Type} (zero : R) (add : R → R → R)
    (hadd_zero : ∀ a, add a zero = a)
    (l : List α) (f : α → R) (h : ∀ x ∈ l, f x = zero) :
    l.foldl (fun acc x => add acc (f x)) zero = zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [h a (List.mem_cons_self ..), hadd_zero]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma foldl_congr {R α : Type} (add : R → R → R)
    (l : List α) (f g : α → R) (init : R) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => add acc (f x)) init =
      l.foldl (fun acc x => add acc (g x)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [h a (List.mem_cons_self ..)]
    exact ih _ (fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma foldl_hom {R S α : Type} (zeroR : R) (addR : R → R → R)
    (zeroS : S) (addS : S → S → S)
    (h : R → S) (h0 : h zeroR = zeroS) (hadd : ∀ a b, h (addR a b) = addS (h a) (h b))
    (l : List α) (f : α → R) :
    h (l.foldl (fun acc x => addR acc (f x)) zeroR) =
      l.foldl (fun acc x => addS acc (h (f x))) zeroS := by
  suffices ∀ init, h (l.foldl (fun acc x => addR acc (f x)) init) =
      l.foldl (fun acc x => addS acc (h (f x))) (h init) by
    simpa [h0] using this zeroR
  induction l with
  | nil => intro init; rfl
  | cons a t ih =>
    intro init
    simp only [List.foldl_cons]
    rw [ih, hadd]

private lemma foldl_perm_eq {R α : Type} (add : R → R → R)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    {l₁ l₂ : List α} (hp : l₁.Perm l₂) (f : α → R) (init : R) :
    l₁.foldl (fun acc x => add acc (f x)) init =
      l₂.foldl (fun acc x => add acc (f x)) init := by
  induction hp generalizing init with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.foldl_cons]
    exact ih _
  | swap x y _ =>
    simp only [List.foldl_cons]
    have hsw : add (add init (f y)) (f x) = add (add init (f x)) (f y) := by
      rw [hassoc, hcomm (f y) (f x), ← hassoc]
    rw [hsw]
  | trans _ _ ih1 ih2 =>
    exact (ih1 init).trans (ih2 init)

private lemma foldl_filter_eq {R α : Type} (zero : R) (add : R → R → R)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hadd_zero : ∀ a, add a zero = a)
    (l : List α) (p : α → Bool) (f : α → R)
    (hdrop : ∀ x ∈ l, p x = false → f x = zero) :
    l.foldl (fun acc x => add acc (f x)) zero =
      (l.filter p).foldl (fun acc x => add acc (f x)) zero := by
  have hzero_l : ∀ a, add zero a = a := fun a => by rw [hcomm, hadd_zero]
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases hp : p a with
    | false =>
      rw [hdrop a (List.mem_cons_self ..) hp, hadd_zero]
      exact ih (fun x hx => hdrop x (List.mem_cons_of_mem a hx))
    | true =>
      simp only [ite_true, List.foldl_cons, hzero_l]
      have h1 := foldl_shift add hassoc t f (f a) zero
      have h2 := foldl_shift add hassoc (t.filter p) f (f a) zero
      rw [hadd_zero] at h1 h2
      rw [h1, h2, ih (fun x hx => hdrop x (List.mem_cons_of_mem a hx))]

private lemma foldl_filter_split {R α : Type} (zero : R) (add : R → R → R)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hadd_zero : ∀ a, add a zero = a)
    (l : List α) (p : α → Bool) (f : α → R) :
    l.foldl (fun acc x => add acc (f x)) zero =
      add ((l.filter p).foldl (fun acc x => add acc (f x)) zero)
          ((l.filter (fun x => !p x)).foldl (fun acc x => add acc (f x)) zero) := by
  have hzero_l : ∀ a, add zero a = a := fun a => by rw [hcomm, hadd_zero]
  induction l with
  | nil => exact (hadd_zero zero).symm
  | cons a t ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases hp : p a with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, List.foldl_cons, hzero_l]
      have h1 := foldl_shift add hassoc t f (f a) zero
      have h2 := foldl_shift add hassoc (t.filter p) f (f a) zero
      rw [hadd_zero] at h1 h2
      rw [h1, h2, ih, hassoc]
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, List.foldl_cons, hzero_l]
      have h1 := foldl_shift add hassoc t f (f a) zero
      have h2 := foldl_shift add hassoc (t.filter (fun x => !p x)) f (f a) zero
      rw [hadd_zero] at h1 h2
      rw [h1, h2, ih, ← hassoc, hcomm (f a), hassoc]

private lemma foldl_eq_single {R α : Type} (zero : R) (add : R → R → R)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hadd_zero : ∀ a, add a zero = a)
    (l : List α) (hnd : l.Nodup) (i : α) (hi : i ∈ l) (f : α → R)
    (h0 : ∀ j ∈ l, j ≠ i → f j = zero) :
    l.foldl (fun acc x => add acc (f x)) zero = f i := by
  have hzero_l : ∀ a, add zero a = a := fun a => by rw [hcomm, hadd_zero]
  induction l with
  | nil => cases hi
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hi with rfl | hit
    · rw [hzero_l]
      have hshift := foldl_shift add hassoc t f (f i) zero
      rw [hadd_zero] at hshift
      rw [hshift, foldl_zero zero add hadd_zero t f
        (fun j hj => h0 j (List.mem_cons_of_mem i hj) (fun h => hnd.1 (h ▸ hj))), hadd_zero]
    · have hne : a ≠ i := fun h => hnd.1 (h ▸ hit)
      rw [h0 a (List.mem_cons_self ..) hne, hadd_zero]
      exact ih hnd.2 hit (fun j hj => h0 j (List.mem_cons_of_mem a hj))

private lemma foldl_bijection {R : Type} (zero : R) (add : R → R → R)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hadd_zero : ∀ a, add a zero = a)
    (l₁ l₂ : List Int) (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (φ ψ : Int → Int) (hψφ : ∀ x ∈ l₁, ψ (φ x) = x) (hφψ : ∀ y, φ (ψ y) = y)
    (h₁ h₂ : Int → R)
    (hmatch : ∀ x ∈ l₁, φ x ∈ l₂ → h₁ x = h₂ (φ x))
    (hdrop₁ : ∀ x ∈ l₁, φ x ∉ l₂ → h₁ x = zero)
    (hdrop₂ : ∀ y ∈ l₂, ψ y ∉ l₁ → h₂ y = zero) :
    l₁.foldl (fun acc x => add acc (h₁ x)) zero =
      l₂.foldl (fun acc y => add acc (h₂ y)) zero := by
  let p₁ : Int → Bool := fun x => decide (φ x ∈ l₂)
  let p₂ : Int → Bool := fun y => decide (ψ y ∈ l₁)
  rw [foldl_filter_eq zero add hassoc hcomm hadd_zero l₁ p₁ h₁
      (fun x hx hpf => hdrop₁ x hx (by simp only [p₁, decide_eq_false_iff_not] at hpf; exact hpf))]
  rw [foldl_filter_eq zero add hassoc hcomm hadd_zero l₂ p₂ h₂
      (fun y hy hpf => hdrop₂ y hy (by simp only [p₂, decide_eq_false_iff_not] at hpf; exact hpf))]
  have hcongr : (l₁.filter p₁).foldl (fun acc x => add acc (h₁ x)) zero =
      (l₁.filter p₁).foldl (fun acc x => add acc (h₂ (φ x))) zero := by
    apply foldl_congr
    intro x hx
    rw [List.mem_filter] at hx
    exact hmatch x hx.1 (by simp only [p₁, decide_eq_true_eq] at hx; exact hx.2)
  rw [hcongr]
  have hmap : ((l₁.filter p₁).map φ).foldl (fun acc y => add acc (h₂ y)) zero =
      (l₁.filter p₁).foldl (fun acc x => add acc (h₂ (φ x))) zero := List.foldl_map
  rw [← hmap]
  have hnd1' : ((l₁.filter p₁).map φ).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hne heq => hne ?_) (hnd₁.filter p₁)
    have ha1 := (List.mem_filter.mp ha).1
    have hb1 := (List.mem_filter.mp hb).1
    have := congrArg ψ heq
    rwa [hψφ a ha1, hψφ b hb1] at this
  have hnd2' : (l₂.filter p₂).Nodup := hnd₂.filter p₂
  have hperm : ((l₁.filter p₁).map φ).Perm (l₂.filter p₂) := by
    refine (List.perm_ext_iff_of_nodup hnd1' hnd2').mpr ?_
    intro y
    simp only [List.mem_map, List.mem_filter, p₁, p₂, decide_eq_true_eq]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨hx2, by rwa [hψφ x hx1]⟩
    · rintro ⟨hy2, hy1⟩
      exact ⟨ψ y, ⟨hy1, by rwa [hφψ]⟩, hφψ y⟩
  exact foldl_perm_eq add hassoc hcomm hperm h₂ zero

private def intRange (N : Nat) : List Int :=
  (List.range (2 * N + 1)).map (fun k => Int.ofNat k - Int.ofNat N)

private lemma intRange_nodup (N : Nat) : (intRange N).Nodup := by
  unfold intRange
  refine List.Pairwise.map _ (fun a b hne heq => hne ?_) List.nodup_range
  simp only [Int.ofNat_eq_natCast] at heq
  omega

private lemma mem_intRange_iff (N : Nat) (m : Int) : m ∈ intRange N ↔ m.natAbs ≤ N := by
  unfold intRange
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    simp only [Int.ofNat_eq_natCast]
    omega
  · intro hm
    refine ⟨(m + Int.ofNat N).toNat, List.mem_range.mpr ?_, ?_⟩
    · simp only [Int.ofNat_eq_natCast]; omega
    · simp only [Int.ofNat_eq_natCast]; omega

private lemma sumRange_eq_foldl_intRange {R : Type} (zero : R) (add : R → R → R)
    (N : Nat) (h : Int → R) :
    (List.range (2 * N + 1)).foldl (fun acc (k : Nat) => add acc (h (Int.ofNat k - Int.ofNat N))) zero =
      (intRange N).foldl (fun acc m => add acc (h m)) zero := by
  unfold intRange
  rw [List.foldl_map]

-- ============================================================
-- 2. Commutative *-ring derived facts (0-mul, star-0, neg)
-- ============================================================

private lemma ring_mul_zero {K : Type} (zeroK : K) (addK mulK : K → K → K) (negK : K → K)
    (hadd_assoc : ∀ a b c, addK (addK a b) c = addK a (addK b c))
    (hadd_zero : ∀ a, addK a zeroK = a)
    (hadd_neg : ∀ a, addK a (negK a) = zeroK)
    (hdist : ∀ a b c, mulK a (addK b c) = addK (mulK a b) (mulK a c))
    (a : K) : mulK a zeroK = zeroK := by
  have h1 : addK (mulK a zeroK) (mulK a zeroK) = mulK a zeroK := by
    rw [← hdist, hadd_zero]
  have h2 := congrArg (fun x => addK x (negK (mulK a zeroK))) h1
  rw [hadd_assoc, hadd_neg, hadd_zero] at h2
  exact h2

private lemma ring_star_zero {K : Type} (zeroK : K) (addK : K → K → K) (negK starK : K → K)
    (hadd_assoc : ∀ a b c, addK (addK a b) c = addK a (addK b c))
    (hadd_zero : ∀ a, addK a zeroK = a)
    (hadd_neg : ∀ a, addK a (negK a) = zeroK)
    (hstar_add : ∀ a b, starK (addK a b) = addK (starK a) (starK b)) :
    starK zeroK = zeroK := by
  have h1 : addK (starK zeroK) (starK zeroK) = starK zeroK := by
    rw [← hstar_add, hadd_zero]
  have h2 := congrArg (fun x => addK x (negK (starK zeroK))) h1
  rw [hadd_assoc, hadd_neg, hadd_zero] at h2
  exact h2

private lemma ring_mul_neg {K : Type} (zeroK : K) (addK mulK : K → K → K) (negK : K → K)
    (hadd_assoc : ∀ a b c, addK (addK a b) c = addK a (addK b c))
    (hadd_comm : ∀ a b, addK a b = addK b a)
    (hadd_zero : ∀ a, addK a zeroK = a)
    (hadd_neg : ∀ a, addK a (negK a) = zeroK)
    (hdist : ∀ a b c, mulK a (addK b c) = addK (mulK a b) (mulK a c))
    (a b : K) : mulK a (negK b) = negK (mulK a b) := by
  have h0 : addK (mulK a b) (mulK a (negK b)) = zeroK := by
    rw [← hdist, hadd_neg, ring_mul_zero zeroK addK mulK negK hadd_assoc hadd_zero hadd_neg hdist]
  have h1 := congrArg (fun x => addK (negK (mulK a b)) x) h0
  rw [← hadd_assoc, hadd_comm (negK (mulK a b)), hadd_neg,
      hadd_comm zeroK, hadd_zero, hadd_zero] at h1
  exact h1

-- ============================================================
-- 3. Constructive extrema on finite Int lists (for Part 2)
-- ============================================================

private lemma exists_max_min_support {K : Type} [DecidableEq K] (zeroK : K)
    (e : Int → K) (N : Nat) (hsupp : ∀ n : Int, N < n.natAbs → e n = zeroK) :
    (∀ n : Int, e n = zeroK) ∨
    ∃ mMin mMax : Int,
      mMin ≤ mMax ∧ e mMin ≠ zeroK ∧ e mMax ≠ zeroK ∧
      (∀ n : Int, n < mMin → e n = zeroK) ∧
      (∀ n : Int, mMax < n → e n = zeroK) := by
  have haux : ∀ l : List Int,
      (∀ n ∈ l, e n = zeroK) ∨
      ∃ mMin mMax : Int, mMin ∈ l ∧ mMax ∈ l ∧ mMin ≤ mMax ∧
        e mMin ≠ zeroK ∧ e mMax ≠ zeroK ∧
        (∀ n ∈ l, n < mMin → e n = zeroK) ∧
        (∀ n ∈ l, mMax < n → e n = zeroK) := by
    intro l
    induction l with
    | nil => left; intro _ hn; cases hn
    | cons a t ih =>
      rcases ih with hall | ⟨mn, mx, hmn, hmx, hle, hne_mn, hne_mx, hlt, hgt⟩
      · by_cases ha : e a = zeroK
        · left
          intro n hn
          rcases List.mem_cons.mp hn with rfl | ht
          · exact ha
          · exact hall n ht
        · right
          refine ⟨a, a, List.mem_cons_self .., List.mem_cons_self .., Int.le_refl a, ha, ha, ?_, ?_⟩
          · intro n hn hlt_a
            rcases List.mem_cons.mp hn with rfl | ht
            · omega
            · exact hall n ht
          · intro n hn hgt_a
            rcases List.mem_cons.mp hn with rfl | ht
            · omega
            · exact hall n ht
      · by_cases ha : e a = zeroK
        · right
          refine ⟨mn, mx, List.mem_cons_of_mem a hmn, List.mem_cons_of_mem a hmx, hle, hne_mn, hne_mx, ?_, ?_⟩
          · intro n hn hlt_mn
            rcases List.mem_cons.mp hn with rfl | ht
            · exact ha
            · exact hlt n ht hlt_mn
          · intro n hn hgt_mx
            rcases List.mem_cons.mp hn with rfl | ht
            · exact ha
            · exact hgt n ht hgt_mx
        · right
          let mn' := if a ≤ mn then a else mn
          let mx' := if mx ≤ a then a else mx
          have hmn'_mem : mn' ∈ a :: t := by
            dsimp only [mn']
            split
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem a hmn
          have hmx'_mem : mx' ∈ a :: t := by
            dsimp only [mx']
            split
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem a hmx
          have hne_mn' : e mn' ≠ zeroK := by
            dsimp only [mn']; split <;> assumption
          have hne_mx' : e mx' ≠ zeroK := by
            dsimp only [mx']; split <;> assumption
          have hle' : mn' ≤ mx' := by
            dsimp only [mn', mx']; split <;> split <;> omega
          refine ⟨mn', mx', hmn'_mem, hmx'_mem, hle', hne_mn', hne_mx', ?_, ?_⟩
          · intro n hn hlt'
            rcases List.mem_cons.mp hn with rfl | ht
            · dsimp only [mn'] at hlt'; split at hlt' <;> omega
            · apply hlt n ht
              dsimp only [mn'] at hlt'; split at hlt' <;> omega
          · intro n hn hgt'
            rcases List.mem_cons.mp hn with rfl | ht
            · dsimp only [mx'] at hgt'; split at hgt' <;> omega
            · apply hgt n ht
              dsimp only [mx'] at hgt'; split at hgt' <;> omega
  rcases haux (intRange N) with hall | ⟨mn, mx, _, _, hle, hne_mn, hne_mx, hlt, hgt⟩
  · left
    intro n
    by_cases h : n.natAbs ≤ N
    · exact hall n ((mem_intRange_iff N n).mpr h)
    · exact hsupp n (by omega)
  · right
    refine ⟨mn, mx, hle, hne_mn, hne_mx, ?_, ?_⟩
    · intro n hn
      by_cases h : n.natAbs ≤ N
      · exact hlt n ((mem_intRange_iff N n).mpr h) hn
      · exact hsupp n (by omega)
    · intro n hn
      by_cases h : n.natAbs ≤ N
      · exact hgt n ((mem_intRange_iff N n).mpr h) hn
      · exact hsupp n (by omega)

-- ============================================================
-- 4. Matrix-sum helpers for Part 3 (finite-support MatInf)
-- ============================================================

private lemma sumNat_eq_of_support {B : Type} (zero : B) (add : B → B → B)
    (hadd_zero : ∀ a, add a zero = a)
    {M N : Nat} (hMN : M ≤ N) (h : Nat → B) (hsupp : ∀ k, M ≤ k → h k = zero) :
    (List.range N).foldl (fun acc k => add acc (h k)) zero =
      (List.range M).foldl (fun acc k => add acc (h k)) zero := by
  induction N with
  | zero =>
    have : M = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases hle : M ≤ n
    · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          hsupp n hle, hadd_zero]
      exact ih hle
    · have : M = n + 1 := by omega
      subst this; rfl

private lemma sumNat_eq_single {B : Type} (zero : B) (add : B → B → B)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hadd_zero : ∀ a, add a zero = a)
    (N k₀ : Nat) (hk₀ : k₀ < N) (h : Nat → B) (h0 : ∀ k, k ≠ k₀ → h k = zero) :
    (List.range N).foldl (fun acc k => add acc (h k)) zero = h k₀ :=
  foldl_eq_single zero add hassoc hcomm hadd_zero (List.range N) List.nodup_range
    k₀ (List.mem_range.mpr hk₀) h (fun j _ hj => h0 j hj)

end OMA_mo_410220_Proof

open OMA_mo_410220_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_410220.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- ========================================================
    -- Parts (1) & (2): Crossed products over A = K × K
    -- ========================================================
    intro K _ zeroK oneK addK mulK negK starK
      hadd_assoc hadd_comm hadd_zero hadd_neg
      hmul_comm hmul_one hdist
      hstar_invol hstar_add hstar_mul
      sumRange zeroA oneA addA mulA starA actPhi actPsi
      FinSupp zeroCP oneCP addCP IsMulCP starCP
      zeroL oneL addL IsMulL starL L M2 FinSuppM2 zeroM2 oneM2 addM2 IsMulM2 starM2
    -- Basic derived ring laws on K and A
    have hadd_zero_l : ∀ a : K, addK zeroK a = a := fun a => by rw [hadd_comm, hadd_zero]
    have hmul_zero_r : ∀ a : K, mulK a zeroK = zeroK :=
      ring_mul_zero zeroK addK mulK negK hadd_assoc hadd_zero hadd_neg hdist
    have hmul_zero_l : ∀ a : K, mulK zeroK a = zeroK := fun a => by rw [hmul_comm, hmul_zero_r]
    have hmul_one_l : ∀ a : K, mulK oneK a = a := fun a => by rw [hmul_comm, hmul_one]
    have hstar_zero : starK zeroK = zeroK :=
      ring_star_zero zeroK addK negK starK hadd_assoc hadd_zero hadd_neg hstar_add
    have haddA_assoc : ∀ x y z : K × K, addA (addA x y) z = addA x (addA y z) :=
      fun x y z => Prod.ext (hadd_assoc x.1 y.1 z.1) (hadd_assoc x.2 y.2 z.2)
    have haddA_comm : ∀ x y : K × K, addA x y = addA y x :=
      fun x y => Prod.ext (hadd_comm x.1 y.1) (hadd_comm x.2 y.2)
    have haddA_zero : ∀ x : K × K, addA x zeroA = x :=
      fun x => Prod.ext (hadd_zero x.1) (hadd_zero x.2)
    have hmulA_zero_l : ∀ x : K × K, mulA zeroA x = zeroA :=
      fun x => Prod.ext (hmul_zero_l x.1) (hmul_zero_l x.2)
    have hmulA_zero_r : ∀ x : K × K, mulA x zeroA = zeroA :=
      fun x => Prod.ext (hmul_zero_r x.1) (hmul_zero_r x.2)
    have hmulA_comm : ∀ x y : K × K, mulA x y = mulA y x :=
      fun x y => Prod.ext (hmul_comm x.1 y.1) (hmul_comm x.2 y.2)
    have hstarA_zero : starA zeroA = zeroA := Prod.ext hstar_zero hstar_zero
    have hstarA_invol : ∀ x : K × K, starA (starA x) = x :=
      fun x => Prod.ext (hstar_invol x.1) (hstar_invol x.2)
    have hstarA_add : ∀ x y : K × K, starA (addA x y) = addA (starA x) (starA y) :=
      fun x y => Prod.ext (hstar_add x.1 y.1) (hstar_add x.2 y.2)
    have hstarA_mul : ∀ x y : K × K, starA (mulA x y) = mulA (starA x) (starA y) :=
      fun x y => Prod.ext (hstar_mul x.1 y.1) (hstar_mul x.2 y.2)
    have hactPsi_zero : ∀ m : Int, actPsi m zeroA = zeroA := by
      intro m; dsimp only [actPsi]; split <;> rfl
    have hactPsi_add : ∀ m : Int, ∀ x y : K × K, actPsi m (addA x y) = addA (actPsi m x) (actPsi m y) := by
      intro m x y; dsimp only [actPsi]; split <;> rfl
    have hactPsi_mul : ∀ m : Int, ∀ x y : K × K, actPsi m (mulA x y) = mulA (actPsi m x) (actPsi m y) := by
      intro m x y; dsimp only [actPsi]; split <;> rfl
    have hactPsi_star : ∀ m : Int, ∀ x : K × K, actPsi m (starA x) = starA (actPsi m x) := by
      intro m x; dsimp only [actPsi]; split <;> rfl
    have hactPsi_neg : ∀ m : Int, ∀ x : K × K, actPsi (-m) x = actPsi m x := by
      intro m x; dsimp only [actPsi]
      have : (-m) % 2 = 0 ↔ m % 2 = 0 := by omega
      by_cases h : m % 2 = 0
      · rw [if_pos (this.mpr h), if_pos h]
      · rw [if_neg (fun hc => h (this.mp hc)), if_neg h]
    have hactPsi_add_idx : ∀ m n : Int, ∀ x : K × K, actPsi (m + n) x = actPsi m (actPsi n x) := by
      intro m n x; dsimp only [actPsi]
      by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
      · have hmn : (m + n) % 2 = 0 := by omega
        rw [if_pos hmn, if_pos hm, if_pos hn]
      · have hmn : (m + n) % 2 ≠ 0 := by omega
        rw [if_neg hmn, if_pos hm, if_neg hn]
      · have hmn : (m + n) % 2 ≠ 0 := by omega
        rw [if_neg hmn, if_neg hm, if_pos hn]
      · have hmn : (m + n) % 2 = 0 := by omega
        rw [if_pos hmn, if_neg hm, if_neg hn]
    have hactPsi_self : ∀ m : Int, ∀ x : K × K, actPsi m (actPsi m x) = x := by
      intro m x
      rw [← hactPsi_add_idx]
      dsimp only [actPsi]
      have : (m + m) % 2 = 0 := by omega
      rw [if_pos this]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (1a) *-algebra involution laws on A ⋊_φ ℤ and A ⋊_ψ ℤ
      refine ⟨?_, ?_, ?_⟩
      · intro f
        constructor
        · funext k; dsimp only [starCP, actPhi]; rw [Int.neg_neg, hstarA_invol]
        · funext k; dsimp only [starCP]
          rw [Int.neg_neg, hactPsi_neg, hactPsi_star, hactPsi_self, hstarA_invol]
      · intro f g
        constructor
        · funext k; dsimp only [starCP, addCP, actPhi]; exact hstarA_add _ _
        · funext k; dsimp only [starCP, addCP]; rw [hstarA_add, hactPsi_add]
      · intro f g h
        constructor
        · -- actPhi: starCP (f * g) = starCP g * starCP f
          intro ⟨Ng, hNg⟩ ⟨N, hN, hmul⟩
          refine ⟨Ng, ?_, ?_⟩
          · intro n hn
            dsimp only [starCP, actPhi]
            rw [hNg (-n) (by omega), hstarA_zero]
          · intro k
            dsimp only [starCP, actPhi]
            rw [hmul (-k)]
            rw [show sumRange zeroA addA N (fun m => mulA (f m) (actPhi m (g (-k - m)))) = (intRange N).foldl (fun acc m => addA acc (mulA (f m) (actPhi m (g (-k - m))))) zeroA from sumRange_eq_foldl_intRange zeroA addA N (fun m => mulA (f m) (actPhi m (g (-k - m))))]
            rw [show sumRange zeroA addA Ng (fun m => mulA (starA (g (-m))) (starA (f (-(k - m))))) = (intRange Ng).foldl (fun acc m => addA acc (mulA (starA (g (-m))) (starA (f (-(k - m)))))) zeroA from sumRange_eq_foldl_intRange zeroA addA Ng (fun m => mulA (starA (g (-m))) (starA (f (-(k - m)))))]
            rw [foldl_hom zeroA addA zeroA addA starA hstarA_zero hstarA_add]
            apply foldl_bijection zeroA addA haddA_assoc haddA_comm haddA_zero
              (intRange N) (intRange Ng) (intRange_nodup N) (intRange_nodup Ng)
              (fun m => m + k) (fun m => m - k) (fun _ _ => by omega) (fun _ => by omega)
            · intro m _ _
              dsimp only [actPhi]
              rw [hstarA_mul, hmulA_comm]
              congr 1 <;> congr 1 <;> congr 1 <;> omega
            · intro m _ hnot
              rw [mem_intRange_iff] at hnot
              have hgm : g (-k - m) = zeroA := hNg (-k - m) (by omega)
              rw [hgm, hmulA_zero_r, hstarA_zero]
            · intro y _ hnot
              rw [mem_intRange_iff] at hnot
              have hfm : f (-(k - y)) = zeroA := hN (-(k - y)) (by omega)
              rw [hfm, hstarA_zero, hmulA_zero_r]
        · -- actPsi: starCP (f * g) = starCP g * starCP f
          intro ⟨Ng, hNg⟩ ⟨N, hN, hmul⟩
          refine ⟨Ng, ?_, ?_⟩
          · intro n hn
            dsimp only [starCP]
            rw [hNg (-n) (by omega), hstarA_zero, hactPsi_zero]
          · intro k
            dsimp only [starCP]
            rw [hmul (-k)]
            rw [show sumRange zeroA addA N (fun m => mulA (f m) (actPsi m (g (-k - m)))) = (intRange N).foldl (fun acc m => addA acc (mulA (f m) (actPsi m (g (-k - m))))) zeroA from sumRange_eq_foldl_intRange zeroA addA N (fun m => mulA (f m) (actPsi m (g (-k - m))))]
            rw [show sumRange zeroA addA Ng (fun m => mulA (actPsi m (starA (g (-m)))) (actPsi m (actPsi (k - m) (starA (f (-(k - m))))))) = (intRange Ng).foldl (fun acc m => addA acc (mulA (actPsi m (starA (g (-m)))) (actPsi m (actPsi (k - m) (starA (f (-(k - m)))))))) zeroA from sumRange_eq_foldl_intRange zeroA addA Ng (fun m => mulA (actPsi m (starA (g (-m)))) (actPsi m (actPsi (k - m) (starA (f (-(k - m)))))))]
            rw [foldl_hom zeroA addA zeroA addA (fun x => actPsi k (starA x))
                (by rw [hstarA_zero, hactPsi_zero])
                (fun a b => by rw [hstarA_add, hactPsi_add])]
            apply foldl_bijection zeroA addA haddA_assoc haddA_comm haddA_zero
              (intRange N) (intRange Ng) (intRange_nodup N) (intRange_nodup Ng)
              (fun m => m + k) (fun m => m - k) (fun _ _ => by omega) (fun _ => by omega)
            · intro m _ _
              rw [hstarA_mul, hactPsi_mul, hmulA_comm]
              have h1 : actPsi k (starA (actPsi m (g (-k - m)))) = actPsi (m + k) (starA (g (-(m + k)))) := by
                rw [← hactPsi_star, ← hactPsi_add_idx]
                have hk1 : k + m = m + k := by omega
                have hk2 : -k - m = -(m + k) := by omega
                rw [hk1, hk2]
              have h2 : actPsi k (starA (f m)) = actPsi (m + k) (actPsi (k - (m + k)) (starA (f (-(k - (m + k)))))) := by
                rw [← hactPsi_add_idx]
                have hk1 : m + k + (k - (m + k)) = k := by omega
                have hk2 : -(k - (m + k)) = m := by omega
                rw [hk1, hk2]
              rw [h1, h2]
            · intro m _ hnot
              rw [mem_intRange_iff] at hnot
              have hgm : g (-k - m) = zeroA := hNg (-k - m) (by omega)
              rw [hgm, hactPsi_zero, hmulA_zero_r, hstarA_zero, hactPsi_zero]
            · intro y _ hnot
              rw [mem_intRange_iff] at hnot
              have hfm : f (-(k - y)) = zeroA := hN (-(k - y)) (by omega)
              rw [hfm, hstarA_zero, hactPsi_zero, hactPsi_zero, hmulA_zero_r]
    · -- (1b) Explicit *-algebra isomorphism A ⋊_φ ℤ ≅_* K[t, t⁻¹] × K[t, t⁻¹]
      refine ⟨fun f => (fun n => (f n).1, fun n => (f n).2), fun p n => (p.1 n, p.2 n),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro f ⟨N, hN⟩
        exact ⟨⟨N, fun n hn => congrArg Prod.fst (hN n hn)⟩,
               ⟨N, fun n hn => congrArg Prod.snd (hN n hn)⟩⟩
      · intro p ⟨N1, h1⟩ ⟨N2, h2⟩
        refine ⟨max N1 N2, fun n hn => Prod.ext (h1 n (by omega)) (h2 n (by omega))⟩
      · intro f; funext n; exact Prod.eta (f n)
      · intro p; exact Prod.ext rfl rfl
      · rfl
      · apply Prod.ext <;> (funext n; dsimp only [oneCP, oneL, oneA, zeroA]; split <;> rfl)
      · intro f g; rfl
      · intro f g h ⟨N, hN, hmul⟩
        constructor
        · refine ⟨N, fun n hn => congrArg Prod.fst (hN n hn), fun k => ?_⟩
          dsimp only
          have hk := congrArg Prod.fst (hmul k)
          rw [hk]
          exact foldl_hom zeroA addA zeroK addK Prod.fst rfl (fun _ _ => rfl) _ _
        · refine ⟨N, fun n hn => congrArg Prod.snd (hN n hn), fun k => ?_⟩
          dsimp only
          have hk := congrArg Prod.snd (hmul k)
          rw [hk]
          exact foldl_hom zeroA addA zeroK addK Prod.snd rfl (fun _ _ => rfl) _ _
      · intro f; rfl
    · -- (1c) Explicit *-algebra isomorphism A ⋊_ψ ℤ ≅_* M₂(K[z, z⁻¹])
      let toM2 : (Int → K × K) → M2 := fun f =>
        ((fun m => (f (2 * m)).1, fun m => (f (2 * m - 1)).1),
         (fun m => (f (2 * m + 1)).2, fun m => (f (2 * m)).2))
      let ofM2 : M2 → (Int → K × K) := fun M n =>
        if n % 2 = 0 then (M.1.1 (n / 2), M.2.2 (n / 2))
        else (M.1.2 ((n + 1) / 2), M.2.1 ((n - 1) / 2))
      refine ⟨toM2, ofM2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro f ⟨N, hN⟩
        refine ⟨⟨N + 1, fun m hm => congrArg Prod.fst (hN (2 * m) (by omega))⟩,
                ⟨N + 1, fun m hm => congrArg Prod.fst (hN (2 * m - 1) (by omega))⟩,
                ⟨N + 1, fun m hm => congrArg Prod.snd (hN (2 * m + 1) (by omega))⟩,
                ⟨N + 1, fun m hm => congrArg Prod.snd (hN (2 * m) (by omega))⟩⟩
      · intro M ⟨⟨N1, h1⟩, ⟨N2, h2⟩, ⟨N3, h3⟩, ⟨N4, h4⟩⟩
        refine ⟨2 * (max (max N1 N2) (max N3 N4)) + 2, fun n hn => ?_⟩
        dsimp only [ofM2]
        split
        · exact Prod.ext (h1 (n / 2) (by omega)) (h4 (n / 2) (by omega))
        · exact Prod.ext (h2 ((n + 1) / 2) (by omega)) (h3 ((n - 1) / 2) (by omega))
      · intro f
        funext n
        dsimp only [ofM2, toM2]
        split
        · have heq : 2 * (n / 2) = n := by omega
          rw [heq]
        · have heq1 : 2 * ((n + 1) / 2) - 1 = n := by omega
          have heq2 : 2 * ((n - 1) / 2) + 1 = n := by omega
          rw [heq1, heq2]
      · intro M
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> (funext m; dsimp only [toM2, ofM2])
        · have h1 : (2 * m) % 2 = 0 := by omega
          have h2 : (2 * m) / 2 = m := by omega
          rw [if_pos h1, h2]
        · have h1 : (2 * m - 1) % 2 ≠ 0 := by omega
          have h2 : (2 * m - 1 + 1) / 2 = m := by omega
          rw [if_neg h1, h2]
        · have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * m + 1 - 1) / 2 = m := by omega
          rw [if_neg h1, h2]
        · have h1 : (2 * m) % 2 = 0 := by omega
          have h2 : (2 * m) / 2 = m := by omega
          rw [if_pos h1, h2]
      · rfl
      · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
          (funext m; dsimp only [toM2, oneCP, oneM2, oneL, zeroL, oneA, zeroA])
        · by_cases hm : m = 0
          · subst hm; rfl
          · have h2 : 2 * m ≠ 0 := by omega
            rw [if_neg h2, if_neg hm]
        · have h2 : 2 * m - 1 ≠ 0 := by omega
          rw [if_neg h2]
        · have h2 : 2 * m + 1 ≠ 0 := by omega
          rw [if_neg h2]
        · by_cases hm : m = 0
          · subst hm; rfl
          · have h2 : 2 * m ≠ 0 := by omega
            rw [if_neg h2, if_neg hm]
      · intro f g; rfl
      · -- Multiplication preservation: IsMulCP actPsi f g h → IsMulM2 (toM2 f) (toM2 g) (toM2 h)
        intro f g h ⟨N, hN, hmul⟩
        let M : Nat := N + 1
        let p11a : L := fun m => sumRange zeroK addK M (fun r => mulK ((toM2 f).1.1 r) ((toM2 g).1.1 (m - r)))
        let p11b : L := fun m => sumRange zeroK addK M (fun r => mulK ((toM2 f).1.2 r) ((toM2 g).2.1 (m - r)))
        let p12a : L := fun m => sumRange zeroK addK M (fun r => mulK ((toM2 f).1.1 r) ((toM2 g).1.2 (m - r)))
        let p12b : L := fun m => sumRange zeroK addK M (fun r => mulK ((toM2 f).1.2 r) ((toM2 g).2.2 (m - r)))
        let p21a : L := fun m => sumRange zeroK addK M (fun r => mulK ((toM2 f).2.1 r) ((toM2 g).1.1 (m - r)))
        let p21b : L := fun m => sumRange zeroK addK M (fun r => mulK ((toM2 f).2.2 r) ((toM2 g).2.1 (m - r)))
        let p22a : L := fun m => sumRange zeroK addK M (fun r => mulK ((toM2 f).2.1 r) ((toM2 g).1.2 (m - r)))
        let p22b : L := fun m => sumRange zeroK addK M (fun r => mulK ((toM2 f).2.2 r) ((toM2 g).2.2 (m - r)))
        have hf11 : ∀ r : Int, M < r.natAbs → (toM2 f).1.1 r = zeroK :=
          fun r hr => congrArg Prod.fst (hN (2 * r) (by omega))
        have hf12 : ∀ r : Int, M < r.natAbs → (toM2 f).1.2 r = zeroK :=
          fun r hr => congrArg Prod.fst (hN (2 * r - 1) (by omega))
        have hf21 : ∀ r : Int, M < r.natAbs → (toM2 f).2.1 r = zeroK :=
          fun r hr => congrArg Prod.snd (hN (2 * r + 1) (by omega))
        have hf22 : ∀ r : Int, M < r.natAbs → (toM2 f).2.2 r = zeroK :=
          fun r hr => congrArg Prod.snd (hN (2 * r) (by omega))
        refine ⟨p11a, p11b, p12a, p12b, p21a, p21b, p22a, p22b,
          ⟨M, hf11, fun _ => rfl⟩, ⟨M, hf12, fun _ => rfl⟩, ?_,
          ⟨M, hf11, fun _ => rfl⟩, ⟨M, hf12, fun _ => rfl⟩, ?_,
          ⟨M, hf21, fun _ => rfl⟩, ⟨M, hf22, fun _ => rfl⟩, ?_,
          ⟨M, hf21, fun _ => rfl⟩, ⟨M, hf22, fun _ => rfl⟩, ?_⟩
        · -- (1,1) entry: (h (2*m)).1 = p11a m + p11b m
          funext m
          change (h (2 * m)).1 = addK (p11a m) (p11b m)
          rw [congrArg Prod.fst (hmul (2 * m))]
          rw [show sumRange zeroA addA N (fun j => mulA (f j) (actPsi j (g (2 * m - j)))) = (intRange N).foldl (fun acc j => addA acc (mulA (f j) (actPsi j (g (2 * m - j))))) zeroA from sumRange_eq_foldl_intRange zeroA addA N (fun j => mulA (f j) (actPsi j (g (2 * m - j))))]
          rw [foldl_hom zeroA addA zeroK addK Prod.fst rfl (fun _ _ => rfl)]
          rw [foldl_filter_split zeroK addK hadd_assoc hadd_comm hadd_zero
              (intRange N) (fun j => decide (j % 2 = 0))]
          dsimp only [p11a, p11b]
          rw [show sumRange zeroK addK M (fun r => mulK ((toM2 f).1.1 r) ((toM2 g).1.1 (m - r))) = (intRange M).foldl (fun acc r => addK acc (mulK ((toM2 f).1.1 r) ((toM2 g).1.1 (m - r)))) zeroK from sumRange_eq_foldl_intRange zeroK addK M (fun r => mulK ((toM2 f).1.1 r) ((toM2 g).1.1 (m - r)))]
          rw [show sumRange zeroK addK M (fun r => mulK ((toM2 f).1.2 r) ((toM2 g).2.1 (m - r))) = (intRange M).foldl (fun acc r => addK acc (mulK ((toM2 f).1.2 r) ((toM2 g).2.1 (m - r)))) zeroK from sumRange_eq_foldl_intRange zeroK addK M (fun r => mulK ((toM2 f).1.2 r) ((toM2 g).2.1 (m - r)))]
          congr 1
          · apply foldl_bijection zeroK addK hadd_assoc hadd_comm hadd_zero
              ((intRange N).filter (fun j => decide (j % 2 = 0))) (intRange M)
              ((intRange_nodup N).filter _) (intRange_nodup M)
              (fun j => j / 2) (fun r => 2 * r)
              (fun j hj => by have := decide_eq_true_eq.mp (List.mem_filter.mp hj).2; omega) (fun r => by omega)
            · intro j hj _
              rw [List.mem_filter] at hj
              have hev : j % 2 = 0 := decide_eq_true_eq.mp hj.2
              dsimp only [toM2, mulA, actPsi]
              rw [if_pos hev]
              have h1 : 2 * (j / 2) = j := by omega
              have h2 : 2 * (m - j / 2) = 2 * m - j := by omega
              rw [h1, h2]
            · intro j hj hnot
              rw [List.mem_filter] at hj
              rw [mem_intRange_iff] at hnot
              have hjm := (mem_intRange_iff N j).mp hj.1
              omega
            · intro r _ hnot
              rw [List.mem_filter] at hnot
              have hgt : N < (2 * r).natAbs := by
                refine Decidable.byContradiction fun hle => ?_
                apply hnot
                exact ⟨(mem_intRange_iff N (2 * r)).mpr (by omega), decide_eq_true (by omega)⟩
              dsimp only [toM2]
              rw [congrArg Prod.fst (hN (2 * r) hgt), hmul_zero_l]
          · apply foldl_bijection zeroK addK hadd_assoc hadd_comm hadd_zero
              ((intRange N).filter (fun j => !decide (j % 2 = 0))) (intRange M)
              ((intRange_nodup N).filter _) (intRange_nodup M)
              (fun j => (j + 1) / 2) (fun r => 2 * r - 1)
              (fun j hj => by have h := (List.mem_filter.mp hj).2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; omega) (fun r => by omega)
            · intro j hj _
              rw [List.mem_filter] at hj
              have hodd : j % 2 ≠ 0 := by simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hj; exact hj.2
              dsimp only [toM2, mulA, actPsi]
              rw [if_neg hodd]
              have h1 : 2 * ((j + 1) / 2) - 1 = j := by omega
              have h2 : 2 * (m - (j + 1) / 2) + 1 = 2 * m - j := by omega
              rw [h1, h2]
            · intro j hj hnot
              rw [List.mem_filter] at hj
              rw [mem_intRange_iff] at hnot
              have hjm := (mem_intRange_iff N j).mp hj.1
              omega
            · intro r _ hnot
              rw [List.mem_filter] at hnot
              have hgt : N < (2 * r - 1).natAbs := by
                refine Decidable.byContradiction fun hle => ?_
                apply hnot
                refine ⟨(mem_intRange_iff N (2 * r - 1)).mpr (by omega), ?_⟩
                simp only [Bool.not_eq_true', decide_eq_false_iff_not]
                omega
              dsimp only [toM2]
              rw [congrArg Prod.fst (hN (2 * r - 1) hgt), hmul_zero_l]
        · -- (1,2) entry: (h (2*m - 1)).1 = p12a m + p12b m
          funext m
          change (h (2 * m - 1)).1 = addK (p12a m) (p12b m)
          rw [congrArg Prod.fst (hmul (2 * m - 1))]
          rw [show sumRange zeroA addA N (fun j => mulA (f j) (actPsi j (g (2 * m - 1 - j)))) = (intRange N).foldl (fun acc j => addA acc (mulA (f j) (actPsi j (g (2 * m - 1 - j))))) zeroA from sumRange_eq_foldl_intRange zeroA addA N (fun j => mulA (f j) (actPsi j (g (2 * m - 1 - j))))]
          rw [foldl_hom zeroA addA zeroK addK Prod.fst rfl (fun _ _ => rfl)]
          rw [foldl_filter_split zeroK addK hadd_assoc hadd_comm hadd_zero
              (intRange N) (fun j => decide (j % 2 = 0))]
          dsimp only [p12a, p12b]
          rw [show sumRange zeroK addK M (fun r => mulK ((toM2 f).1.1 r) ((toM2 g).1.2 (m - r))) = (intRange M).foldl (fun acc r => addK acc (mulK ((toM2 f).1.1 r) ((toM2 g).1.2 (m - r)))) zeroK from sumRange_eq_foldl_intRange zeroK addK M (fun r => mulK ((toM2 f).1.1 r) ((toM2 g).1.2 (m - r)))]
          rw [show sumRange zeroK addK M (fun r => mulK ((toM2 f).1.2 r) ((toM2 g).2.2 (m - r))) = (intRange M).foldl (fun acc r => addK acc (mulK ((toM2 f).1.2 r) ((toM2 g).2.2 (m - r)))) zeroK from sumRange_eq_foldl_intRange zeroK addK M (fun r => mulK ((toM2 f).1.2 r) ((toM2 g).2.2 (m - r)))]
          congr 1
          · apply foldl_bijection zeroK addK hadd_assoc hadd_comm hadd_zero
              ((intRange N).filter (fun j => decide (j % 2 = 0))) (intRange M)
              ((intRange_nodup N).filter _) (intRange_nodup M)
              (fun j => j / 2) (fun r => 2 * r)
              (fun j hj => by have := decide_eq_true_eq.mp (List.mem_filter.mp hj).2; omega) (fun r => by omega)
            · intro j hj _
              rw [List.mem_filter] at hj
              have hev : j % 2 = 0 := decide_eq_true_eq.mp hj.2
              dsimp only [toM2, mulA, actPsi]
              rw [if_pos hev]
              have h1 : 2 * (j / 2) = j := by omega
              have h2 : 2 * (m - j / 2) - 1 = 2 * m - 1 - j := by omega
              rw [h1, h2]
            · intro j hj hnot
              rw [List.mem_filter] at hj
              rw [mem_intRange_iff] at hnot
              have hjm := (mem_intRange_iff N j).mp hj.1
              omega
            · intro r _ hnot
              rw [List.mem_filter] at hnot
              have hgt : N < (2 * r).natAbs := by
                refine Decidable.byContradiction fun hle => ?_
                apply hnot
                exact ⟨(mem_intRange_iff N (2 * r)).mpr (by omega), decide_eq_true (by omega)⟩
              dsimp only [toM2]
              rw [congrArg Prod.fst (hN (2 * r) hgt), hmul_zero_l]
          · apply foldl_bijection zeroK addK hadd_assoc hadd_comm hadd_zero
              ((intRange N).filter (fun j => !decide (j % 2 = 0))) (intRange M)
              ((intRange_nodup N).filter _) (intRange_nodup M)
              (fun j => (j + 1) / 2) (fun r => 2 * r - 1)
              (fun j hj => by have h := (List.mem_filter.mp hj).2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; omega) (fun r => by omega)
            · intro j hj _
              rw [List.mem_filter] at hj
              have hodd : j % 2 ≠ 0 := by simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hj; exact hj.2
              dsimp only [toM2, mulA, actPsi]
              rw [if_neg hodd]
              have h1 : 2 * ((j + 1) / 2) - 1 = j := by omega
              have h2 : 2 * (m - (j + 1) / 2) = 2 * m - 1 - j := by omega
              rw [h1, h2]
            · intro j hj hnot
              rw [List.mem_filter] at hj
              rw [mem_intRange_iff] at hnot
              have hjm := (mem_intRange_iff N j).mp hj.1
              omega
            · intro r _ hnot
              rw [List.mem_filter] at hnot
              have hgt : N < (2 * r - 1).natAbs := by
                refine Decidable.byContradiction fun hle => ?_
                apply hnot
                refine ⟨(mem_intRange_iff N (2 * r - 1)).mpr (by omega), ?_⟩
                simp only [Bool.not_eq_true', decide_eq_false_iff_not]
                omega
              dsimp only [toM2]
              rw [congrArg Prod.fst (hN (2 * r - 1) hgt), hmul_zero_l]
        · -- (2,1) entry: (h (2*m + 1)).2 = p21a m + p21b m
          funext m
          change (h (2 * m + 1)).2 = addK (p21a m) (p21b m)
          rw [congrArg Prod.snd (hmul (2 * m + 1))]
          rw [show sumRange zeroA addA N (fun j => mulA (f j) (actPsi j (g (2 * m + 1 - j)))) = (intRange N).foldl (fun acc j => addA acc (mulA (f j) (actPsi j (g (2 * m + 1 - j))))) zeroA from sumRange_eq_foldl_intRange zeroA addA N (fun j => mulA (f j) (actPsi j (g (2 * m + 1 - j))))]
          rw [foldl_hom zeroA addA zeroK addK Prod.snd rfl (fun _ _ => rfl)]
          rw [foldl_filter_split zeroK addK hadd_assoc hadd_comm hadd_zero
              (intRange N) (fun j => !decide (j % 2 = 0))]
          dsimp only [p21a, p21b]
          rw [show sumRange zeroK addK M (fun r => mulK ((toM2 f).2.1 r) ((toM2 g).1.1 (m - r))) = (intRange M).foldl (fun acc r => addK acc (mulK ((toM2 f).2.1 r) ((toM2 g).1.1 (m - r)))) zeroK from sumRange_eq_foldl_intRange zeroK addK M (fun r => mulK ((toM2 f).2.1 r) ((toM2 g).1.1 (m - r)))]
          rw [show sumRange zeroK addK M (fun r => mulK ((toM2 f).2.2 r) ((toM2 g).2.1 (m - r))) = (intRange M).foldl (fun acc r => addK acc (mulK ((toM2 f).2.2 r) ((toM2 g).2.1 (m - r)))) zeroK from sumRange_eq_foldl_intRange zeroK addK M (fun r => mulK ((toM2 f).2.2 r) ((toM2 g).2.1 (m - r)))]
          congr 1
          · apply foldl_bijection zeroK addK hadd_assoc hadd_comm hadd_zero
              ((intRange N).filter (fun j => !decide (j % 2 = 0))) (intRange M)
              ((intRange_nodup N).filter _) (intRange_nodup M)
              (fun j => (j - 1) / 2) (fun r => 2 * r + 1)
              (fun j hj => by have h := (List.mem_filter.mp hj).2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; omega) (fun r => by omega)
            · intro j hj _
              rw [List.mem_filter] at hj
              have hodd : j % 2 ≠ 0 := by simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hj; exact hj.2
              dsimp only [toM2, mulA, actPsi]
              rw [if_neg hodd]
              have h1 : 2 * ((j - 1) / 2) + 1 = j := by omega
              have h2 : 2 * (m - (j - 1) / 2) = 2 * m + 1 - j := by omega
              rw [h1, h2]
            · intro j hj hnot
              rw [List.mem_filter] at hj
              rw [mem_intRange_iff] at hnot
              have hjm := (mem_intRange_iff N j).mp hj.1
              omega
            · intro r _ hnot
              rw [List.mem_filter] at hnot
              have hgt : N < (2 * r + 1).natAbs := by
                refine Decidable.byContradiction fun hle => ?_
                apply hnot
                refine ⟨(mem_intRange_iff N (2 * r + 1)).mpr (by omega), ?_⟩
                simp only [Bool.not_eq_true', decide_eq_false_iff_not]
                omega
              dsimp only [toM2]
              rw [congrArg Prod.snd (hN (2 * r + 1) hgt), hmul_zero_l]
          · apply foldl_bijection zeroK addK hadd_assoc hadd_comm hadd_zero
              ((intRange N).filter (fun j => !!decide (j % 2 = 0))) (intRange M)
              ((intRange_nodup N).filter _) (intRange_nodup M)
              (fun j => j / 2) (fun r => 2 * r)
              (fun j hj => by have h := (List.mem_filter.mp hj).2; simp only [Bool.not_not, decide_eq_true_eq] at h; omega) (fun r => by omega)
            · intro j hj _
              rw [List.mem_filter] at hj
              have hev : j % 2 = 0 := by simp only [Bool.not_not, decide_eq_true_eq] at hj; exact hj.2
              dsimp only [toM2, mulA, actPsi]
              rw [if_pos hev]
              have h1 : 2 * (j / 2) = j := by omega
              have h2 : 2 * (m - j / 2) + 1 = 2 * m + 1 - j := by omega
              rw [h1, h2]
            · intro j hj hnot
              rw [List.mem_filter] at hj
              rw [mem_intRange_iff] at hnot
              have hjm := (mem_intRange_iff N j).mp hj.1
              omega
            · intro r _ hnot
              rw [List.mem_filter] at hnot
              have hgt : N < (2 * r).natAbs := by
                refine Decidable.byContradiction fun hle => ?_
                apply hnot
                refine ⟨(mem_intRange_iff N (2 * r)).mpr (by omega), ?_⟩
                simp only [Bool.not_not, decide_eq_true_eq]
                omega
              dsimp only [toM2]
              rw [congrArg Prod.snd (hN (2 * r) hgt), hmul_zero_l]
        · -- (2,2) entry: (h (2*m)).2 = p22a m + p22b m
          funext m
          change (h (2 * m)).2 = addK (p22a m) (p22b m)
          rw [congrArg Prod.snd (hmul (2 * m))]
          rw [show sumRange zeroA addA N (fun j => mulA (f j) (actPsi j (g (2 * m - j)))) = (intRange N).foldl (fun acc j => addA acc (mulA (f j) (actPsi j (g (2 * m - j))))) zeroA from sumRange_eq_foldl_intRange zeroA addA N (fun j => mulA (f j) (actPsi j (g (2 * m - j))))]
          rw [foldl_hom zeroA addA zeroK addK Prod.snd rfl (fun _ _ => rfl)]
          rw [foldl_filter_split zeroK addK hadd_assoc hadd_comm hadd_zero
              (intRange N) (fun j => !decide (j % 2 = 0))]
          dsimp only [p22a, p22b]
          rw [show sumRange zeroK addK M (fun r => mulK ((toM2 f).2.1 r) ((toM2 g).1.2 (m - r))) = (intRange M).foldl (fun acc r => addK acc (mulK ((toM2 f).2.1 r) ((toM2 g).1.2 (m - r)))) zeroK from sumRange_eq_foldl_intRange zeroK addK M (fun r => mulK ((toM2 f).2.1 r) ((toM2 g).1.2 (m - r)))]
          rw [show sumRange zeroK addK M (fun r => mulK ((toM2 f).2.2 r) ((toM2 g).2.2 (m - r))) = (intRange M).foldl (fun acc r => addK acc (mulK ((toM2 f).2.2 r) ((toM2 g).2.2 (m - r)))) zeroK from sumRange_eq_foldl_intRange zeroK addK M (fun r => mulK ((toM2 f).2.2 r) ((toM2 g).2.2 (m - r)))]
          congr 1
          · apply foldl_bijection zeroK addK hadd_assoc hadd_comm hadd_zero
              ((intRange N).filter (fun j => !decide (j % 2 = 0))) (intRange M)
              ((intRange_nodup N).filter _) (intRange_nodup M)
              (fun j => (j - 1) / 2) (fun r => 2 * r + 1)
              (fun j hj => by have h := (List.mem_filter.mp hj).2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; omega) (fun r => by omega)
            · intro j hj _
              rw [List.mem_filter] at hj
              have hodd : j % 2 ≠ 0 := by simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hj; exact hj.2
              dsimp only [toM2, mulA, actPsi]
              rw [if_neg hodd]
              have h1 : 2 * ((j - 1) / 2) + 1 = j := by omega
              have h2 : 2 * (m - (j - 1) / 2) - 1 = 2 * m - j := by omega
              rw [h1, h2]
            · intro j hj hnot
              rw [List.mem_filter] at hj
              rw [mem_intRange_iff] at hnot
              have hjm := (mem_intRange_iff N j).mp hj.1
              omega
            · intro r _ hnot
              rw [List.mem_filter] at hnot
              have hgt : N < (2 * r + 1).natAbs := by
                refine Decidable.byContradiction fun hle => ?_
                apply hnot
                refine ⟨(mem_intRange_iff N (2 * r + 1)).mpr (by omega), ?_⟩
                simp only [Bool.not_eq_true', decide_eq_false_iff_not]
                omega
              dsimp only [toM2]
              rw [congrArg Prod.snd (hN (2 * r + 1) hgt), hmul_zero_l]
          · apply foldl_bijection zeroK addK hadd_assoc hadd_comm hadd_zero
              ((intRange N).filter (fun j => !!decide (j % 2 = 0))) (intRange M)
              ((intRange_nodup N).filter _) (intRange_nodup M)
              (fun j => j / 2) (fun r => 2 * r)
              (fun j hj => by have h := (List.mem_filter.mp hj).2; simp only [Bool.not_not, decide_eq_true_eq] at h; omega) (fun r => by omega)
            · intro j hj _
              rw [List.mem_filter] at hj
              have hev : j % 2 = 0 := by simp only [Bool.not_not, decide_eq_true_eq] at hj; exact hj.2
              dsimp only [toM2, mulA, actPsi]
              rw [if_pos hev]
              have h1 : 2 * (j / 2) = j := by omega
              have h2 : 2 * (m - j / 2) = 2 * m - j := by omega
              rw [h1, h2]
            · intro j hj hnot
              rw [List.mem_filter] at hj
              rw [mem_intRange_iff] at hnot
              have hjm := (mem_intRange_iff N j).mp hj.1
              omega
            · intro r _ hnot
              rw [List.mem_filter] at hnot
              have hgt : N < (2 * r).natAbs := by
                refine Decidable.byContradiction fun hle => ?_
                apply hnot
                refine ⟨(mem_intRange_iff N (2 * r)).mpr (by omega), ?_⟩
                simp only [Bool.not_not, decide_eq_true_eq]
                omega
              dsimp only [toM2]
              rw [congrArg Prod.snd (hN (2 * r) hgt), hmul_zero_l]
      · -- Involution preservation: toM2 (starCP actPsi f) = starM2 (toM2 f)
        intro f
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
          (funext m; dsimp only [toM2, starM2, starL, starCP, actPsi, starA])
        · have h1 : (2 * m) % 2 = 0 := by omega
          have h2 : -(2 * m) = 2 * (-m) := by omega
          rw [if_pos h1, h2]
        · have h1 : (2 * m - 1) % 2 ≠ 0 := by omega
          have h2 : -(2 * m - 1) = 2 * (-m) + 1 := by omega
          rw [if_neg h1, h2]
        · have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
          have h2 : -(2 * m + 1) = 2 * (-m) - 1 := by omega
          rw [if_neg h1, h2]
        · have h1 : (2 * m) % 2 = 0 := by omega
          have h2 : -(2 * m) = 2 * (-m) := by omega
          rw [if_pos h1, h2]
    · -- (2) Integral-domain / connectedness of K[z, z⁻¹]
      intro hdom e ⟨N, hN, he2⟩
      rcases exists_max_min_support zeroK e N hN with hall | ⟨mn, mx, hle, hne_mn, hne_mx, hlt, hgt⟩
      · left; funext n; exact hall n
      · right
        have hmx_le : mx ≤ 0 := by
          have hmx_in : mx ∈ intRange N := by
            rw [mem_intRange_iff]
            refine Decidable.byContradiction fun h => ?_
            exact hne_mx (hN mx (by omega))
          have hval : e (2 * mx) = mulK (e mx) (e mx) := by
            rw [he2 (2 * mx), show sumRange zeroK addK N (fun m => mulK (e m) (e (2 * mx - m))) = (intRange N).foldl (fun acc m => addK acc (mulK (e m) (e (2 * mx - m)))) zeroK from sumRange_eq_foldl_intRange zeroK addK N (fun m => mulK (e m) (e (2 * mx - m)))]
            have hsingle := foldl_eq_single zeroK addK hadd_assoc hadd_comm hadd_zero
              (intRange N) (intRange_nodup N) mx hmx_in (fun m => mulK (e m) (e (2 * mx - m)))
              (fun m _ hm => by
                by_cases hgt' : mx < m
                · rw [hgt m hgt', hmul_zero_l]
                · rw [hgt (2 * mx - m) (by omega), hmul_zero_r])
            have h2mx : 2 * mx - mx = mx := by omega
            rwa [h2mx] at hsingle
          have hne2 : e (2 * mx) ≠ zeroK := by
            rw [hval]
            intro h0
            rcases hdom _ _ h0 with h | h <;> exact hne_mx h
          refine Decidable.byContradiction fun hpos => ?_
          exact hne2 (hgt (2 * mx) (by omega))
        have hmn_ge : 0 ≤ mn := by
          have hmn_in : mn ∈ intRange N := by
            rw [mem_intRange_iff]
            refine Decidable.byContradiction fun h => ?_
            exact hne_mn (hN mn (by omega))
          have hval : e (2 * mn) = mulK (e mn) (e mn) := by
            rw [he2 (2 * mn), show sumRange zeroK addK N (fun m => mulK (e m) (e (2 * mn - m))) = (intRange N).foldl (fun acc m => addK acc (mulK (e m) (e (2 * mn - m)))) zeroK from sumRange_eq_foldl_intRange zeroK addK N (fun m => mulK (e m) (e (2 * mn - m)))]
            have hsingle := foldl_eq_single zeroK addK hadd_assoc hadd_comm hadd_zero
              (intRange N) (intRange_nodup N) mn hmn_in (fun m => mulK (e m) (e (2 * mn - m)))
              (fun m _ hm => by
                by_cases hlt' : m < mn
                · rw [hlt m hlt', hmul_zero_l]
                · rw [hlt (2 * mn - m) (by omega), hmul_zero_r])
            have h2mn : 2 * mn - mn = mn := by omega
            rwa [h2mn] at hsingle
          have hne2 : e (2 * mn) ≠ zeroK := by
            rw [hval]
            intro h0
            rcases hdom _ _ h0 with h | h <;> exact hne_mn h
          refine Decidable.byContradiction fun hneg => ?_
          exact hne2 (hlt (2 * mn) (by omega))
        have hmn0 : mn = 0 := by omega
        have hmx0 : mx = 0 := by omega
        subst hmn0; subst hmx0
        have he0_sq : mulK (e 0) (e 0) = e 0 := by
          have h0_in : (0 : Int) ∈ intRange N := by rw [mem_intRange_iff]; omega
          have hval := he2 0
          rw [show sumRange zeroK addK N (fun m => mulK (e m) (e (0 - m))) = (intRange N).foldl (fun acc m => addK acc (mulK (e m) (e (0 - m)))) zeroK from sumRange_eq_foldl_intRange zeroK addK N (fun m => mulK (e m) (e (0 - m)))] at hval
          have hsingle := foldl_eq_single zeroK addK hadd_assoc hadd_comm hadd_zero
            (intRange N) (intRange_nodup N) 0 h0_in (fun m => mulK (e m) (e (0 - m)))
            (fun m _ hm => by
              by_cases hpos : 0 < m
              · rw [hgt m hpos, hmul_zero_l]
              · rw [hlt m (by omega), hmul_zero_l])
          rw [Int.sub_zero] at hsingle
          exact (hval.trans hsingle).symm
        have he0_one : e 0 = oneK := by
          have hprod : mulK (e 0) (addK (e 0) (negK oneK)) = zeroK := by
            rw [hdist, ring_mul_neg zeroK addK mulK negK hadd_assoc hadd_comm hadd_zero hadd_neg hdist,
                hmul_one, he0_sq, hadd_neg]
          rcases hdom _ _ hprod with h0 | h1
          · exact absurd h0 hne_mn
          · have h2 := congrArg (fun x => addK x oneK) h1
            rw [hadd_zero_l, hadd_assoc, hadd_comm (negK oneK), hadd_neg, hadd_zero] at h2
            exact h2
        funext n
        dsimp only [oneL]
        by_cases hn : n = 0
        · rw [if_pos hn, hn, he0_one]
        · rw [if_neg hn]
          by_cases hpos : 0 < n
          · exact hgt n hpos
          · exact hlt n (by omega)
  · -- ========================================================
    -- Part (3): Algebraic stabilization obstruction
    --           (R × R) ⊗ M_∞ ≇ M₂(R) ⊗ M_∞
    -- ========================================================
    intro R zeroR oneR addR mulR
      hadd_assoc hadd_comm hadd_zero
      hmul_one_l hmul_one_r hmul_zero_l hmul_zero_r hdist_l hdist_r
      hone_ne_zero hno_idem
      sumNat FinMat IsMatMul zeroP addP mulP M2R zeroM addM mulM
    rintro ⟨Φ, Ψ, hΦfin, hΨfin, hΨΦ, hΦΨ, hΦzero, hΦadd, hΦmul⟩
    have hadd_zero_l : ∀ a : R, addR zeroR a = a := fun a => by rw [hadd_comm, hadd_zero]
    -- Derived ring laws on M₂(R)
    have haddM_assoc : ∀ x y z : M2R, addM (addM x y) z = addM x (addM y z) := fun x y z =>
      Prod.ext (Prod.ext (hadd_assoc _ _ _) (hadd_assoc _ _ _))
               (Prod.ext (hadd_assoc _ _ _) (hadd_assoc _ _ _))
    have haddM_comm : ∀ x y : M2R, addM x y = addM y x := fun x y =>
      Prod.ext (Prod.ext (hadd_comm _ _) (hadd_comm _ _))
               (Prod.ext (hadd_comm _ _) (hadd_comm _ _))
    have haddM_zero : ∀ x : M2R, addM x zeroM = x := fun x =>
      Prod.ext (Prod.ext (hadd_zero _) (hadd_zero _))
               (Prod.ext (hadd_zero _) (hadd_zero _))
    have hmulM_zero_l : ∀ x : M2R, mulM zeroM x = zeroM := fun x =>
      Prod.ext (Prod.ext (by dsimp only [mulM, zeroM]; rw [hmul_zero_l, hmul_zero_l, hadd_zero])
                         (by dsimp only [mulM, zeroM]; rw [hmul_zero_l, hmul_zero_l, hadd_zero]))
               (Prod.ext (by dsimp only [mulM, zeroM]; rw [hmul_zero_l, hmul_zero_l, hadd_zero])
                         (by dsimp only [mulM, zeroM]; rw [hmul_zero_l, hmul_zero_l, hadd_zero]))
    have hmulM_zero_r : ∀ x : M2R, mulM x zeroM = zeroM := fun x =>
      Prod.ext (Prod.ext (by dsimp only [mulM, zeroM]; rw [hmul_zero_r, hmul_zero_r, hadd_zero])
                         (by dsimp only [mulM, zeroM]; rw [hmul_zero_r, hmul_zero_r, hadd_zero]))
               (Prod.ext (by dsimp only [mulM, zeroM]; rw [hmul_zero_r, hmul_zero_r, hadd_zero])
                         (by dsimp only [mulM, zeroM]; rw [hmul_zero_r, hmul_zero_r, hadd_zero]))
    -- Uniqueness of IsMatMul for M₂(R)
    have hmulM_uniq : ∀ X Y Z₁ Z₂,
        IsMatMul zeroM addM mulM X Y Z₁ → IsMatMul zeroM addM mulM X Y Z₂ → Z₁ = Z₂ := by
      intro X Y Z₁ Z₂ ⟨N₁, hN₁, hZ₁⟩ ⟨N₂, hN₂, hZ₂⟩
      funext i j
      rw [hZ₁ i j, hZ₂ i j]
      dsimp only [sumNat]
      have h1 := sumNat_eq_of_support zeroM addM haddM_zero (Nat.le_max_left N₁ N₂)
        (fun k => mulM (X i k) (Y k j)) (fun k hk => by rw [hN₁ i k (Or.inr hk), hmulM_zero_l])
      have h2 := sumNat_eq_of_support zeroM addM haddM_zero (Nat.le_max_right N₁ N₂)
        (fun k => mulM (X i k) (Y k j)) (fun k hk => by rw [hN₂ i k (Or.inr hk), hmulM_zero_l])
      rw [← h1, h2]
    -- Helper: product of two finite-support M₂(R) matrices
    let matMulM : Nat → (Nat → Nat → M2R) → (Nat → Nat → M2R) → (Nat → Nat → M2R) :=
      fun N X Y i j => sumNat zeroM addM N (fun k => mulM (X i k) (Y k j))
    have hmatMulM_fin : ∀ N X Y,
        (∀ i j, N ≤ i ∨ N ≤ j → X i j = zeroM) →
        (∀ i j, N ≤ i ∨ N ≤ j → Y i j = zeroM) →
        FinMat zeroM (matMulM N X Y) := by
      intro N X Y hX hY
      refine ⟨N, fun i j hij => ?_⟩
      dsimp only [matMulM, sumNat]
      apply foldl_zero zeroM addM haddM_zero
      intro k _
      rcases hij with hi | hj
      · rw [hX i k (Or.inl hi), hmulM_zero_l]
      · rw [hY k j (Or.inr hj), hmulM_zero_r]
    -- Two-sided ideals I, J in M₂(R) ⊗ M_∞ transported from (R × R) ⊗ M_∞
    let I : (Nat → Nat → M2R) → Prop := fun Y => FinMat zeroM Y ∧ ∀ i j, (Ψ Y i j).2 = zeroR
    let J : (Nat → Nat → M2R) → Prop := fun Y => FinMat zeroM Y ∧ ∀ i j, (Ψ Y i j).1 = zeroR
    have hIJ_zero : ∀ Y, I Y → J Y → Y = fun _ _ => zeroM := by
      intro Y ⟨hYf, hI⟩ ⟨_, hJ⟩
      have hΨ0 : Ψ Y = fun _ _ => zeroP := by
        funext i j; exact Prod.ext (hJ i j) (hI i j)
      rw [← hΦΨ Y hYf, hΨ0, hΦzero]
    -- Ψ preserves multiplication (since Φ is a bijection preserving multiplication)
    have hΨmul : ∀ X Y Z, FinMat zeroM X → FinMat zeroM Y → FinMat zeroM Z →
        IsMatMul zeroM addM mulM X Y Z →
        IsMatMul zeroP addP mulP (Ψ X) (Ψ Y) (Ψ Z) := by
      intro X Y Z hXf hYf hZf hmul
      obtain ⟨Nx, hNx⟩ := hΨfin X hXf
      obtain ⟨Ny, hNy⟩ := hΨfin Y hYf
      let M := max Nx Ny
      let W : Nat → Nat → R × R := fun i j => sumNat zeroP addP M (fun k => mulP (Ψ X i k) (Ψ Y k j))
      have haddP_zero : ∀ x : R × R, addP x zeroP = x :=
        fun x => Prod.ext (hadd_zero x.1) (hadd_zero x.2)
      have hmulP_zero_l : ∀ x : R × R, mulP zeroP x = zeroP :=
        fun x => Prod.ext (hmul_zero_l x.1) (hmul_zero_l x.2)
      have hmulP_zero_r : ∀ x : R × R, mulP x zeroP = zeroP :=
        fun x => Prod.ext (hmul_zero_r x.1) (hmul_zero_r x.2)
      have hWf : FinMat zeroP W := by
        refine ⟨M, fun i j hij => ?_⟩
        dsimp only [W, sumNat]
        apply foldl_zero zeroP addP haddP_zero
        intro k _
        rcases hij with hi | hj
        · rw [hNx i k (Or.inl (Nat.le_trans (Nat.le_max_left _ _) hi)), hmulP_zero_l]
        · rw [hNy k j (Or.inr (Nat.le_trans (Nat.le_max_right _ _) hj)), hmulP_zero_r]
      have hmulW : IsMatMul zeroP addP mulP (Ψ X) (Ψ Y) W :=
        ⟨M, fun i j hij => hNx i j (by rcases hij with h | h; exact Or.inl (Nat.le_trans (Nat.le_max_left _ _) h); exact Or.inr (Nat.le_trans (Nat.le_max_left _ _) h)),
         fun _ _ => rfl⟩
      have hΦW := hΦmul (Ψ X) (Ψ Y) W (hΨfin X hXf) (hΨfin Y hYf) hWf hmulW
      rw [hΦΨ X hXf, hΦΨ Y hYf] at hΦW
      have hEq : Z = Φ W := hmulM_uniq X Y Z (Φ W) hmul hΦW
      rw [hEq, hΨΦ W hWf]
      exact hmulW
    -- Ideal closure of I and J under left/right multiplication
    have hI_mul : ∀ X Y Z, FinMat zeroM X → FinMat zeroM Y → FinMat zeroM Z →
        IsMatMul zeroM addM mulM X Y Z → (I X ∨ I Y) → I Z := by
      intro X Y Z hXf hYf hZf hmul hXY
      obtain ⟨N, _, hZ⟩ := hΨmul X Y Z hXf hYf hZf hmul
      refine ⟨hZf, fun i j => ?_⟩
      rw [hZ i j]
      dsimp only [sumNat]
      have h2 := foldl_hom zeroP addP zeroR addR Prod.snd rfl (fun _ _ => rfl)
        (List.range N) (fun k => mulP (Ψ X i k) (Ψ Y k j))
      rw [h2]
      apply foldl_zero zeroR addR hadd_zero
      intro k _
      rcases hXY with ⟨_, hIX⟩ | ⟨_, hIY⟩
      · dsimp only [mulP]; rw [hIX i k, hmul_zero_l]
      · dsimp only [mulP]; rw [hIY k j, hmul_zero_r]
    have hJ_mul : ∀ X Y Z, FinMat zeroM X → FinMat zeroM Y → FinMat zeroM Z →
        IsMatMul zeroM addM mulM X Y Z → (J X ∨ J Y) → J Z := by
      intro X Y Z hXf hYf hZf hmul hXY
      obtain ⟨N, _, hZ⟩ := hΨmul X Y Z hXf hYf hZf hmul
      refine ⟨hZf, fun i j => ?_⟩
      rw [hZ i j]
      dsimp only [sumNat]
      have h1 := foldl_hom zeroP addP zeroR addR Prod.fst rfl (fun _ _ => rfl)
        (List.range N) (fun k => mulP (Ψ X i k) (Ψ Y k j))
      rw [h1]
      apply foldl_zero zeroR addR hadd_zero
      intro k _
      rcases hXY with ⟨_, hJX⟩ | ⟨_, hJY⟩
      · dsimp only [mulP]; rw [hJX i k, hmul_zero_l]
      · dsimp only [mulP]; rw [hJY k j, hmul_zero_r]
    -- Every finite-support Y splits as Y = A + B with A ∈ I, B ∈ J
    have hsplit : ∀ Y, FinMat zeroM Y →
        ∃ A B, I A ∧ J B ∧ Y = fun i j => addM (A i j) (B i j) := by
      intro Y hYf
      obtain ⟨N, hN⟩ := hΨfin Y hYf
      let X₁ : Nat → Nat → R × R := fun i j => ((Ψ Y i j).1, zeroR)
      let X₂ : Nat → Nat → R × R := fun i j => (zeroR, (Ψ Y i j).2)
      have hX₁f : FinMat zeroP X₁ := ⟨N, fun i j hij => by dsimp only [X₁]; rw [hN i j hij]⟩
      have hX₂f : FinMat zeroP X₂ := ⟨N, fun i j hij => by dsimp only [X₂]; rw [hN i j hij]⟩
      refine ⟨Φ X₁, Φ X₂, ⟨hΦfin X₁ hX₁f, fun i j => by rw [hΨΦ X₁ hX₁f]⟩,
              ⟨hΦfin X₂ hX₂f, fun i j => by rw [hΨΦ X₂ hX₂f]⟩, ?_⟩
      have hsum : Ψ Y = fun i j => addP (X₁ i j) (X₂ i j) := by
        funext i j
        dsimp only [addP, X₁, X₂]
        rw [hadd_zero, hadd_zero_l]
      have hΦs := hΦadd X₁ X₂ hX₁f hX₂f
      rw [← hsum, hΦΨ Y hYf] at hΦs
      exact hΦs
    -- Corner matrix unit E₀(c) = ((c, 0), (0, 0)) at (0, 0)
    let corner : R → (Nat → Nat → M2R) := fun c i j =>
      if i = 0 ∧ j = 0 then ((c, zeroR), (zeroR, zeroR)) else zeroM
    have hcorner_fin : ∀ c : R, FinMat zeroM (corner c) :=
      fun c => ⟨1, fun i j hij => by dsimp only [corner]; rw [if_neg (by omega)]⟩
    let E₀ := corner oneR
    have hE₀_fin : FinMat zeroM E₀ := hcorner_fin oneR
    -- Sandwiching any matrix Z with E₀ gives corner (Z 0 0).1.1
    have hsandwich : ∀ Z : Nat → Nat → M2R, FinMat zeroM Z →
        IsMatMul zeroM addM mulM E₀ Z (fun i j => if i = 0 then mulM ((oneR, zeroR), (zeroR, zeroR)) (Z 0 j) else zeroM) := by
      intro Z _
      refine ⟨1, fun i j hij => by dsimp only [E₀, corner]; rw [if_neg (by omega)], fun i j => ?_⟩
      simp only [sumNat, List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
      rw [haddM_comm, haddM_zero]
      dsimp only [E₀, corner]
      by_cases hi : i = 0
      · rw [if_pos hi, if_pos ⟨hi, rfl⟩]
      · rw [if_neg hi, if_neg (fun h => hi h.1), hmulM_zero_l]
    have hsandwich2 : ∀ Z : Nat → Nat → M2R, FinMat zeroM Z →
        IsMatMul zeroM addM mulM
          (fun i j => if i = 0 then mulM ((oneR, zeroR), (zeroR, zeroR)) (Z 0 j) else zeroM)
          E₀ (corner (Z 0 0).1.1) := by
      intro Z ⟨N, hN⟩
      let M := max N 1
      refine ⟨M, fun i j hij => ?_, fun i j => ?_⟩
      · dsimp only
        by_cases hi : i = 0
        · rw [if_pos hi]
          rcases hij with h | h
          · omega
          · rw [hN 0 j (Or.inr (Nat.le_trans (Nat.le_max_left _ _) h)), hmulM_zero_r]
        · rw [if_neg hi]
      · dsimp only [sumNat]
        rw [sumNat_eq_single zeroM addM haddM_assoc haddM_comm haddM_zero M 0 (by omega)
            _ (fun k hk => by
              dsimp only [E₀, corner]
              rw [if_neg (show ¬(k = 0 ∧ j = 0) by omega), hmulM_zero_r])]
        dsimp only [E₀, corner]
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · rw [if_pos ⟨hi, hj⟩, if_pos hi, if_pos ⟨rfl, hj⟩]
          dsimp only [mulM]
          refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
          · dsimp only; rw [hmul_one_l, hmul_zero_l, hadd_zero, hmul_one_r, hmul_zero_r, hadd_zero]
          · dsimp only; rw [hmul_zero_r, hmul_zero_r, hadd_zero]
          · dsimp only; simp only [hmul_zero_l, hadd_zero]
          · dsimp only; rw [hmul_zero_r, hmul_zero_r, hadd_zero]
        · rw [if_neg (show ¬(i = 0 ∧ j = 0) by omega), if_neg (show ¬(0 = 0 ∧ j = 0) by omega), hmulM_zero_r]
        · rw [if_neg (show ¬(i = 0 ∧ j = 0) by omega), if_neg hi, hmulM_zero_l]
        · rw [if_neg (show ¬(i = 0 ∧ j = 0) by omega), if_neg hi, hmulM_zero_l]
    -- Product of two corner matrices
    have hcorner_mul : ∀ c d : R, IsMatMul zeroM addM mulM (corner c) (corner d) (corner (mulR c d)) := by
      intro c d
      refine ⟨1, fun i j hij => by dsimp only [corner]; rw [if_neg (by omega)], fun i j => ?_⟩
      simp only [sumNat, List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
      rw [haddM_comm, haddM_zero]
      dsimp only [corner]
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · rw [if_pos ⟨hi, hj⟩, if_pos ⟨hi, rfl⟩, if_pos ⟨rfl, hj⟩]
        dsimp only [mulM]
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · dsimp only; simp only [hmul_zero_l, hadd_zero]
        · dsimp only; simp only [hmul_zero_r, hadd_zero]
        · dsimp only; simp only [hmul_zero_l, hadd_zero]
        · dsimp only; simp only [hmul_zero_l, hadd_zero]
      · rw [if_neg (show ¬(i = 0 ∧ j = 0) by omega), if_neg (show ¬(0 = 0 ∧ j = 0) by omega), hmulM_zero_r]
      · rw [if_neg (show ¬(i = 0 ∧ j = 0) by omega), if_neg (show ¬(i = 0 ∧ 0 = 0) by omega), hmulM_zero_l]
      · rw [if_neg (show ¬(i = 0 ∧ j = 0) by omega), if_neg (show ¬(i = 0 ∧ 0 = 0) by omega), hmulM_zero_l]
    -- Decompose E₀ = A + B with A ∈ I, B ∈ J and sandwich
    obtain ⟨A, B, hIA, hJB, hE₀_eq⟩ := hsplit E₀ hE₀_fin
    let r : R := (A 0 0).1.1
    let s : R := (B 0 0).1.1
    have hA_left_fin : FinMat zeroM (fun i j => if i = 0 then mulM ((oneR, zeroR), (zeroR, zeroR)) (A 0 j) else zeroM) := by
      obtain ⟨N, hN⟩ := hIA.1
      refine ⟨max N 1, fun i j hij => ?_⟩
      dsimp only
      by_cases hi : i = 0
      · rw [if_pos hi]
        rcases hij with h | h
        · omega
        · rw [hN 0 j (Or.inr (Nat.le_trans (Nat.le_max_left _ _) h)), hmulM_zero_r]
      · rw [if_neg hi]
    have hB_left_fin : FinMat zeroM (fun i j => if i = 0 then mulM ((oneR, zeroR), (zeroR, zeroR)) (B 0 j) else zeroM) := by
      obtain ⟨N, hN⟩ := hJB.1
      refine ⟨max N 1, fun i j hij => ?_⟩
      dsimp only
      by_cases hi : i = 0
      · rw [if_pos hi]
        rcases hij with h | h
        · omega
        · rw [hN 0 j (Or.inr (Nat.le_trans (Nat.le_max_left _ _) h)), hmulM_zero_r]
      · rw [if_neg hi]
    have hIr : I (corner r) :=
      hI_mul _ E₀ (corner r) hA_left_fin hE₀_fin (hcorner_fin r) (hsandwich2 A hIA.1)
        (Or.inl (hI_mul E₀ A _ hE₀_fin hIA.1 hA_left_fin (hsandwich A hIA.1) (Or.inr hIA)))
    have hJs : J (corner s) :=
      hJ_mul _ E₀ (corner s) hB_left_fin hE₀_fin (hcorner_fin s) (hsandwich2 B hJB.1)
        (Or.inl (hJ_mul E₀ B _ hE₀_fin hJB.1 hB_left_fin (hsandwich B hJB.1) (Or.inr hJB)))
    have hrs_sum : addR r s = oneR := by
      have h00 := congrArg (fun M => (M 0 0).1.1) hE₀_eq
      dsimp only [E₀, corner, addM] at h00
      exact h00.symm
    have hrs_mul : mulR r s = zeroR := by
      have hIrs : I (corner (mulR r s)) :=
        hI_mul (corner r) (corner s) _ (hcorner_fin r) (hcorner_fin s) (hcorner_fin _) (hcorner_mul r s) (Or.inl hIr)
      have hJrs : J (corner (mulR r s)) :=
        hJ_mul (corner r) (corner s) _ (hcorner_fin r) (hcorner_fin s) (hcorner_fin _) (hcorner_mul r s) (Or.inr hJs)
      have h0 := hIJ_zero _ hIrs hJrs
      exact congrArg (fun M => (M 0 0).1.1) h0
    have hsr_mul : mulR s r = zeroR := by
      have hIsr : I (corner (mulR s r)) :=
        hI_mul (corner s) (corner r) _ (hcorner_fin s) (hcorner_fin r) (hcorner_fin _) (hcorner_mul s r) (Or.inr hIr)
      have hJsr : J (corner (mulR s r)) :=
        hJ_mul (corner s) (corner r) _ (hcorner_fin s) (hcorner_fin r) (hcorner_fin _) (hcorner_mul s r) (Or.inl hJs)
      have h0 := hIJ_zero _ hIsr hJsr
      exact congrArg (fun M => (M 0 0).1.1) h0
    have hr_idem : mulR r r = r := by
      calc mulR r r = addR (mulR r r) zeroR := (hadd_zero _).symm
        _ = addR (mulR r r) (mulR r s) := by rw [hrs_mul]
        _ = mulR r (addR r s) := (hdist_l r r s).symm
        _ = mulR r oneR := by rw [hrs_sum]
        _ = r := hmul_one_r r
    have hr_cent : ∀ c : R, mulR r c = mulR c r := by
      intro c
      have hrcs : mulR (mulR r c) s = zeroR := by
        have h1 : I (corner (mulR r c)) :=
          hI_mul (corner r) (corner c) _ (hcorner_fin r) (hcorner_fin c) (hcorner_fin _) (hcorner_mul r c) (Or.inl hIr)
        have hI0 : I (corner (mulR (mulR r c) s)) :=
          hI_mul (corner (mulR r c)) (corner s) _ (hcorner_fin _) (hcorner_fin s) (hcorner_fin _) (hcorner_mul _ s) (Or.inl h1)
        have hJ0 : J (corner (mulR (mulR r c) s)) :=
          hJ_mul (corner (mulR r c)) (corner s) _ (hcorner_fin _) (hcorner_fin s) (hcorner_fin _) (hcorner_mul _ s) (Or.inr hJs)
        exact congrArg (fun M => (M 0 0).1.1) (hIJ_zero _ hI0 hJ0)
      have hscr : mulR (mulR s c) r = zeroR := by
        have h1 : J (corner (mulR s c)) :=
          hJ_mul (corner s) (corner c) _ (hcorner_fin s) (hcorner_fin c) (hcorner_fin _) (hcorner_mul s c) (Or.inl hJs)
        have hI0 : I (corner (mulR (mulR s c) r)) :=
          hI_mul (corner (mulR s c)) (corner r) _ (hcorner_fin _) (hcorner_fin r) (hcorner_fin _) (hcorner_mul _ r) (Or.inr hIr)
        have hJ0 : J (corner (mulR (mulR s c) r)) :=
          hJ_mul (corner (mulR s c)) (corner r) _ (hcorner_fin _) (hcorner_fin r) (hcorner_fin _) (hcorner_mul _ r) (Or.inl h1)
        exact congrArg (fun M => (M 0 0).1.1) (hIJ_zero _ hI0 hJ0)
      have hleft : mulR r c = mulR (mulR r c) r := by
        calc mulR r c = mulR (mulR r c) oneR := (hmul_one_r _).symm
          _ = mulR (mulR r c) (addR r s) := by rw [hrs_sum]
          _ = addR (mulR (mulR r c) r) (mulR (mulR r c) s) := hdist_l _ _ _
          _ = mulR (mulR r c) r := by rw [hrcs, hadd_zero]
      have hright : mulR c r = mulR (mulR r c) r := by
        calc mulR c r = mulR (mulR oneR c) r := by rw [hmul_one_l]
          _ = mulR (mulR (addR r s) c) r := by rw [hrs_sum]
          _ = mulR (addR (mulR r c) (mulR s c)) r := by rw [hdist_r]
          _ = addR (mulR (mulR r c) r) (mulR (mulR s c) r) := hdist_r _ _ _
          _ = mulR (mulR r c) r := by rw [hscr, hadd_zero]
      exact hleft.trans hright.symm
    -- Helper: if E₀ ∈ K_ideal and Y ∈ opposite ideal, then Y = 0
    have kill_by_E₀ : ∀ (Y : Nat → Nat → M2R),
        (I E₀ ∧ J Y) ∨ (J E₀ ∧ I Y) → Y = fun _ _ => zeroM := by
      intro Y hIJ
      have hYf : FinMat zeroM Y := by rcases hIJ with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h.1
      obtain ⟨NY, hNY⟩ := hYf
      -- For any (i, j) and any 2x2 block selector (a, b), sandwich Y with L, R to extract Y i j
      have hkill_entry : ∀ (i j : Nat) (Lblk Rblk : M2R),
          (mulM (mulM Lblk (Y i j)) Rblk).1.1 = zeroR := by
        intro i j Lblk Rblk
        let L : Nat → Nat → M2R := fun u v => if u = 0 ∧ v = i then Lblk else zeroM
        let Rmat : Nat → Nat → M2R := fun u v => if u = j ∧ v = 0 then Rblk else zeroM
        let N := max (max NY (i + 1)) (j + 1)
        have hLf : ∀ u v, N ≤ u ∨ N ≤ v → L u v = zeroM :=
          fun u v h => by dsimp only [L]; rw [if_neg (by omega)]
        have hRf : ∀ u v, N ≤ u ∨ N ≤ v → Rmat u v = zeroM :=
          fun u v h => by dsimp only [Rmat]; rw [if_neg (by omega)]
        have hYf' : ∀ u v, N ≤ u ∨ N ≤ v → Y u v = zeroM :=
          fun u v h => hNY u v (by rcases h with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
        let LY := matMulM N L Y
        let LYR := matMulM N LY Rmat
        let ELYR := matMulM N E₀ LYR
        have hLYf : FinMat zeroM LY := hmatMulM_fin N L Y hLf hYf'
        have hLYf' : ∀ u v, N ≤ u ∨ N ≤ v → LY u v = zeroM := by
          obtain ⟨M0, _⟩ := hLYf
          intro u v huv
          dsimp only [LY, matMulM, sumNat]
          apply foldl_zero zeroM addM haddM_zero
          intro k _
          rcases huv with hu | hv
          · rw [hLf u k (Or.inl hu), hmulM_zero_l]
          · rw [hYf' k v (Or.inr hv), hmulM_zero_r]
        have hLYRf : FinMat zeroM LYR := hmatMulM_fin N LY Rmat hLYf' hRf
        have hELYRf : FinMat zeroM ELYR :=
          hmatMulM_fin N E₀ LYR (fun u v h => by dsimp only [E₀, corner]; rw [if_neg (by omega)])
            (fun u v huv => by
              dsimp only [LYR, matMulM, sumNat]
              apply foldl_zero zeroM addM haddM_zero
              intro k _
              rcases huv with hu | hv
              · rw [hLYf' u k (Or.inl hu), hmulM_zero_l]
              · rw [hRf k v (Or.inr hv), hmulM_zero_r])
        have hmul1 : IsMatMul zeroM addM mulM L Y LY := ⟨N, hLf, fun _ _ => rfl⟩
        have hmul2 : IsMatMul zeroM addM mulM LY Rmat LYR := ⟨N, hLYf', fun _ _ => rfl⟩
        have hmul3 : IsMatMul zeroM addM mulM E₀ LYR ELYR :=
          ⟨N, fun u v h => by dsimp only [E₀, corner]; rw [if_neg (by omega)], fun _ _ => rfl⟩
        have hELYR_zero : ELYR = fun _ _ => zeroM := by
          rcases hIJ with ⟨hIE, hJY⟩ | ⟨hJE, hIY⟩
          · have hJ1 := hJ_mul L Y LY ⟨N, hLf⟩ ⟨N, hYf'⟩ hLYf hmul1 (Or.inr hJY)
            have hJ2 := hJ_mul LY Rmat LYR hLYf ⟨N, hRf⟩ hLYRf hmul2 (Or.inl hJ1)
            have hI3 := hI_mul E₀ LYR ELYR hE₀_fin hLYRf hELYRf hmul3 (Or.inl hIE)
            have hJ3 := hJ_mul E₀ LYR ELYR hE₀_fin hLYRf hELYRf hmul3 (Or.inr hJ2)
            exact hIJ_zero ELYR hI3 hJ3
          · have hI1 := hI_mul L Y LY ⟨N, hLf⟩ ⟨N, hYf'⟩ hLYf hmul1 (Or.inr hIY)
            have hI2 := hI_mul LY Rmat LYR hLYf ⟨N, hRf⟩ hLYRf hmul2 (Or.inl hI1)
            have hI3 := hI_mul E₀ LYR ELYR hE₀_fin hLYRf hELYRf hmul3 (Or.inr hI2)
            have hJ3 := hJ_mul E₀ LYR ELYR hE₀_fin hLYRf hELYRf hmul3 (Or.inl hJE)
            exact hIJ_zero ELYR hI3 hJ3
        have h00 := congrArg (fun M => (M 0 0).1.1) hELYR_zero
        have hELYR00 : (ELYR 0 0).1.1 = (mulM (mulM Lblk (Y i j)) Rblk).1.1 := by
          dsimp only [ELYR, matMulM, sumNat]
          rw [sumNat_eq_single zeroM addM haddM_assoc haddM_comm haddM_zero N 0 (by omega)
              _ (fun k hk => by dsimp only [E₀, corner]; rw [if_neg (fun h => hk h.2), hmulM_zero_l])]
          dsimp only [E₀, corner]
          rw [if_pos ⟨rfl, rfl⟩]
          have hLYR00 : LYR 0 0 = mulM (mulM Lblk (Y i j)) Rblk := by
            dsimp only [LYR, matMulM, sumNat]
            rw [sumNat_eq_single zeroM addM haddM_assoc haddM_comm haddM_zero N j (by omega)
                _ (fun k hk => by dsimp only [Rmat]; rw [if_neg (fun h => hk h.1), hmulM_zero_r])]
            dsimp only [Rmat]; rw [if_pos ⟨rfl, rfl⟩]
            congr 1
            dsimp only [LY, matMulM, sumNat]
            rw [sumNat_eq_single zeroM addM haddM_assoc haddM_comm haddM_zero N i (by omega)
                _ (fun k hk => by dsimp only [L]; rw [if_neg (fun h => hk h.2), hmulM_zero_l])]
            dsimp only [L]; rw [if_pos ⟨rfl, rfl⟩]
          rw [hLYR00]
          dsimp only [mulM]
          rw [hmul_one_l, hmul_zero_l, hadd_zero]
        rw [← hELYR00]
        exact h00
      funext i j
      let e11 : M2R := ((oneR, zeroR), (zeroR, zeroR))
      let e12 : M2R := ((zeroR, oneR), (zeroR, zeroR))
      let e21 : M2R := ((zeroR, zeroR), (oneR, zeroR))
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · have h := hkill_entry i j e11 e11
        dsimp only [mulM, e11] at h
        rwa [hmul_one_l, hmul_zero_l, hadd_zero, hmul_one_r, hmul_zero_r, hadd_zero] at h
      · have h := hkill_entry i j e11 e21
        dsimp only [mulM, e11, e21] at h
        rw [hmul_zero_r, hmul_one_r, hadd_zero_l, hmul_one_l, hmul_zero_l, hadd_zero] at h
        exact h
      · have h := hkill_entry i j e12 e11
        dsimp only [mulM, e12, e11] at h
        rwa [hmul_zero_l, hmul_one_l, hadd_zero_l, hmul_one_r, hmul_zero_r, hadd_zero] at h
      · have h := hkill_entry i j e12 e21
        dsimp only [mulM, e12, e21] at h
        rw [hmul_zero_r, hmul_one_r, hadd_zero_l, hmul_zero_l, hmul_one_l, hadd_zero_l] at h
        exact h
    -- Apply hno_idem to r: either r = 0 (so s = 1, E₀ ∈ J) or r = 1 (so E₀ ∈ I)
    rcases hno_idem r hr_idem hr_cent with hr0 | hr1
    · have hs1 : s = oneR := by rw [hr0, hadd_zero_l] at hrs_sum; exact hrs_sum
      have hJE₀ : J E₀ := by dsimp only [E₀]; rw [← hs1]; exact hJs
      -- Nonzero element X₁ = E₀((1, 0)) has Φ X₁ ∈ I, hence Φ X₁ = 0, contradiction!
      let X₁ : Nat → Nat → R × R := fun i j => if i = 0 ∧ j = 0 then (oneR, zeroR) else zeroP
      have hX₁f : FinMat zeroP X₁ := ⟨1, fun i j hij => by dsimp only [X₁]; rw [if_neg (by omega)]⟩
      have hI1 : I (Φ X₁) := ⟨hΦfin X₁ hX₁f, fun i j => by rw [hΨΦ X₁ hX₁f]; dsimp only [X₁]; split <;> rfl⟩
      have hΦX₁0 : Φ X₁ = fun _ _ => zeroM := kill_by_E₀ (Φ X₁) (Or.inr ⟨hJE₀, hI1⟩)
      have hX₁0 : X₁ = fun _ _ => zeroP := by
        calc X₁ = Ψ (Φ X₁) := (hΨΦ X₁ hX₁f).symm
          _ = Ψ (fun _ _ => zeroM) := by rw [hΦX₁0]
          _ = Ψ (Φ (fun _ _ => zeroP)) := by rw [hΦzero]
          _ = fun _ _ => zeroP := hΨΦ _ ⟨0, fun _ _ _ => rfl⟩
      exact hone_ne_zero (congrArg (fun M => (M 0 0).1) hX₁0)
    · have hIE₀ : I E₀ := by dsimp only [E₀]; rw [← hr1]; exact hIr
      -- Nonzero element X₂ = E₀((0, 1)) has Φ X₂ ∈ J, hence Φ X₂ = 0, contradiction!
      let X₂ : Nat → Nat → R × R := fun i j => if i = 0 ∧ j = 0 then (zeroR, oneR) else zeroP
      have hX₂f : FinMat zeroP X₂ := ⟨1, fun i j hij => by dsimp only [X₂]; rw [if_neg (by omega)]⟩
      have hJ2 : J (Φ X₂) := ⟨hΦfin X₂ hX₂f, fun i j => by rw [hΨΦ X₂ hX₂f]; dsimp only [X₂]; split <;> rfl⟩
      have hΦX₂0 : Φ X₂ = fun _ _ => zeroM := kill_by_E₀ (Φ X₂) (Or.inl ⟨hIE₀, hJ2⟩)
      have hX₂0 : X₂ = fun _ _ => zeroP := by
        calc X₂ = Ψ (Φ X₂) := (hΨΦ X₂ hX₂f).symm
          _ = Ψ (fun _ _ => zeroM) := by rw [hΦX₂0]
          _ = Ψ (Φ (fun _ _ => zeroP)) := by rw [hΦzero]
          _ = fun _ _ => zeroP := hΨΦ _ ⟨0, fun _ _ _ => rfl⟩
      exact hone_ne_zero (congrArg (fun M => (M 0 0).2) hX₂0)
  · -- ========================================================
    -- Part (4): Topological / C*-algebraic stabilization obstruction
    -- ========================================================
    intro S zeroS addS mulS IsClosed e₀
      hadd_zero_r hadd_zero_l hmul_assoc hdist_l hdist_r
      he₀_idem hcorner_idem hdense
      I J hIcl hJcl hIid hJid hIJdisj hIJsum
    obtain ⟨a, b, hIa, hJb, he₀_eq⟩ := hIJsum e₀
    let a' := mulS (mulS e₀ a) e₀
    let b' := mulS (mulS e₀ b) e₀
    have hIa' : I a' := (hIid _ e₀ (hIid a e₀ hIa).2).1
    have hJb' : J b' := (hJid _ e₀ (hJid b e₀ hJb).2).1
    have hsum' : addS a' b' = e₀ := by
      dsimp only [a', b']
      rw [← hdist_r, ← hdist_l, ← he₀_eq, he₀_idem, he₀_idem]
    have he₀a' : mulS e₀ a' = a' := by dsimp only [a']; rw [← hmul_assoc, ← hmul_assoc, he₀_idem]
    have ha'e₀ : mulS a' e₀ = a' := by dsimp only [a']; rw [hmul_assoc, he₀_idem]
    have ha'b' : mulS a' b' = zeroS := hIJdisj _ (hIid a' b' hIa').1 (hJid b' a' hJb').2
    have ha'_idem : mulS a' a' = a' := by
      calc mulS a' a' = addS (mulS a' a') zeroS := (hadd_zero_r _).symm
        _ = addS (mulS a' a') (mulS a' b') := by rw [ha'b']
        _ = mulS a' (addS a' b') := (hdist_l a' a' b').symm
        _ = mulS a' e₀ := by rw [hsum']
        _ = a' := ha'e₀
    have ha'_cent : ∀ c : S, mulS e₀ c = c → mulS c e₀ = c → mulS a' c = mulS c a' := by
      intro c hec hce
      have ha'cb' : mulS (mulS a' c) b' = zeroS :=
        hIJdisj _ (hIid _ b' (hIid a' c hIa').1).1 (hJid b' _ hJb').2
      have hb'ca' : mulS (mulS b' c) a' = zeroS :=
        hIJdisj _ (hIid a' _ hIa').2 (hJid _ a' (hJid b' c hJb').1).1
      have h1 : mulS a' c = mulS (mulS a' c) a' := by
        calc mulS a' c = mulS a' (mulS c e₀) := by rw [hce]
          _ = mulS (mulS a' c) e₀ := (hmul_assoc _ _ _).symm
          _ = mulS (mulS a' c) (addS a' b') := by rw [hsum']
          _ = addS (mulS (mulS a' c) a') (mulS (mulS a' c) b') := hdist_l _ _ _
          _ = mulS (mulS a' c) a' := by rw [ha'cb', hadd_zero_r]
      have h2 : mulS c a' = mulS (mulS a' c) a' := by
        calc mulS c a' = mulS (mulS e₀ c) a' := by rw [hec]
          _ = mulS (mulS (addS a' b') c) a' := by rw [hsum']
          _ = mulS (addS (mulS a' c) (mulS b' c)) a' := by rw [hdist_r]
          _ = addS (mulS (mulS a' c) a') (mulS (mulS b' c) a') := hdist_r _ _ _
          _ = mulS (mulS a' c) a' := by rw [hb'ca', hadd_zero_r]
      exact h1.trans h2.symm
    rcases hcorner_idem a' he₀a' ha'e₀ ha'_idem ha'_cent with ha0 | hae
    · left
      have hJe₀ : J e₀ := by
        rw [← hsum', ha0, hadd_zero_l]
        exact hJb'
      intro x hIx
      exact hIJdisj x hIx (hdense J hJcl hJid hJe₀ x)
    · right
      have hIe₀ : I e₀ := by
        rw [← hae]
        exact hIa'
      intro x hJx
      exact hIJdisj x (hdense I hIcl hIid hIe₀ x) hJx
