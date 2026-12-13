import OMAStatements.S_mo_57046

namespace OMA.S_mo_57046_Proof

open OMA.S_mo_57046

/-! ## Basic helper lemmas for `IsRLinear`, `IsRingHom`, `finSum`, and `stdBasis` -/

private theorem isRLinear_map_zero {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {f : M → N} (hf : IsRLinear R f) : f 0 = 0 := by
  have h := hf.2 (0 : R) (0 : M)
  rw [zero_smul, zero_smul] at h
  exact h

private theorem isRLinear_map_neg {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {f : M → N} (hf : IsRLinear R f) (x : M) : f (-x) = -f x := by
  have h := hf.2 (-1 : R) x
  rw [neg_one_smul, neg_one_smul] at h
  exact h

private theorem isRLinear_map_sub {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {f : M → N} (hf : IsRLinear R f) (x y : M) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, hf.1, isRLinear_map_neg hf, ← sub_eq_add_neg]

private theorem isRLinear_map_nsmul {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {f : M → N} (hf : IsRLinear R f) :
    ∀ (n : ℕ) (x : M), f (n • x) = n • f x
  | 0, x => by simp [isRLinear_map_zero hf]
  | n + 1, x => by rw [succ_nsmul, succ_nsmul, hf.1, isRLinear_map_nsmul hf n x]

private theorem isRLinear_map_zsmul {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {f : M → N} (hf : IsRLinear R f) (z : ℤ) (x : M) :
    f (z • x) = z • f x := by
  cases z with
  | ofNat n =>
      rw [Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul]
      exact isRLinear_map_nsmul hf n x
  | negSucc n =>
      rw [negSucc_zsmul, negSucc_zsmul, isRLinear_map_neg hf]
      exact congrArg Neg.neg (isRLinear_map_nsmul hf (n + 1) x)

private theorem isRingHom_map_zero {B k : Type} [CommRing B] [Field k] {φ : B → k}
    (hφ : IsRingHom φ) : φ 0 = 0 := by
  have h := hφ.2.1 0 0
  rw [add_zero] at h
  exact add_left_cancel (a := φ 0) (by rw [← h, add_zero])

private def finSum {M : Type} [AddCommGroup M] : (n : ℕ) → (Fin n → M) → M
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

private theorem finSum_zero {M : Type} [AddCommGroup M] :
    ∀ (n : ℕ), finSum n (fun _ => (0 : M)) = 0
  | 0 => rfl
  | n + 1 => by simp [finSum, finSum_zero n]

private theorem finSum_add {M : Type} [AddCommGroup M] :
    ∀ (n : ℕ) (f g : Fin n → M),
      finSum n (fun i => f i + g i) = finSum n f + finSum n g
  | 0, _, _ => by simp [finSum]
  | n + 1, f, g => by
      simp only [finSum, finSum_add n]
      exact add_add_add_comm _ _ _ _

private theorem finSum_smul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] :
    ∀ (n : ℕ) (r : R) (f : Fin n → M),
      finSum n (fun i => r • f i) = r • finSum n f
  | 0, r, _ => by simp [finSum]
  | n + 1, r, f => by
      simp only [finSum, finSum_smul n, smul_add]

private theorem finSum_mul_left {R : Type} [CommRing R] :
    ∀ (n : ℕ) (c : R) (f : Fin n → R),
      finSum n (fun i => c * f i) = c * finSum n f
  | 0, _, _ => by simp [finSum]
  | n + 1, c, f => by
      simp only [finSum, finSum_mul_left n, mul_add]

private theorem finSum_map_add {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (h : M → N) (h0 : h 0 = 0) (hadd : ∀ x y, h (x + y) = h x + h y) :
    ∀ (n : ℕ) (f : Fin n → M),
      h (finSum n f) = finSum n (fun i => h (f i))
  | 0, _ => h0
  | n + 1, f => by
      simp only [finSum, hadd, finSum_map_add h h0 hadd n]

private theorem finSum_eval {R : Type} [CommRing R] {m : ℕ} :
    ∀ (n : ℕ) (f : Fin n → Fin m → R) (j : Fin m),
      finSum n f j = finSum n (fun i => f i j)
  | 0, _, _ => rfl
  | n + 1, f, j => by
      simp only [finSum, Pi.add_apply, finSum_eval n]

private def stdBasis {R : Type} [CommRing R] (n : ℕ) (i : Fin n) : Fin n → R :=
  fun j => if i = j then 1 else 0

private theorem finSum_single {M : Type} [AddCommGroup M] :
    ∀ (n : ℕ) (i₀ : Fin n) (v : M),
      finSum n (fun i => if i = i₀ then v else 0) = v
  | 0, i₀, _ => i₀.elim0
  | n + 1, i₀, v => by
      simp only [finSum]
      by_cases h : i₀ = Fin.last n
      · subst h
        have hlt : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i =>
          Fin.ne_of_lt i.isLt
        have hzero : finSum n (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = 0 := by
          have : (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = fun _ => 0 := by
            funext i; simp [hlt i]
          rw [this, finSum_zero]
        rw [hzero, zero_add, if_pos rfl]
      · have hval : i₀.val < n := by
          have h1 := i₀.isLt
          have h2 : i₀.val ≠ n := fun hv => h (Fin.ext hv)
          omega
        let j₀ : Fin n := ⟨i₀.val, hval⟩
        have hj₀ : j₀.castSucc = i₀ := Fin.ext rfl
        have hne : Fin.last n ≠ i₀ := fun heq => h heq.symm
        have hfun : (fun i : Fin n => if i.castSucc = i₀ then v else 0) =
            (fun i : Fin n => if i = j₀ then v else 0) := by
          funext i
          by_cases hi : i = j₀
          · subst hi; simp [hj₀]
          · have hne2 : i.castSucc ≠ i₀ := fun heq => hi (Fin.ext (by simpa [j₀] using congrArg Fin.val heq))
            simp [hi, hne2]
        rw [if_neg hne, add_zero, hfun, finSum_single n j₀ v]

private theorem finSum_single_symm {M : Type} [AddCommGroup M] (n : ℕ) (i₀ : Fin n) (v : M) :
    finSum n (fun i => if i₀ = i then v else 0) = v := by
  have h : (fun i : Fin n => if i₀ = i then v else 0) =
      (fun i : Fin n => if i = i₀ then v else 0) := by
    funext i
    by_cases he : i = i₀
    · subst he; simp
    · simp [he, Ne.symm he]
  rw [h, finSum_single]

private theorem finSum_stdBasis_decomp {R : Type} [CommRing R] (n : ℕ) (x : Fin n → R) :
    finSum n (fun i => x i • stdBasis n i) = x := by
  funext j
  rw [finSum_eval]
  have h : (fun i : Fin n => (x i • stdBasis n i) j) =
      (fun i : Fin n => if i = j then x j else 0) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, stdBasis]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h, finSum_single]

private theorem linear_finSum_stdBasis {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} {f : (Fin n → R) → M} (hf : IsRLinear R f) (x : Fin n → R) :
    f x = finSum n (fun i => x i • f (stdBasis n i)) := by
  conv_lhs => rw [← finSum_stdBasis_decomp n x]
  rw [finSum_map_add f (isRLinear_map_zero hf) hf.1]
  congr 1
  funext i
  exact hf.2 (x i) (stdBasis n i)

/-! ## Split / join for `Fin (a + b) → R` -/

private def splitL {R : Type} {a b : ℕ} (w : Fin (a + b) → R) : Fin a → R :=
  fun i => w (Fin.castAdd b i)

private def splitR {R : Type} {a b : ℕ} (w : Fin (a + b) → R) : Fin b → R :=
  fun j => w (Fin.natAdd a j)

private def joinV {R : Type} {a b : ℕ} (u : Fin a → R) (v : Fin b → R) : Fin (a + b) → R :=
  fun k => if h : k.val < a then u ⟨k.val, h⟩ else v ⟨k.val - a, by omega⟩

private theorem splitL_joinV {R : Type} {a b : ℕ} (u : Fin a → R) (v : Fin b → R) :
    splitL (joinV u v) = u := by
  funext i
  simp [splitL, joinV, i.isLt]

private theorem splitR_joinV {R : Type} {a b : ℕ} (u : Fin a → R) (v : Fin b → R) :
    splitR (joinV u v) = v := by
  funext j
  simp only [splitR, joinV, Fin.val_natAdd]
  have h : ¬ (a + j.val < a) := by omega
  rw [dif_neg h]
  congr 1
  apply Fin.ext
  change a + j.val - a = j.val
  omega

private theorem joinV_split {R : Type} {a b : ℕ} (w : Fin (a + b) → R) :
    joinV (splitL w) (splitR w) = w := by
  funext k
  simp only [joinV, splitL, splitR]
  split_ifs with h
  · congr 1
  · congr 1
    apply Fin.ext
    change a + (k.val - a) = k.val
    omega

private theorem joinV_add {R : Type} [CommRing R] {a b : ℕ}
    (u₁ u₂ : Fin a → R) (v₁ v₂ : Fin b → R) :
    joinV (u₁ + u₂) (v₁ + v₂) = joinV u₁ v₁ + joinV u₂ v₂ := by
  funext k
  simp only [joinV, Pi.add_apply]
  split_ifs <;> rfl

private theorem joinV_smul {R : Type} [CommRing R] {a b : ℕ}
    (r : R) (u : Fin a → R) (v : Fin b → R) :
    joinV (r • u) (r • v) = r • joinV u v := by
  funext k
  simp only [joinV, Pi.smul_apply]
  split_ifs <;> rfl

/-! ## Part 1: Trivial bundle / regular sequence (`d(B, A) ≤ 1`) -/

private theorem part1 (A : Type) [CommRing A] (f₁ f₂ : A)
    (hf1 : ∀ a, f₁ * a = 0 → a = 0)
    (hreg : ∀ a b, f₁ * a + f₂ * b = 0 → ∃ c, b = f₁ * c) :
    (∀ c, -f₂ * c = 0 ∧ f₁ * c = 0 → c = 0) ∧
    (∀ a b, f₁ * a + f₂ * b = 0 ↔ ∃ c, a = -f₂ * c ∧ b = f₁ * c) := by
  refine ⟨fun c ⟨_, hc⟩ => hf1 c hc, fun a b => ⟨fun hab => ?_, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := hreg a b hab
    refine ⟨c, ?_, rfl⟩
    have hmul : f₁ * (a + f₂ * c) = 0 := by
      calc
        f₁ * (a + f₂ * c) = f₁ * a + f₁ * (f₂ * c) := mul_add f₁ a (f₂ * c)
        _ = f₁ * a + f₂ * (f₁ * c) := by rw [← mul_assoc, mul_comm f₁ f₂, mul_assoc]
        _ = 0 := hab
    have hsum : a + f₂ * c = 0 := hf1 (a + f₂ * c) hmul
    have hneg : a = -(f₂ * c) := eq_neg_of_add_eq_zero_left hsum
    rw [hneg, neg_mul]
  · rintro ⟨c, rfl, rfl⟩
    calc
      f₁ * (-f₂ * c) + f₂ * (f₁ * c)
          = -(f₁ * (f₂ * c)) + f₁ * (f₂ * c) := by
            rw [neg_mul, mul_neg, ← mul_assoc f₂ f₁ c, mul_comm f₂ f₁, mul_assoc]
      _ = 0 := neg_add_cancel _

/-! ## Part 2: Stably trivial bundle (`d(B, A) ≤ 2` via Koszul-Tate block `T(1)`) -/

private theorem part2 (k : Type) [Field k] (hchar : ∀ n : ℕ, 1 ≤ n → (n : k) ≠ 0) :
    (∀ n (a : k), ktDiff n (ktDiff (n + 1) a) = 0) ∧
    (∀ n (a : k), 1 ≤ n →
      ktDiff (n + 1) (ktHomotopy n a) + ktHomotopy (n - 1) (ktDiff n a) = a) ∧
    (∀ a : k, ktDiff 0 a = 0 ∧ ∀ b : k, ktDiff 1 b = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n a
    simp only [ktDiff]
    by_cases hn : n % 2 = 0
    · have hn1 : ¬ (n + 1) % 2 = 0 := by omega
      simp [hn, hn1]
    · simp [hn]
  · intro n a hn
    simp only [ktDiff, ktHomotopy]
    by_cases heven : n % 2 = 0
    · have h1 : ¬ (n + 1) % 2 = 0 := by omega
      have h3 : (n - 1) % 2 = 1 := by omega
      have hdiv : (n - 1) / 2 + 1 = n / 2 := by omega
      have hpos : 1 ≤ n / 2 := by omega
      simp only [h1, h3, heven, ↓reduceIte, zero_add, hdiv]
      rw [← mul_assoc, inv_mul_cancel₀ (hchar (n / 2) hpos), one_mul]
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : n % 2 = 1 := by omega
      have h3 : ¬ (n - 1) % 2 = 1 := by omega
      have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
      have hpos : 1 ≤ n / 2 + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, add_zero, hdiv]
      rw [← mul_assoc, mul_inv_cancel₀ (hchar (n / 2 + 1) hpos), one_mul]
  · intro a
    simp [ktDiff]

/-! ## Part 3: Sharp Schanuel-Splitting Theorem -/

private theorem lift_fin_surj {M N : Type} (π : M → N) (hsurj : ∀ y, ∃ x, π x = y) :
    ∀ (k : ℕ) (targets : Fin k → N), ∃ u : Fin k → M, ∀ i, π (u i) = targets i
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0⟩
  | k + 1, targets => by
      obtain ⟨u, hu⟩ := lift_fin_surj π hsurj k (fun i => targets i.castSucc)
      obtain ⟨mLast, hmLast⟩ := hsurj (targets (Fin.last k))
      refine ⟨fun i => if h : i.val < k then u ⟨i.val, h⟩ else mLast, fun i => ?_⟩
      by_cases h : i.val < k
      · simp only [dif_pos h]
        exact hu ⟨i.val, h⟩
      · simp only [dif_neg h]
        have hi : i = Fin.last k := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        rw [hi]
        exact hmLast

private theorem part3 :
    ∀ (r : ℕ) (R P : Type) [CommRing R] [AddCommGroup P] [Module R P],
      IsProjectiveMod R P →
      ∀ (m : Fin r → ℕ), HasFreeResolution R P r m → IsStablyFree R P
  | 0, R, P, _, _, _, _, _, hres => by
      refine ⟨0, 0, fun _ _ => Fin.elim0, fun _ => 0, fun _ => Fin.elim0,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ _ _; funext i; exact i.elim0
      · intro _ _ _; funext i; exact i.elim0
      · intro _ _; exact ⟨by simp, by funext i; exact i.elim0⟩
      · intro _ _; exact ⟨by simp, by funext i; exact i.elim0⟩
      · intro p v; exact ⟨(hres p).symm, by funext i; exact i.elim0⟩
      · intro w; funext i; exact i.elim0
  | 1, R, P, _, _, _, hproj, m, hres => by
      obtain ⟨d₀, hd₀, hsurj, hinj⟩ := hres
      obtain ⟨s, hs, hds⟩ := hproj (Fin (m 0) → R) P d₀ id hd₀ hsurj ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      have hds' : ∀ p, d₀ (s p) = p := fun p => hds p
      have hsd : ∀ x : Fin (m 0) → R, s (d₀ x) = x := fun x => by
        have h0 : d₀ (s (d₀ x) - x) = 0 := by
          rw [isRLinear_map_sub hd₀, hds', sub_self]
        exact sub_eq_zero.mp (hinj _ h0)
      refine ⟨0, m 0, fun p _ => s p, d₀, fun _ => Fin.elim0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p₁ p₂ _ _; exact hs.1 p₁ p₂
      · intro r p _; exact hs.2 r p
      · intro w₁ w₂; exact ⟨hd₀.1 w₁ w₂, by funext i; exact i.elim0⟩
      · intro r w; exact ⟨hd₀.2 r w, by funext i; exact i.elim0⟩
      · intro p v; exact ⟨hds' p, by funext i; exact i.elim0⟩
      · intro w; exact hsd w
  | r + 2, R, P, _, _, _, hproj, m, hres => by
      obtain ⟨d₀, ds, hd₀, hds_lin, hsurj, hex0, hex, hlast⟩ := hres
      obtain ⟨s, hs, hds⟩ := hproj (Fin (m 0) → R) P d₀ id hd₀ hsurj ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      have hds' : ∀ p, d₀ (s p) = p := fun p => hds p
      let K := {x : Fin (m 0) → R // d₀ x = 0}
      let : AddCommGroup K :=
        { add := fun x y => ⟨x.val + y.val, by rw [hd₀.1, x.property, y.property, add_zero]⟩
          zero := ⟨0, isRLinear_map_zero hd₀⟩
          neg := fun x => ⟨-x.val, by rw [isRLinear_map_neg hd₀, x.property, neg_zero]⟩
          sub := fun x y => ⟨x.val - y.val, by rw [isRLinear_map_sub hd₀, x.property, y.property, sub_zero]⟩
          nsmul := fun n x => ⟨n • x.val, by rw [isRLinear_map_nsmul hd₀, x.property, nsmul_zero]⟩
          zsmul := fun z x => ⟨z • x.val, by rw [isRLinear_map_zsmul hd₀, x.property, zsmul_zero]⟩
          add_assoc := fun a b c => Subtype.ext (add_assoc a.val b.val c.val)
          zero_add := fun a => Subtype.ext (zero_add a.val)
          add_zero := fun a => Subtype.ext (add_zero a.val)
          neg_add_cancel := fun a => Subtype.ext (neg_add_cancel a.val)
          add_comm := fun a b => Subtype.ext (add_comm a.val b.val)
          sub_eq_add_neg := fun a b => Subtype.ext (sub_eq_add_neg a.val b.val)
          nsmul_zero := fun a => Subtype.ext (zero_nsmul a.val)
          nsmul_succ := fun n a => Subtype.ext (succ_nsmul a.val n)
          zsmul_zero' := fun a => Subtype.ext (zero_zsmul a.val)
          zsmul_succ' := fun n a => Subtype.ext (by
            change (Int.ofNat n.succ) • a.val = (Int.ofNat n) • a.val + a.val
            rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul, succ_nsmul])
          zsmul_neg' := fun n a => Subtype.ext (by
            change Int.negSucc n • a.val = -(Int.ofNat n.succ • a.val)
            rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul]) }
      let : Module R K :=
        { smul := fun r x => ⟨r • x.val, by rw [hd₀.2, x.property, smul_zero]⟩
          one_smul := fun x => Subtype.ext (one_smul R x.val)
          mul_smul := fun r s x => Subtype.ext (mul_smul r s x.val)
          smul_zero := fun r => Subtype.ext (smul_zero r)
          smul_add := fun r x y => Subtype.ext (smul_add r x.val y.val)
          add_smul := fun r s x => Subtype.ext (add_smul r s x.val)
          zero_smul := fun x => Subtype.ext (zero_smul R x.val) }
      let projK : (Fin (m 0) → R) → K := fun x =>
        ⟨x - s (d₀ x), by rw [isRLinear_map_sub hd₀, hds', sub_self]⟩
      have hprojK_add : ∀ x y, projK (x + y) = projK x + projK y := fun x y => by
        apply Subtype.ext
        change (x + y) - s (d₀ (x + y)) = (x - s (d₀ x)) + (y - s (d₀ y))
        rw [hd₀.1, hs.1, sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg]
        exact add_add_add_comm x y (-s (d₀ x)) (-s (d₀ y))
      have hprojK_smul : ∀ (c : R) x, projK (c • x) = c • projK x := fun c x => by
        apply Subtype.ext
        change c • x - s (d₀ (c • x)) = c • (x - s (d₀ x))
        rw [hd₀.2, hs.2, smul_sub]
      have hprojK_id : ∀ k : K, projK k.val = k := fun k => by
        apply Subtype.ext
        change k.val - s (d₀ k.val) = k.val
        rw [k.property, isRLinear_map_zero hs, sub_zero]
      have hprojK_s : ∀ p : P, projK (s p) = 0 := fun p => by
        apply Subtype.ext
        change s p - s (d₀ (s p)) = 0
        rw [hds', sub_self]
      have hK_proj : IsProjectiveMod R K := by
        intro M N _ _ _ _ π f hπ hπsurj hf
        obtain ⟨u, hu⟩ := lift_fin_surj π hπsurj (m 0) (fun i => f (projK (stdBasis (m 0) i)))
        refine ⟨fun k => finSum (m 0) (fun i => k.val i • u i), ⟨?_, ?_⟩, ?_⟩
        · intro k₁ k₂
          dsimp only
          have h1 : (fun i : Fin (m 0) => (k₁ + k₂).val i • u i) =
              fun i => k₁.val i • u i + k₂.val i • u i := by
            funext i
            change (k₁.val i + k₂.val i) • u i = _
            rw [add_smul]
          rw [h1, finSum_add]
        · intro c k
          dsimp only
          have h1 : (fun i : Fin (m 0) => (c • k).val i • u i) =
              fun i => c • (k.val i • u i) := by
            funext i
            change (c * k.val i) • u i = _
            rw [mul_smul]
          rw [h1, finSum_smul]
        · intro k
          dsimp only
          rw [finSum_map_add π (isRLinear_map_zero hπ) hπ.1]
          have h1 : (fun i : Fin (m 0) => π (k.val i • u i)) =
              fun i => k.val i • f (projK (stdBasis (m 0) i)) := by
            funext i
            rw [hπ.2, hu i]
          rw [h1]
          have hfp : IsRLinear R (fun x : Fin (m 0) → R => f (projK x)) :=
            ⟨fun x y => by dsimp only; rw [hprojK_add, hf.1], fun c x => by dsimp only; rw [hprojK_smul, hf.2]⟩
          rw [← linear_finSum_stdBasis hfp k.val, hprojK_id k]
      have hK_res : HasFreeResolution R K (r + 1) (fun i => m i.succ) := by
        cases r with
        | zero =>
            let ds0K : (Fin (m (Fin.succ 0)) → R) → K := fun y =>
              ⟨ds 0 y, (hex0 (ds 0 y)).mpr ⟨y, rfl⟩⟩
            refine ⟨ds0K, ⟨fun x y => Subtype.ext ((hds_lin 0).1 x y),
              fun c x => Subtype.ext ((hds_lin 0).2 c x)⟩, ?_, ?_⟩
            · intro k
              obtain ⟨y, hy⟩ := (hex0 k.val).mp k.property
              exact ⟨y, Subtype.ext hy⟩
            · intro y hy
              exact hlast y (congrArg Subtype.val hy)
        | succ r' =>
            let ds0K : (Fin (m (Fin.succ 0)) → R) → K := fun y =>
              ⟨ds 0 y, (hex0 (ds 0 y)).mpr ⟨y, rfl⟩⟩
            refine ⟨ds0K, fun i => ds i.succ,
              ⟨fun x y => Subtype.ext ((hds_lin 0).1 x y),
               fun c x => Subtype.ext ((hds_lin 0).2 c x)⟩,
              fun i => hds_lin i.succ, ?_, ?_, ?_, ?_⟩
            · intro k
              obtain ⟨y, hy⟩ := (hex0 k.val).mp k.property
              exact ⟨y, Subtype.ext hy⟩
            · intro x
              constructor
              · intro hx
                exact (hex 0 x).mp (congrArg Subtype.val hx)
              · rintro ⟨y, rfl⟩
                exact Subtype.ext ((hex 0 (ds (Fin.succ 0) y)).mpr ⟨y, rfl⟩)
            · intro i x
              exact hex i.succ x
            · intro x hx
              exact hlast x hx
      obtain ⟨a, b, fK, gK, gKF, hfK_add, hfK_smul, hgK_add, hgK_smul, hgfK, hfgK⟩ :=
        part3 (r + 1) R K hK_proj (fun i => m i.succ) hK_res
      refine ⟨b, m 0 + a,
        fun p v => joinV (s p + (gK v).val) (gKF v),
        fun w => d₀ (splitL w),
        fun w => fK (projK (splitL w)) (splitR w),
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p₁ p₂ v₁ v₂
        dsimp only
        have hg := hgK_add v₁ v₂
        rw [hs.1, hg.1, hg.2]
        have hsum : s p₁ + s p₂ + (gK v₁ + gK v₂).val =
            (s p₁ + (gK v₁).val) + (s p₂ + (gK v₂).val) :=
          add_add_add_comm (s p₁) (s p₂) (gK v₁).val (gK v₂).val
        rw [hsum, joinV_add]
      · intro c p v
        dsimp only
        have hg := hgK_smul c v
        rw [hs.2, hg.1, hg.2]
        have hsm : c • s p + (c • gK v).val = c • (s p + (gK v).val) := by
          change c • s p + c • (gK v).val = _
          rw [smul_add]
        rw [hsm, joinV_smul]
      · intro w₁ w₂
        dsimp only
        refine ⟨hd₀.1 (splitL w₁) (splitL w₂), ?_⟩
        change fK (projK (splitL w₁ + splitL w₂)) (splitR w₁ + splitR w₂) = _
        rw [hprojK_add, hfK_add]
      · intro c w
        dsimp only
        refine ⟨hd₀.2 c (splitL w), ?_⟩
        change fK (projK (c • splitL w)) (c • splitR w) = _
        rw [hprojK_smul, hfK_smul]
      · intro p v
        dsimp only
        rw [splitL_joinV, splitR_joinV]
        refine ⟨?_, ?_⟩
        · rw [hd₀.1, hds', (gK v).property, add_zero]
        · rw [hprojK_add, hprojK_s, hprojK_id, zero_add, hfgK]
      · intro w
        dsimp only
        have hgf := hgfK (projK (splitL w)) (splitR w)
        rw [hgf.1, hgf.2]
        have hcancel : s (d₀ (splitL w)) + (projK (splitL w)).val = splitL w := by
          change s (d₀ (splitL w)) + (splitL w - s (d₀ (splitL w))) = splitL w
          rw [add_sub_cancel]
        rw [hcancel, joinV_split]

/-! ## Part 4: Pure constructive non-stably-free obstruction (`d(S, M) = ∞`) -/

private theorem by_cases_false {P : Prop} (h1 : P → False) (h2 : ¬ P → False) : False :=
  h2 h1

private theorem finite_eq_zero_or_ne_zero {k : Type} [Field k] :
    ∀ (n : ℕ) (v : Fin n → k),
      ((∀ i, v i = 0) → False) → ((∃ i, v i ≠ 0) → False) → False
  | 0, _, hAll, _ => hAll (fun i => i.elim0)
  | n + 1, v, hAll, hEx =>
      by_cases_false (P := v (Fin.last n) = 0)
        (fun hlast =>
          finite_eq_zero_or_ne_zero n (fun i => v i.castSucc)
            (fun hprev => hAll (fun i => by
              by_cases hi : i.val < n
              · exact hprev ⟨i.val, hi⟩
              · have heq : i = Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
                rw [heq]; exact hlast))
            (fun ⟨i, hi⟩ => hEx ⟨i.castSucc, hi⟩))
        (fun hne => hEx ⟨Fin.last n, hne⟩)

private def skipInsert {k : Type} [Field k] {n : ℕ} (p : Fin (n + 1)) (u : Fin n → k) :
    Fin (n + 1) → k :=
  fun i =>
    if h1 : i.val < p.val then u ⟨i.val, by omega⟩
    else if h2 : i.val = p.val then 0
    else u ⟨i.val - 1, by omega⟩

private theorem skipInsert_add {k : Type} [Field k] {n : ℕ} (p : Fin (n + 1))
    (u v : Fin n → k) : skipInsert p (u + v) = skipInsert p u + skipInsert p v := by
  funext i
  simp only [skipInsert, Pi.add_apply]
  split_ifs <;> simp

private theorem skipInsert_smul {k : Type} [Field k] {n : ℕ} (p : Fin (n + 1))
    (c : k) (u : Fin n → k) : skipInsert p (c • u) = c • skipInsert p u := by
  funext i
  simp only [skipInsert, Pi.smul_apply]
  split_ifs <;> simp

private theorem skipInsert_eq_zero {k : Type} [Field k] {n : ℕ} (p : Fin (n + 1)) (u : Fin n → k)
    (h : ∀ i : Fin (n + 1), i ≠ p → skipInsert p u i = 0) : u = 0 := by
  funext j
  by_cases hj : j.val < p.val
  · have hne : (⟨j.val, by omega⟩ : Fin (n + 1)) ≠ p :=
      fun heq => by have := congrArg Fin.val heq; dsimp at this; omega
    have h0 := h ⟨j.val, by omega⟩ hne
    simp only [skipInsert, dif_pos hj] at h0
    exact h0
  · have hne : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ≠ p :=
      fun heq => by have := congrArg Fin.val heq; dsimp at this; omega
    have h0 := h ⟨j.val + 1, by omega⟩ hne
    have h1 : ¬ (j.val + 1 < p.val) := by omega
    have h2 : ¬ (j.val + 1 = p.val) := by omega
    simp only [skipInsert, dif_neg h1, dif_neg h2] at h0
    exact h0

private theorem no_linear_inj_succ {k : Type} [Field k] :
    ∀ (m : ℕ) (L : (Fin (m + 1) → k) → (Fin m → k)),
      IsRLinear k L → (∀ u, L u = 0 → u = 0) → False
  | 0, L, _, hinj => by
      have h0 : L (fun _ => (1 : k)) = 0 := by funext i; exact i.elim0
      have h1 := congrFun (hinj _ h0) 0
      exact one_ne_zero h1
  | m + 1, L, hL, hinj =>
      finite_eq_zero_or_ne_zero (m + 2)
        (fun i => L (stdBasis (m + 2) i) (Fin.last m))
        (fun hall => by
          have hlast_zero : ∀ w : Fin (m + 2) → k, L w (Fin.last m) = 0 := fun w => by
            rw [linear_finSum_stdBasis hL w, finSum_eval]
            have hfun : (fun i : Fin (m + 2) => (w i • L (stdBasis (m + 2) i)) (Fin.last m)) =
                fun _ => 0 := by
              funext i
              simp [Pi.smul_apply, hall i]
            rw [hfun, finSum_zero]
          let ext : (Fin (m + 1) → k) → (Fin (m + 2) → k) := skipInsert (Fin.last (m + 1))
          let L' : (Fin (m + 1) → k) → (Fin m → k) := fun u j => L (ext u) j.castSucc
          refine no_linear_inj_succ m L' ⟨?_, ?_⟩ ?_
          · intro u v; funext j
            simp only [L', ext, skipInsert_add, hL.1, Pi.add_apply]
          · intro c u; funext j
            simp only [L', ext, skipInsert_smul, hL.2, Pi.smul_apply]
          · intro u hu
            have hL0 : L (ext u) = 0 := by
              funext j
              by_cases hj : j.val < m
              · exact congrFun hu ⟨j.val, hj⟩
              · have heq : j = Fin.last m := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
                rw [heq]
                exact hlast_zero (ext u)
            have hext0 : ext u = 0 := hinj (ext u) hL0
            exact skipInsert_eq_zero (Fin.last (m + 1)) u (fun i _ => congrFun hext0 i))
        (fun ⟨p, hp⟩ => by
          let c : k := L (stdBasis (m + 2) p) (Fin.last m)
          let elim : (Fin (m + 1) → k) → (Fin (m + 2) → k) := fun u =>
            skipInsert p u - (c⁻¹ * L (skipInsert p u) (Fin.last m)) • stdBasis (m + 2) p
          have helim_add : ∀ u v, elim (u + v) = elim u + elim v := fun u v => by
            simp only [elim, skipInsert_add, hL.1, Pi.add_apply, mul_add, add_smul,
              sub_eq_add_neg, neg_add]
            exact add_add_add_comm _ _ _ _
          have helim_smul : ∀ (a : k) u, elim (a • u) = a • elim u := fun a u => by
            simp only [elim, skipInsert_smul, hL.2, Pi.smul_apply, smul_eq_mul, smul_sub,
              ← mul_smul]
            congr 2
            rw [mul_left_comm]
          have helim_last : ∀ u, L (elim u) (Fin.last m) = 0 := fun u => by
            simp only [elim]
            rw [isRLinear_map_sub hL, hL.2]
            change L (skipInsert p u) (Fin.last m) -
              (c⁻¹ * L (skipInsert p u) (Fin.last m)) * c = 0
            have hmul : (c⁻¹ * L (skipInsert p u) (Fin.last m)) * c =
                L (skipInsert p u) (Fin.last m) := by
              rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hp, mul_one]
            rw [hmul, sub_self]
          let L' : (Fin (m + 1) → k) → (Fin m → k) := fun u j => L (elim u) j.castSucc
          refine no_linear_inj_succ m L' ⟨?_, ?_⟩ ?_
          · intro u v; funext j
            simp only [L', helim_add, hL.1, Pi.add_apply]
          · intro a u; funext j
            simp only [L', helim_smul, hL.2, Pi.smul_apply]
          · intro u hu
            have hL0 : L (elim u) = 0 := by
              funext j
              by_cases hj : j.val < m
              · exact congrFun hu ⟨j.val, hj⟩
              · have heq : j = Fin.last m := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
                rw [heq]
                exact helim_last u
            have helim0 : elim u = 0 := hinj (elim u) hL0
            refine skipInsert_eq_zero p u (fun i hi => ?_)
            have hcoord := congrFun helim0 i
            simp only [elim, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis,
              if_neg (Ne.symm hi), mul_zero, sub_zero] at hcoord
            exact hcoord)

private theorem part4 (B k P : Type) [CommRing B] [Field k] [AddCommGroup P] [Module B P]
    (e : B) (φ₁ φ₂ : B → k) (ι : P → B) (π : B → P)
    (hφ₁ : IsRingHom φ₁) (hφ₂ : IsRingHom φ₂) (he₁ : φ₁ e = 1) (he₂ : φ₂ e = 0)
    (hι : IsRLinear B ι) (hπ : IsRLinear B π)
    (hπι : ∀ p, π (ι p) = p) (hιπ : ∀ b, ι (π b) = e * b) :
    IsProjectiveMod B P ∧
    ¬ IsStablyFree B P ∧
    ∀ (r : ℕ) (m : Fin r → ℕ), ¬ HasFreeResolution B P r m := by
  have hproj : IsProjectiveMod B P := by
    intro M N _ _ _ _ q f hq hqsurj hf
    obtain ⟨m₀, hm₀⟩ := hqsurj (f (π 1))
    refine ⟨fun p => ι p • m₀, ⟨?_, ?_⟩, ?_⟩
    · intro p₁ p₂; dsimp only; rw [hι.1, add_smul]
    · intro r p; dsimp only; rw [hι.2, smul_eq_mul, mul_smul]
    · intro p
      dsimp only
      rw [hq.2, hm₀, ← hf.2, ← hπ.2, smul_eq_mul, mul_one, hπι p]
  have hnotSF : ¬ IsStablyFree B P := by
    rintro ⟨m, n, f, gP, gF, hf_add, hf_smul, hg_add, hg_smul, hgf, hfg⟩
    have hf0_lin : IsRLinear B (fun v => f 0 v) :=
      ⟨fun v₁ v₂ => by dsimp only; have h := hf_add 0 0 v₁ v₂; rwa [add_zero] at h,
       fun r v => by dsimp only; have h := hf_smul r 0 v; rwa [smul_zero] at h⟩
    have hgP_lin : IsRLinear B gP := ⟨fun w₁ w₂ => (hg_add w₁ w₂).1, fun r w => (hg_smul r w).1⟩
    have hgF_lin : IsRLinear B gF := ⟨fun w₁ w₂ => (hg_add w₁ w₂).2, fun r w => (hg_smul r w).2⟩
    have hιgP_lin : IsRLinear B (fun w => ι (gP w)) :=
      ⟨fun w₁ w₂ => by dsimp only; rw [hgP_lin.1, hι.1],
       fun r w => by dsimp only; rw [hgP_lin.2, hι.2]⟩
    -- Base change along φ₁: k^(m+1) → k^n with left inverse G₁
    let F₁ : (Fin (m + 1) → k) → (Fin n → k) := fun u j =>
      u (Fin.last m) * φ₁ (f (π 1) 0 j) +
      finSum m (fun i => u i.castSucc * φ₁ (f 0 (stdBasis m i) j))
    let G₁ : (Fin n → k) → (Fin (m + 1) → k) := fun w i =>
      if h : i.val < m then
        finSum n (fun j => w j * φ₁ (gF (stdBasis n j) ⟨i.val, h⟩))
      else
        finSum n (fun j => w j * φ₁ (ι (gP (stdBasis n j))))
    have hF₁_lin : IsRLinear k F₁ := by
      refine ⟨fun u v => ?_, fun c u => ?_⟩
      · funext j
        simp only [F₁, Pi.add_apply, add_mul]
        rw [finSum_add]
        exact add_add_add_comm _ _ _ _
      · funext j
        simp only [F₁, Pi.smul_apply, smul_eq_mul, mul_add]
        congr 1
        · rw [mul_assoc]
        · rw [← finSum_mul_left]
          congr 1; funext i; rw [mul_assoc]
    have hG₁_lin : IsRLinear k G₁ := by
      refine ⟨fun w₁ w₂ => ?_, fun c w => ?_⟩
      · funext i
        simp only [G₁, Pi.add_apply]
        split_ifs
        · simp only [add_mul]; rw [finSum_add]
        · simp only [add_mul]; rw [finSum_add]
      · funext i
        simp only [G₁, Pi.smul_apply, smul_eq_mul]
        split_ifs
        · rw [← finSum_mul_left]; congr 1; funext j; rw [mul_assoc]
        · rw [← finSum_mul_left]; congr 1; funext j; rw [mul_assoc]
    have hG₁F₁ : ∀ u, G₁ (F₁ u) = u := by
      intro u
      have hcomp : IsRLinear k (fun x => G₁ (F₁ x)) :=
        ⟨fun x y => by dsimp only; rw [hF₁_lin.1, hG₁_lin.1],
         fun c x => by dsimp only; rw [hF₁_lin.2, hG₁_lin.2]⟩
      rw [linear_finSum_stdBasis hcomp u]
      have hbasis : ∀ a : Fin (m + 1), G₁ (F₁ (stdBasis (m + 1) a)) = stdBasis (m + 1) a := by
        intro a
        by_cases ha : a.val < m
        · let i₀ : Fin m := ⟨a.val, ha⟩
          have ha_eq : i₀.castSucc = a := Fin.ext rfl
          have hF1_eq : F₁ (stdBasis (m + 1) a) = fun j => φ₁ (f 0 (stdBasis m i₀) j) := by
            funext j
            simp only [F₁, stdBasis]
            have hne : a ≠ Fin.last m := fun heq => by
              have := congrArg Fin.val heq; simp only [Fin.val_last] at this; omega
            rw [if_neg hne, zero_mul, zero_add]
            have hfun : (fun i : Fin m => (if a = i.castSucc then (1 : k) else 0) *
                φ₁ (f 0 (stdBasis m i) j)) =
                fun i => if i = i₀ then φ₁ (f 0 (stdBasis m i₀) j) else 0 := by
              funext i
              by_cases hi : i = i₀
              · subst hi; rw [if_pos ha_eq.symm, if_pos rfl, one_mul]
              · have hne2 : a ≠ i.castSucc := fun heq =>
                  hi (Fin.ext (by simpa [i₀] using (congrArg Fin.val heq).symm))
                rw [if_neg hne2, if_neg hi, zero_mul]
            rw [hfun, finSum_single]
          rw [hF1_eq]
          funext l
          dsimp only [G₁, stdBasis]
          by_cases hl : l.val < m
          · rw [dif_pos hl]
            let l₀ : Fin m := ⟨l.val, hl⟩
            have hlin_gF : gF (f 0 (stdBasis m i₀)) l₀ =
                finSum n (fun j => f 0 (stdBasis m i₀) j * gF (stdBasis n j) l₀) := by
              rw [linear_finSum_stdBasis hgF_lin (f 0 (stdBasis m i₀)), finSum_eval]
              rfl
            have hphi := congrArg φ₁ hlin_gF
            rw [finSum_map_add φ₁ (isRingHom_map_zero hφ₁) hφ₁.2.1] at hphi
            have hmul : (fun j : Fin n => φ₁ (f 0 (stdBasis m i₀) j * gF (stdBasis n j) l₀)) =
                fun j => φ₁ (f 0 (stdBasis m i₀) j) * φ₁ (gF (stdBasis n j) l₀) := by
              funext j; exact hφ₁.2.2 _ _
            rw [hmul] at hphi
            rw [← hphi, (hgf 0 (stdBasis m i₀)).2]
            dsimp only [stdBasis]
            by_cases hli : a = l
            · subst hli
              have : i₀ = l₀ := Fin.ext rfl
              rw [if_pos this, if_pos rfl, hφ₁.1]
            · have : i₀ ≠ l₀ := fun heq => hli (Fin.ext (by simpa [i₀, l₀] using congrArg Fin.val heq))
              rw [if_neg this, if_neg hli, isRingHom_map_zero hφ₁]
          · rw [dif_neg hl]
            have hne : a ≠ l := fun heq => by have := congrArg Fin.val heq; omega
            rw [if_neg hne]
            have hlin_gP : ι (gP (f 0 (stdBasis m i₀))) =
                finSum n (fun j => f 0 (stdBasis m i₀) j * ι (gP (stdBasis n j))) := by
              rw [linear_finSum_stdBasis hιgP_lin (f 0 (stdBasis m i₀))]
              rfl
            have hphi := congrArg φ₁ hlin_gP
            rw [finSum_map_add φ₁ (isRingHom_map_zero hφ₁) hφ₁.2.1] at hphi
            have hmul : (fun j : Fin n => φ₁ (f 0 (stdBasis m i₀) j * ι (gP (stdBasis n j)))) =
                fun j => φ₁ (f 0 (stdBasis m i₀) j) * φ₁ (ι (gP (stdBasis n j))) := by
              funext j; exact hφ₁.2.2 _ _
            rw [hmul] at hphi
            rw [← hphi, (hgf 0 (stdBasis m i₀)).1, isRLinear_map_zero hι, isRingHom_map_zero hφ₁]
        · have ha_last : a = Fin.last m := Fin.ext (by have := a.isLt; simp only [Fin.val_last]; omega)
          subst ha_last
          have hF1_eq : F₁ (stdBasis (m + 1) (Fin.last m)) = fun j => φ₁ (f (π 1) 0 j) := by
            funext j
            dsimp only [F₁, stdBasis]
            rw [if_pos rfl, one_mul]
            have hfun : (fun i : Fin m => (if Fin.last m = i.castSucc then (1 : k) else 0) *
                φ₁ (f 0 (stdBasis m i) j)) = fun _ => 0 := by
              funext i
              have hne : Fin.last m ≠ i.castSucc := (Fin.ne_of_lt i.isLt).symm
              rw [if_neg hne, zero_mul]
            rw [hfun, finSum_zero, add_zero]
          rw [hF1_eq]
          funext l
          dsimp only [G₁, stdBasis]
          by_cases hl : l.val < m
          · rw [dif_pos hl]
            have hne : Fin.last m ≠ l := fun heq => by
              have := congrArg Fin.val heq; simp only [Fin.val_last] at this; omega
            rw [if_neg hne]
            let l₀ : Fin m := ⟨l.val, hl⟩
            have hlin_gF : gF (f (π 1) 0) l₀ =
                finSum n (fun j => f (π 1) 0 j * gF (stdBasis n j) l₀) := by
              rw [linear_finSum_stdBasis hgF_lin (f (π 1) 0), finSum_eval]
              rfl
            have hphi := congrArg φ₁ hlin_gF
            rw [finSum_map_add φ₁ (isRingHom_map_zero hφ₁) hφ₁.2.1] at hphi
            have hmul : (fun j : Fin n => φ₁ (f (π 1) 0 j * gF (stdBasis n j) l₀)) =
                fun j => φ₁ (f (π 1) 0 j) * φ₁ (gF (stdBasis n j) l₀) := by
              funext j; exact hφ₁.2.2 _ _
            rw [hmul] at hphi
            rw [← hphi, (hgf (π 1) 0).2]
            exact isRingHom_map_zero hφ₁
          · rw [dif_neg hl]
            have hl_eq : Fin.last m = l := Fin.ext (by have := l.isLt; simp only [Fin.val_last]; omega)
            rw [if_pos hl_eq]
            have hlin_gP : ι (gP (f (π 1) 0)) =
                finSum n (fun j => f (π 1) 0 j * ι (gP (stdBasis n j))) := by
              rw [linear_finSum_stdBasis hιgP_lin (f (π 1) 0)]
              rfl
            have hphi := congrArg φ₁ hlin_gP
            rw [finSum_map_add φ₁ (isRingHom_map_zero hφ₁) hφ₁.2.1] at hphi
            have hmul : (fun j : Fin n => φ₁ (f (π 1) 0 j * ι (gP (stdBasis n j)))) =
                fun j => φ₁ (f (π 1) 0 j) * φ₁ (ι (gP (stdBasis n j))) := by
              funext j; exact hφ₁.2.2 _ _
            rw [hmul] at hphi
            rw [← hphi, (hgf (π 1) 0).1, hιπ 1, mul_one, he₁]
      have hrew : (fun i : Fin (m + 1) => u i • G₁ (F₁ (stdBasis (m + 1) i))) =
          fun i => u i • stdBasis (m + 1) i := by
        funext i; rw [hbasis i]
      rw [hrew, finSum_stdBasis_decomp]
    -- Base change along φ₂: k^n → k^m with left inverse F₂
    let F₂ : (Fin m → k) → (Fin n → k) := fun v j =>
      finSum m (fun i => v i * φ₂ (f 0 (stdBasis m i) j))
    let G₂ : (Fin n → k) → (Fin m → k) := fun w i =>
      finSum n (fun j => w j * φ₂ (gF (stdBasis n j) i))
    have hF₂_lin : IsRLinear k F₂ := by
      refine ⟨fun u v => ?_, fun c u => ?_⟩
      · funext j; dsimp only [F₂, Pi.add_apply]; simp only [add_mul]; rw [finSum_add]
      · funext j
        dsimp only [F₂, Pi.smul_apply]
        simp only [smul_eq_mul]
        rw [← finSum_mul_left]; congr 1; funext i; rw [mul_assoc]
    have hG₂_lin : IsRLinear k G₂ := by
      refine ⟨fun w₁ w₂ => ?_, fun c w => ?_⟩
      · funext i; dsimp only [G₂, Pi.add_apply]; simp only [add_mul]; rw [finSum_add]
      · funext i
        dsimp only [G₂, Pi.smul_apply]
        simp only [smul_eq_mul]
        rw [← finSum_mul_left]; congr 1; funext j; rw [mul_assoc]
    have hF₂G₂ : ∀ w, F₂ (G₂ w) = w := by
      intro w
      have hcomp : IsRLinear k (fun x => F₂ (G₂ x)) :=
        ⟨fun x y => by dsimp only; rw [hG₂_lin.1, hF₂_lin.1],
         fun c x => by dsimp only; rw [hG₂_lin.2, hF₂_lin.2]⟩
      rw [linear_finSum_stdBasis hcomp w]
      have hbasis : ∀ j₀ : Fin n, F₂ (G₂ (stdBasis n j₀)) = stdBasis n j₀ := by
        intro j₀
        have hG2_eq : G₂ (stdBasis n j₀) = fun i => φ₂ (gF (stdBasis n j₀) i) := by
          funext i
          dsimp only [G₂, stdBasis]
          have hfun : (fun j : Fin n => (if j₀ = j then (1 : k) else 0) *
              φ₂ (gF (stdBasis n j) i)) =
              fun j => if j₀ = j then φ₂ (gF (stdBasis n j₀) i) else 0 := by
            funext j
            by_cases hj : j₀ = j
            · subst hj; rw [if_pos rfl, if_pos rfl, one_mul]
            · rw [if_neg hj, if_neg hj, zero_mul]
          rw [hfun, finSum_single_symm]
        rw [hG2_eq]
        funext j
        have hsplit : stdBasis n j₀ = f (gP (stdBasis n j₀)) 0 + f 0 (gF (stdBasis n j₀)) := by
          have h1 := hf_add (gP (stdBasis n j₀)) 0 0 (gF (stdBasis n j₀))
          rw [add_zero, zero_add, hfg] at h1
          exact h1
        have hP_vanish : φ₂ (f (gP (stdBasis n j₀)) 0 j) = 0 := by
          have hp_eq : gP (stdBasis n j₀) = (e * ι (gP (stdBasis n j₀))) • π 1 := by
            rw [← hπ.2, smul_eq_mul, mul_one, ← hιπ (ι (gP (stdBasis n j₀))), hπι, hπι]
          have hf_eq : f (gP (stdBasis n j₀)) 0 =
              (e * ι (gP (stdBasis n j₀))) • f (π 1) 0 := by
            have h := hf_smul (e * ι (gP (stdBasis n j₀))) (π 1) 0
            rw [smul_zero, ← hp_eq] at h
            exact h
          rw [hf_eq]
          change φ₂ ((e * ι (gP (stdBasis n j₀))) * f (π 1) 0 j) = 0
          rw [hφ₂.2.2, hφ₂.2.2, he₂, zero_mul, zero_mul]
        have hlin_f0 : f 0 (gF (stdBasis n j₀)) j =
            finSum m (fun i => gF (stdBasis n j₀) i * f 0 (stdBasis m i) j) := by
          rw [linear_finSum_stdBasis hf0_lin (gF (stdBasis n j₀)), finSum_eval]
          rfl
        have hphi_split := congrArg (fun v : Fin n → B => φ₂ (v j)) hsplit
        simp only [Pi.add_apply] at hphi_split
        rw [hφ₂.2.1, hP_vanish, zero_add, hlin_f0,
          finSum_map_add φ₂ (isRingHom_map_zero hφ₂) hφ₂.2.1] at hphi_split
        have hmul : (fun i : Fin m => φ₂ (gF (stdBasis n j₀) i * f 0 (stdBasis m i) j)) =
            fun i => φ₂ (gF (stdBasis n j₀) i) * φ₂ (f 0 (stdBasis m i) j) := by
          funext i; exact hφ₂.2.2 _ _
        rw [hmul] at hphi_split
        change finSum m (fun i => φ₂ (gF (stdBasis n j₀) i) * φ₂ (f 0 (stdBasis m i) j)) =
          stdBasis n j₀ j
        rw [← hphi_split]
        dsimp only [stdBasis]
        by_cases hj : j₀ = j
        · rw [if_pos hj, if_pos hj, hφ₂.1]
        · rw [if_neg hj, if_neg hj, isRingHom_map_zero hφ₂]
      have hrew : (fun j : Fin n => w j • F₂ (G₂ (stdBasis n j))) =
          fun j => w j • stdBasis n j := by
        funext j; rw [hbasis j]
      rw [hrew, finSum_stdBasis_decomp]
    -- Compose G₂ ∘ F₁ : k^(m+1) → k^m
    refine no_linear_inj_succ m (fun u => G₂ (F₁ u))
      ⟨fun u v => by dsimp only; rw [hF₁_lin.1, hG₂_lin.1],
       fun c u => by dsimp only; rw [hF₁_lin.2, hG₂_lin.2]⟩ ?_
    intro u hu
    have hF10 : F₁ u = 0 := by
      rw [← hF₂G₂ (F₁ u), hu, isRLinear_map_zero hF₂_lin]
    rw [← hG₁F₁ u, hF10, isRLinear_map_zero hG₁_lin]
  exact ⟨hproj, hnotSF, fun r m hres => hnotSF (part3 r B P hproj m hres)⟩

end OMA.S_mo_57046_Proof

theorem OMA.solution : type_of% @OMA.S_mo_57046.main :=
  ⟨OMA.S_mo_57046_Proof.part1,
   OMA.S_mo_57046_Proof.part2,
   fun R P _ _ _ hproj r m hres => OMA.S_mo_57046_Proof.part3 r R P hproj m hres,
   OMA.S_mo_57046_Proof.part4⟩
