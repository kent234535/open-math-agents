import OMAStatements.S_mo_337122

namespace OMA.S_mo_337122

/-! ### Section 1: Prefix-XOR Homeomorphisms, Bit-Lists, and Pairing -/

private theorem bool_xor_comm (b c : Bool) : xor b c = xor c b := by
  cases b <;> cases c <;> rfl

private theorem bool_xor_self_left (b c : Bool) : xor b (xor b c) = c := by
  cases b <;> cases c <;> rfl

private theorem bool_xor_false (b : Bool) : xor b false = b := by
  cases b <;> rfl

private theorem bool_xor_true_ne (b : Bool) : xor b true ≠ b := by
  cases b <;> decide

private def xorShift (p : List Bool) (x : Cantor) : Cantor :=
  fun i => if h : i < p.length then xor (x i) p[i] else x i

private theorem tailEquiv_xorShift (p : List Bool) (x : Cantor) :
    TailEquiv (xorShift p x) x := by
  refine ⟨p.length, fun n hn => ?_⟩
  unfold xorShift
  have hnot : ¬ n < p.length := Nat.not_lt.mpr hn
  simp only [dif_neg hnot]

private def xorList : List Bool → List Bool → List Bool
  | [], s => s
  | b :: p, [] => b :: p
  | b :: p, c :: s => xor b c :: xorList p s

private theorem xorList_length_ge (p s : List Bool) (hlen : p.length ≤ s.length) :
    (xorList p s).length = s.length := by
  induction p generalizing s with
  | nil => rfl
  | cons b p ih =>
    cases s with
    | nil => exact False.elim (Nat.not_succ_le_zero p.length hlen)
    | cons c s =>
      simp only [xorList, List.length_cons]
      exact congrArg Nat.succ (ih s (Nat.le_of_succ_le_succ hlen))

private theorem getElem_xorList_ge (p s : List Bool) (hlen : p.length ≤ s.length)
    (i : Nat) (hi : i < (xorList p s).length) (his : i < s.length) :
    (xorList p s)[i] = if hp : i < p.length then xor p[i] s[i] else s[i] := by
  induction p generalizing s i with
  | nil =>
    have hnot : ¬ i < 0 := Nat.not_lt_zero i
    simp only [xorList, List.length_nil, dif_neg hnot]
  | cons b p ih =>
    cases s with
    | nil => exact False.elim (Nat.not_succ_le_zero p.length hlen)
    | cons c s =>
      cases i with
      | zero =>
        simp only [xorList, List.getElem_cons_zero, List.length_cons, Nat.zero_lt_succ, dif_pos]
      | succ j =>
        simp only [xorList, List.getElem_cons_succ, List.length_cons]
        have hlen' : p.length ≤ s.length := Nat.le_of_succ_le_succ hlen
        have hj : j < (xorList p s).length := Nat.lt_of_succ_lt_succ hi
        have hjs : j < s.length := Nat.lt_of_succ_lt_succ his
        have hrec := ih s hlen' j hj hjs
        cases Nat.lt_or_ge j p.length with
        | inl hjp =>
          have hsp : j + 1 < p.length + 1 := Nat.succ_lt_succ hjp
          simp only [dif_pos hsp]
          simpa only [dif_pos hjp] using hrec
        | inr hjp =>
          have hjp' : ¬ j < p.length := Nat.not_lt.mpr hjp
          have hsp : ¬ j + 1 < p.length + 1 := fun h => hjp' (Nat.lt_of_succ_lt_succ h)
          simp only [dif_neg hsp]
          simpa only [dif_neg hjp'] using hrec

private theorem nowhereDense_preimage_xorShift {F : Cantor → Prop} (p : List Bool)
    (hF : IsNowhereDense F) : IsNowhereDense (fun x => F (xorShift p x)) := by
  intro s
  let pad := List.replicate p.length false
  let s₁ := s ++ pad
  have hlen : p.length ≤ s₁.length := by
    simp only [s₁, pad, List.length_append, List.length_replicate]
    exact Nat.le_add_left p.length s.length
  let u := xorList p s₁
  have hulen : u.length = s₁.length := xorList_length_ge p s₁ hlen
  obtain ⟨t, ht⟩ := hF u
  refine ⟨pad ++ t, fun x hx => ?_⟩
  have hxs : cylinder (s₁ ++ t) x := by
    simpa only [s₁, List.append_assoc] using hx
  apply ht (xorShift p x)
  intro i hi
  rw [List.length_append] at hi
  cases Nat.lt_or_ge i u.length with
  | inl hiu =>
    rw [List.getElem_append_left hiu]
    have his₁ : i < s₁.length := hulen ▸ hiu
    have hx_i : x i = s₁[i] := by
      have h1 := hxs i (by rw [List.length_append]; exact Nat.lt_of_lt_of_le his₁ (Nat.le_add_right _ _))
      rw [List.getElem_append_left his₁] at h1
      exact h1
    have hgu := getElem_xorList_ge p s₁ hlen i hiu his₁
    unfold xorShift
    cases Nat.lt_or_ge i p.length with
    | inl hp =>
      simp only [dif_pos hp] at hgu ⊢
      rw [hx_i, hgu, bool_xor_comm]
    | inr hp =>
      have hp' : ¬ i < p.length := Nat.not_lt.mpr hp
      simp only [dif_neg hp'] at hgu ⊢
      rw [hx_i, hgu]
  | inr hge =>
    have hge' : s₁.length ≤ i := hulen ▸ hge
    have hpnot : ¬ i < p.length := Nat.not_lt.mpr (Nat.le_trans hlen hge')
    rw [List.getElem_append_right hge]
    unfold xorShift
    simp only [dif_neg hpnot]
    have h1 := hxs i (by rw [List.length_append, ← hulen]; exact hi)
    rw [List.getElem_append_right hge'] at h1
    simpa only [hulen] using h1

private theorem meager_subset {A B : Cantor → Prop}
    (hsub : ∀ x : Cantor, A x → B x) (hB : IsMeager B) : IsMeager A := by
  obtain ⟨F, hFnwd, hFcov⟩ := hB
  exact ⟨F, hFnwd, fun x hx => hFcov x (hsub x hx)⟩

private theorem meager_union {A B : Cantor → Prop}
    (hA : IsMeager A) (hB : IsMeager B) : IsMeager (fun x => A x ∨ B x) := by
  obtain ⟨F, hFnwd, hFcov⟩ := hA
  obtain ⟨G, hGnwd, hGcov⟩ := hB
  let H : Nat → Cantor → Prop := fun n => if n % 2 = 0 then F (n / 2) else G (n / 2)
  refine ⟨H, fun n => ?_, fun x hx => ?_⟩
  · unfold H
    cases Nat.decEq (n % 2) 0 with
    | isTrue h => simp only [if_pos h]; exact hFnwd (n / 2)
    | isFalse h => simp only [if_neg h]; exact hGnwd (n / 2)
  · cases hx with
    | inl hAx =>
      obtain ⟨n, hn⟩ := hFcov x hAx
      refine ⟨2 * n, ?_⟩
      unfold H
      have hmod : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
      have hdiv : (2 * n) / 2 = n := Nat.mul_div_cancel_left n (by decide : 0 < 2)
      simp only [if_pos hmod, hdiv]
      exact hn
    | inr hBx =>
      obtain ⟨n, hn⟩ := hGcov x hBx
      refine ⟨2 * n + 1, ?_⟩
      unfold H
      have hmod : (2 * n + 1) % 2 ≠ 0 := by
        rw [Nat.add_mod, Nat.mul_mod_right]
        decide
      have hdiv : (2 * n + 1) / 2 = n := by
        rw [Nat.mul_add_div (by decide : 0 < 2)]
        simp
      simp only [if_neg hmod, hdiv]
      exact hn

private def bitList : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, k => (k % 2 == 1) :: bitList n (k / 2)

private theorem bitList_length (n k : Nat) : (bitList n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [bitList, List.length_cons]
    exact congrArg Nat.succ (ih (k / 2))

private def prefixCode (x : Cantor) : Nat → Nat
  | 0 => 0
  | n + 1 => (if x 0 then 1 else 0) + 2 * prefixCode (fun i => x (i + 1)) n

private theorem bitList_prefixCode (x : Cantor) (n : Nat) (i : Nat)
    (hi : i < (bitList n (prefixCode x n)).length) :
    (bitList n (prefixCode x n))[i] = x i := by
  induction n generalizing x i with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ m ih =>
    cases i with
    | zero =>
      simp only [bitList, prefixCode, List.getElem_cons_zero]
      cases hx : x 0
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_mod_right]
        rfl
      · simp only [↓reduceIte]
        have hmod : (1 + 2 * prefixCode (fun i => x (i + 1)) m) % 2 = 1 := by
          rw [Nat.add_mod, Nat.mul_mod_right]
        rw [hmod]
        rfl
    | succ j =>
      simp only [bitList, prefixCode, List.getElem_cons_succ]
      have hdiv : ((if x 0 then 1 else 0) + 2 * prefixCode (fun k => x (k + 1)) m) / 2 =
          prefixCode (fun k => x (k + 1)) m := by
        cases x 0
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact Nat.mul_div_cancel_left _ (by decide : 0 < 2)
        · simp only [↓reduceIte]
          rw [Nat.add_comm, Nat.mul_add_div (by decide : 0 < 2)]
          exact Nat.add_zero _
      simp only [hdiv]
      have hj : j < (bitList m (prefixCode (fun k => x (k + 1)) m)).length := by
        rw [bitList_length] at hi ⊢
        exact Nat.lt_of_succ_lt_succ hi
      exact ih (fun k => x (k + 1)) j hj

private def pairNat (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

private def unpairGo (s r fuel : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (0, 0)
  | f + 1 => if r ≤ s then (s - r, r) else unpairGo (s + 1) (r - (s + 1)) f

private def unpairNat (n : Nat) : Nat × Nat :=
  unpairGo 0 n (n + 1)

private theorem unpairGo_spec (s r fuel : Nat) (hfuel : r < fuel) :
    ∀ a b : Nat, r + s * (s + 1) / 2 = (a + b) * (a + b + 1) / 2 + b →
    s ≤ a + b →
    unpairGo s r fuel = (a, b) := by
  induction fuel generalizing s r with
  | zero => exact False.elim (Nat.not_lt_zero r hfuel)
  | succ f ih =>
    intro a b heq hle
    unfold unpairGo
    cases Nat.lt_or_ge s r with
    | inr hrs =>
      simp only [if_pos hrs]
      have hs_eq : s = a + b := by
        cases Nat.lt_or_eq_of_le hle with
        | inr h => exact h
        | inl hlt =>
          exfalso
          have h1 : s + 1 ≤ a + b := hlt
          have htri : (s + 1) * (s + 2) / 2 ≤ (a + b) * (a + b + 1) / 2 :=
            Nat.div_le_div_right (Nat.mul_le_mul h1 (Nat.succ_le_succ h1))
          have hstep : s * (s + 1) / 2 + (s + 1) = (s + 1) * (s + 2) / 2 := by
            have hnum : s * (s + 1) + 2 * (s + 1) = (s + 1) * (s + 2) := by
              rw [← Nat.add_mul, Nat.mul_comm (s + 2), Nat.add_comm s 2]
            rw [← hnum, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
          have hlt2 : r + s * (s + 1) / 2 < (s + 1) * (s + 2) / 2 := by
            rw [← hstep, Nat.add_comm]
            exact Nat.add_lt_add_left (Nat.lt_succ_of_le hrs) _
          have hle2 : (a + b) * (a + b + 1) / 2 ≤ r + s * (s + 1) / 2 := by
            rw [heq]
            exact Nat.le_add_right _ _
          exact Nat.not_lt.mpr (Nat.le_trans htri hle2) hlt2
      rw [hs_eq] at heq
      have hrb : r = b := Nat.add_right_cancel (by rw [Nat.add_comm b]; exact heq)
      rw [hs_eq, hrb, Nat.add_sub_cancel]
    | inl hlt_sr =>
      have hrs : ¬ r ≤ s := Nat.not_le.mpr hlt_sr
      simp only [if_neg hrs]
      have hstep : s * (s + 1) / 2 + (s + 1) = (s + 1) * (s + 2) / 2 := by
        have hnum : s * (s + 1) + 2 * (s + 1) = (s + 1) * (s + 2) := by
          rw [← Nat.add_mul, Nat.mul_comm (s + 2), Nat.add_comm s 2]
        rw [← hnum, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      have hrsub : r - (s + 1) < f := by
        have h1 : r - (s + 1) < r := Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le s) hlt_sr) (Nat.succ_pos s)
        exact Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ hfuel)
      have heq' : (r - (s + 1)) + (s + 1) * (s + 2) / 2 = (a + b) * (a + b + 1) / 2 + b := by
        have hadd : s + 1 + (r - (s + 1)) = r := Nat.add_sub_of_le hlt_sr
        rw [← hstep, ← Nat.add_assoc, Nat.add_right_comm, Nat.add_comm (r - (s + 1)), hadd]
        exact heq
      have hle' : s + 1 ≤ a + b := by
        cases Nat.lt_or_eq_of_le hle with
        | inl h => exact h
        | inr h =>
          exfalso
          rw [h] at heq
          have hrb : r = b := Nat.add_right_cancel (by rw [Nat.add_comm b]; exact heq)
          have hbr : b ≤ a + b := Nat.le_add_left b a
          rw [← h, ← hrb] at hbr
          exact hrs hbr
      exact ih (s + 1) (r - (s + 1)) hrsub a b heq' hle'

private theorem unpair_pair (a b : Nat) : unpairNat (pairNat a b) = (a, b) := by
  unfold unpairNat pairNat
  exact unpairGo_spec 0 ((a + b) * (a + b + 1) / 2 + b) _ (Nat.lt_succ_self _) a b
    (by simp) (Nat.zero_le _)

private theorem meager_double_family {F : Nat → Nat → Cantor → Prop}
    (hF : ∀ k n : Nat, IsNowhereDense (F k n))
    {A : Cantor → Prop} (hcov : ∀ x : Cantor, A x → ∃ k n : Nat, F k n x) :
    IsMeager A := by
  let G : Nat → Cantor → Prop := fun m => F (unpairNat m).1 (unpairNat m).2
  refine ⟨G, fun m => hF _ _, fun x hx => ?_⟩
  obtain ⟨k, n, hkn⟩ := hcov x hx
  refine ⟨pairNat k n, ?_⟩
  unfold G
  rw [unpair_pair k n]
  exact hkn

/-! ### Section 2: Part 1 — Baire Category Theorem & Perfect Subsets -/

private theorem not_meager_cylinder (hDC : DependentChoice0) (s : List Bool) :
    ¬ IsMeager (cylinder s) := by
  rintro ⟨F, hFnwd, hcov⟩
  let R : (Nat × List Bool) → (Nat × List Bool) → Prop :=
    fun p q => q.1 = p.1 + 1 ∧ ∃ t : List Bool, q.2 = p.2 ++ (false :: t) ∧
      ∀ x : Cantor, cylinder q.2 x → ¬ F p.1 x
  have hR : ∀ p : Nat × List Bool, ∃ q : Nat × List Bool, R p q := by
    intro ⟨n, u⟩
    obtain ⟨t, ht⟩ := hFnwd n (u ++ [false])
    refine ⟨(n + 1, u ++ (false :: t)), rfl, t, rfl, fun x hx => ht x ?_⟩
    simpa only [List.append_assoc, List.singleton_append] using hx
  obtain ⟨g, hg0, hgstep⟩ := hDC (Nat × List Bool) R hR (0, s)
  have hgn : ∀ n : Nat, (g n).1 = n := by
    intro n
    induction n with
    | zero => rw [hg0]
    | succ k ih => rw [(hgstep k).1, ih]
  have hlen : ∀ n : Nat, s.length + n ≤ (g n).2.length := by
    intro n
    induction n with
    | zero => rw [hg0]; simp
    | succ k ih =>
      obtain ⟨t, ht, _⟩ := (hgstep k).2
      rw [ht, List.length_append, List.length_cons]
      have h1 : (g k).2.length + 1 ≤ (g k).2.length + (t.length + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le t.length)) _
      exact Nat.le_trans (Nat.succ_le_succ ih) h1
  have hmono : ∀ (n m : Nat), n ≤ m → (g n).2.length ≤ (g m).2.length := by
    intro n m hnm
    induction m with
    | zero => cases Nat.eq_zero_of_le_zero hnm; exact Nat.le_refl _
    | succ k ih =>
      cases Nat.lt_or_eq_of_le hnm with
      | inr heq => rw [heq]; exact Nat.le_refl _
      | inl hlt =>
        obtain ⟨t, ht, _⟩ := (hgstep k).2
        rw [ht, List.length_append]
        exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt)) (Nat.le_add_right _ _)
  have hpref : ∀ (n m : Nat) (hnm : n ≤ m)
      (i : Nat) (hi : i < (g n).2.length),
      (g m).2[i]'(Nat.lt_of_lt_of_le hi (hmono n m hnm)) = (g n).2[i] := by
    intro n m hnm
    induction m with
    | zero =>
      cases Nat.eq_zero_of_le_zero hnm
      intro _ _; rfl
    | succ k ih =>
      cases Nat.lt_or_eq_of_le hnm with
      | inr heq => subst heq; intro _ _; rfl
      | inl hlt =>
        have hnk : n ≤ k := Nat.le_of_lt_succ hlt
        obtain ⟨t, ht, _⟩ := (hgstep k).2
        intro i hi
        have hik : i < (g k).2.length := Nat.lt_of_lt_of_le hi (hmono n k hnk)
        have hstep : (g (k + 1)).2[i]'(Nat.lt_of_lt_of_le hi (hmono n (k + 1) hnm)) = (g k).2[i] := by
          simp only [ht, List.getElem_append_left hik]
        exact hstep.trans (ih hnk i hi)
  let xstar : Cantor := fun i =>
    if h : i < (g (i + 1)).2.length then (g (i + 1)).2[i] else false
  have hx_cyl : ∀ n : Nat, cylinder (g n).2 xstar := by
    intro n i hi
    have hi_le : i + 1 ≤ (g (i + 1)).2.length :=
      Nat.le_trans (Nat.le_add_left (i + 1) s.length) (hlen (i + 1))
    have hi_lt : i < (g (i + 1)).2.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi_le
    unfold xstar
    simp only [dif_pos hi_lt]
    cases Nat.lt_or_ge n (i + 1) with
    | inl hlt => exact hpref n (i + 1) (Nat.le_of_lt hlt) i hi
    | inr hge => exact (hpref (i + 1) n hge i hi_lt).symm
  have hx_s : cylinder s xstar := by
    have h0 := hx_cyl 0
    rw [hg0] at h0
    exact h0
  obtain ⟨k, hFk⟩ := hcov xstar hx_s
  obtain ⟨_, _, hnot⟩ := (hgstep k).2
  rw [hgn k] at hnot
  exact hnot xstar (hx_cyl (k + 1)) hFk

private theorem not_meager_and_comeager (hDC : DependentChoice0) (hLEM : LEM) (A : Cantor → Prop) :
    ¬ (IsMeager A ∧ IsComeager A) := by
  rintro ⟨hM, hC⟩
  have hfull : IsMeager (cylinder []) := by
    apply meager_subset (B := fun x => A x ∨ ¬ A x)
    · intro x _; exact hLEM (A x)
    · exact meager_union hM hC
  exact not_meager_cylinder hDC [] hfull

private def binIdx (x : Cantor) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * binIdx x n + (if x n then 1 else 0)

private theorem binIdx_lt (x : Cantor) (n : Nat) : binIdx x n < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    unfold binIdx
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
    cases x m
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 2)
    · simp only [↓reduceIte]
      have h1 : 2 * binIdx x m + 2 ≤ 2 * (2 ^ m) := by
        have hmul := Nat.mul_le_mul_left 2 (ih : binIdx x m + 1 ≤ 2 ^ m)
        simpa [Nat.mul_add] using hmul
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1

private theorem binIdx_eq_of_prefix_eq {x y : Cantor} {n : Nat}
    (h : ∀ i : Nat, i < n → y i = x i) : binIdx y n = binIdx x n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold binIdx
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private def NextTreeLevel (F : Cantor → Prop) (L L' : List (List Bool)) : Prop :=
  ∃ hlen : L'.length = 2 * L.length,
  ∀ (k : Nat) (hk : k < L.length),
    (∃ t₀ : List Bool,
      L'[2 * k]'(by rw [hlen]; exact Nat.mul_lt_mul_of_pos_left hk (by decide : 0 < 2)) =
        L[k] ++ (false :: t₀) ∧
      ∀ x : Cantor, cylinder (L[k] ++ (false :: t₀)) x → ¬ F x) ∧
    (∃ t₁ : List Bool,
      L'[2 * k + 1]'(by
        rw [hlen]
        have h1 : 2 * k + 2 ≤ 2 * L.length := by
          have hmul := Nat.mul_le_mul_left 2 (hk : k + 1 ≤ L.length)
          simpa [Nat.mul_add] using hmul
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1) =
        L[k] ++ (true :: t₁) ∧
      ∀ x : Cantor, cylinder (L[k] ++ (true :: t₁)) x → ¬ F x)

private theorem exists_nextTreeLevel {F : Cantor → Prop} (hF : IsNowhereDense F)
    (L : List (List Bool)) : ∃ L' : List (List Bool), NextTreeLevel F L L' := by
  induction L with
  | nil =>
    refine ⟨[], rfl, fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | cons u tl ih =>
    obtain ⟨t₀, ht₀⟩ := hF (u ++ [false])
    obtain ⟨t₁, ht₁⟩ := hF (u ++ [true])
    obtain ⟨tl', hlen', hstep'⟩ := ih
    let u₀ := u ++ (false :: t₀)
    let u₁ := u ++ (true :: t₁)
    refine ⟨u₀ :: u₁ :: tl', ?_, ?_⟩
    · simp only [List.length_cons, hlen', Nat.mul_add]
    · intro k hk
      cases k with
      | zero =>
        refine ⟨⟨t₀, rfl, fun x hx => ht₀ x (by simpa only [List.getElem_cons_zero, List.append_assoc, List.singleton_append] using hx)⟩,
                ⟨t₁, rfl, fun x hx => ht₁ x (by simpa only [List.getElem_cons_zero, List.append_assoc, List.singleton_append] using hx)⟩⟩
      | succ j =>
        have hj : j < tl.length := Nat.lt_of_succ_lt_succ hk
        obtain ⟨⟨s₀, hs₀, hns₀⟩, ⟨s₁, hs₁, hns₁⟩⟩ := hstep' j hj
        have h2j : 2 * (j + 1) = (2 * j) + 2 := by rw [Nat.mul_add]
        have h2j1 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by rw [Nat.mul_add, Nat.add_right_comm]
        refine ⟨⟨s₀, ?_, hns₀⟩, ⟨s₁, ?_, hns₁⟩⟩
        · simpa only [h2j, List.getElem_cons_succ] using hs₀
        · simpa only [h2j1, List.getElem_cons_succ] using hs₁

private theorem comeager_hasPerfectSubset (hDC : DependentChoice0) (hLEM : LEM)
    {A : Cantor → Prop} (hA : IsComeager A) : HasPerfectSubset A := by
  obtain ⟨F, hFnwd, hFcov⟩ := hA
  let R : (Nat × List (List Bool)) → (Nat × List (List Bool)) → Prop :=
    fun p q => q.1 = p.1 + 1 ∧ NextTreeLevel (F p.1) p.2 q.2
  have hR : ∀ p, ∃ q, R p q := by
    intro ⟨n, L⟩
    obtain ⟨L', hL'⟩ := exists_nextTreeLevel (hFnwd n) L
    exact ⟨(n + 1, L'), rfl, hL'⟩
  obtain ⟨g, hg0, hgstep⟩ := hDC (Nat × List (List Bool)) R hR (0, [[]])
  have hgn : ∀ n : Nat, (g n).1 = n := by
    intro n
    induction n with
    | zero => rw [hg0]
    | succ k ih => rw [(hgstep k).1, ih]
  have hglen : ∀ n : Nat, (g n).2.length = 2 ^ n := by
    intro n
    induction n with
    | zero => rw [hg0]; rfl
    | succ k ih =>
      rw [(hgstep k).2.1, ih, Nat.pow_succ, Nat.mul_comm]
  let node (x : Cantor) (n : Nat) : List Bool :=
    (g n).2[binIdx x n]'(by rw [hglen n]; exact binIdx_lt x n)
  have hnode_step : ∀ (x : Cantor) (n : Nat),
      ∃ t : List Bool,
        node x (n + 1) = node x n ++ (x n :: t) ∧
        ∀ y : Cantor, cylinder (node x (n + 1)) y → ¬ F n y := by
    intro x n
    have hk : binIdx x n < (g n).2.length := by rw [hglen n]; exact binIdx_lt x n
    obtain ⟨_, hstepn⟩ := (hgstep n).2
    have hnext := hstepn (binIdx x n) hk
    cases hxn : x n
    · obtain ⟨t₀, ht₀, hnt₀⟩ := hnext.1
      rw [hgn n] at hnt₀
      have heq : node x (n + 1) = node x n ++ (false :: t₀) := by
        change (g (n + 1)).2[2 * binIdx x n + (if x n then 1 else 0)]'_ = _
        simp only [hxn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ht₀
      refine ⟨t₀, heq, fun y hy => hnt₀ y (heq ▸ hy)⟩
    · obtain ⟨t₁, ht₁, hnt₁⟩ := hnext.2
      rw [hgn n] at hnt₁
      have heq : node x (n + 1) = node x n ++ (true :: t₁) := by
        change (g (n + 1)).2[2 * binIdx x n + (if x n then 1 else 0)]'_ = _
        simp only [hxn, ↓reduceIte]
        exact ht₁
      refine ⟨t₁, heq, fun y hy => hnt₁ y (heq ▸ hy)⟩
  have hnode_len : ∀ (x : Cantor) (n : Nat), n ≤ (node x n).length := by
    intro x n
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      obtain ⟨t, ht, _⟩ := hnode_step x k
      rw [ht, List.length_append, List.length_cons]
      have h1 : (node x k).length + 1 ≤ (node x k).length + (t.length + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le t.length)) _
      exact Nat.le_trans (Nat.succ_le_succ ih) h1
  have hnode_mono : ∀ (x : Cantor) (n m : Nat), n ≤ m → (node x n).length ≤ (node x m).length := by
    intro x n m hnm
    induction m with
    | zero => cases Nat.eq_zero_of_le_zero hnm; exact Nat.le_refl _
    | succ k ih =>
      cases Nat.lt_or_eq_of_le hnm with
      | inr heq => rw [heq]; exact Nat.le_refl _
      | inl hlt =>
        obtain ⟨t, ht, _⟩ := hnode_step x k
        rw [ht, List.length_append]
        exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt)) (Nat.le_add_right _ _)
  have hnode_pref : ∀ (x : Cantor) (n m : Nat) (hnm : n ≤ m)
      (i : Nat) (hi : i < (node x n).length),
      (node x m)[i]'(Nat.lt_of_lt_of_le hi (hnode_mono x n m hnm)) = (node x n)[i] := by
    intro x n m hnm
    induction m with
    | zero =>
      cases Nat.eq_zero_of_le_zero hnm
      intro _ _; rfl
    | succ k ih =>
      cases Nat.lt_or_eq_of_le hnm with
      | inr heq => subst heq; intro _ _; rfl
      | inl hlt =>
        have hnk : n ≤ k := Nat.le_of_lt_succ hlt
        obtain ⟨t, ht, _⟩ := hnode_step x k
        intro i hi
        have hik : i < (node x k).length := Nat.lt_of_lt_of_le hi (hnode_mono x n k hnk)
        have h1 : (node x (k + 1))[i]'(Nat.lt_of_lt_of_le hi (hnode_mono x n (k + 1) hnm)) = (node x k)[i] := by
          simp only [ht, List.getElem_append_left hik]
        exact h1.trans (ih hnk i hi)
  let f : Cantor → Cantor := fun x i =>
    if h : i < (node x (i + 1)).length then (node x (i + 1))[i] else false
  have hf_cyl : ∀ (x : Cantor) (n : Nat), cylinder (node x n) (f x) := by
    intro x n i hi
    have hi_lt : i < (node x (i + 1)).length :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hnode_len x (i + 1))
    unfold f
    simp only [dif_pos hi_lt]
    cases Nat.lt_or_ge n (i + 1) with
    | inl hlt => exact hnode_pref x n (i + 1) (Nat.le_of_lt hlt) i hi
    | inr hge => exact (hnode_pref x (i + 1) n hge i hi_lt).symm
  refine ⟨f, ?_, ?_, ?_⟩
  · -- Injective
    intro x y hxy
    funext k
    cases hLEM (x k = y k) with
    | inl heq => exact heq
    | inr hne =>
      exfalso
      have hleast : ∀ m : Nat, x m ≠ y m →
          ∃ d : Nat, x d ≠ y d ∧ ∀ i : Nat, i < d → x i = y i := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ih =>
          intro hne_m
          cases hLEM (∃ i : Nat, i < m ∧ x i ≠ y i) with
          | inr hno =>
            refine ⟨m, hne_m, fun i hi => ?_⟩
            cases hLEM (x i = y i) with
            | inl h => exact h
            | inr hn => exact False.elim (hno ⟨i, hi, hn⟩)
          | inl hyes =>
            obtain ⟨i, him, hni⟩ := hyes
            exact ih i him hni
      obtain ⟨d, hdne, hdbelow⟩ := hleast k hne
      have hidx : binIdx y d = binIdx x d := binIdx_eq_of_prefix_eq (fun i hi => (hdbelow i hi).symm)
      have hnd : node y d = node x d := by
        change (g d).2[binIdx y d]'_ = (g d).2[binIdx x d]'_
        simp only [hidx]
      obtain ⟨tx, htx, _⟩ := hnode_step x d
      obtain ⟨ty, hty, _⟩ := hnode_step y d
      let pos := (node x d).length
      have hpos_x : pos < (node x (d + 1)).length := by
        rw [htx, List.length_append, List.length_cons]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _)
      have hpos_y : pos < (node y (d + 1)).length := by
        rw [hty, hnd, List.length_append, List.length_cons]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _)
      have hfx : f x pos = x d := by
        have h1 := hf_cyl x (d + 1) pos hpos_x
        rw [h1]
        simp only [pos, htx, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      have hfy : f y pos = y d := by
        have h1 := hf_cyl y (d + 1) pos hpos_y
        rw [h1]
        simp only [pos, hty, hnd, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      have hfxy : f x pos = f y pos := congrFun hxy pos
      rw [hfx, hfy] at hfxy
      exact hdne hfxy
  · -- Range in A
    intro x
    cases hLEM (A (f x)) with
    | inl h => exact h
    | inr hnot =>
      exfalso
      obtain ⟨n, hFn⟩ := hFcov (f x) hnot
      obtain ⟨_, _, hno⟩ := hnode_step x n
      exact hno (f x) (hf_cyl x (n + 1)) hFn
  · -- Continuity
    intro x n
    refine ⟨n, fun y hy j hj => ?_⟩
    have hidx : binIdx y n = binIdx x n := binIdx_eq_of_prefix_eq hy
    have hnd : node y n = node x n := by
      change (g n).2[binIdx y n]'_ = (g n).2[binIdx x n]'_
      simp only [hidx]
    have hjx : j < (node x n).length := Nat.lt_of_lt_of_le hj (hnode_len x n)
    have hjy : j < (node y n).length := hnd.symm ▸ hjx
    rw [hf_cyl y n j hjy, hf_cyl x n j hjx]
    simp only [hnd]

private theorem perfectSubset_not_countable (hDC : DependentChoice0) (hLEM : LEM)
    {A : Cantor → Prop} (hP : HasPerfectSubset A) : ¬ IsCountable A := by
  obtain ⟨f, hfinj, hfA, _⟩ := hP
  rintro ⟨enum, henum⟩
  let P : Nat → Prop := fun n => ∃ x : Cantor, f x = enum n ∧ x n = true
  let R : (Nat × Bool) → (Nat × Bool) → Prop :=
    fun p q => q.1 = p.1 + 1 ∧ ((P p.1 → q.2 = false) ∧ (¬ P p.1 → q.2 = true))
  have hR : ∀ p : Nat × Bool, ∃ q : Nat × Bool, R p q := by
    intro ⟨n, _⟩
    cases hLEM (P n) with
    | inl h => exact ⟨(n + 1, false), rfl, fun _ => rfl, fun hn => False.elim (hn h)⟩
    | inr hn => exact ⟨(n + 1, true), rfl, fun h => False.elim (hn h), fun _ => rfl⟩
  obtain ⟨g, hg0, hgstep⟩ := hDC (Nat × Bool) R hR (0, false)
  have hgn : ∀ n : Nat, (g n).1 = n := by
    intro n
    induction n with
    | zero => rw [hg0]
    | succ k ih => rw [(hgstep k).1, ih]
  let diag : Cantor := fun n => (g (n + 1)).2
  obtain ⟨k, hk⟩ := henum (f diag) (hfA diag)
  have hspec := (hgstep k).2
  rw [hgn k] at hspec
  cases hdk : diag k
  · have hnotP : ¬ P k := by
      rintro ⟨x, hfx, hxk⟩
      have hxeq : x = diag := hfinj (hfx.trans hk)
      rw [hxeq, hdk] at hxk
      cases hxk
    have htrue : diag k = true := hspec.2 hnotP
    rw [hdk] at htrue
    cases htrue
  · have hPk : P k := ⟨diag, hk.symm, hdk⟩
    have hfalse : diag k = false := hspec.1 hPk
    rw [hdk] at hfalse
    cases hfalse

private theorem part1_baire_perfect :
    DependentChoice0 → LEM →
      (∀ s : List Bool, ¬ IsMeager (cylinder s)) ∧
      (∀ A : Cantor → Prop, ¬ (IsMeager A ∧ IsComeager A)) ∧
      (∀ A : Cantor → Prop, IsComeager A → HasPerfectSubset A) ∧
      (∀ A : Cantor → Prop, HasPerfectSubset A → ¬ IsCountable A) :=
  fun hDC hLEM =>
    ⟨not_meager_cylinder hDC, not_meager_and_comeager hDC hLEM,
     fun _ hA => comeager_hasPerfectSubset hDC hLEM hA,
     fun _ hP => perfectSubset_not_countable hDC hLEM hP⟩

/-! ### Section 3: Part 2 — Baire 0-1 Law for Tail- and Turing-Invariant Sets -/

private theorem baire_zero_one_tail (hLEM : LEM) {A : Cantor → Prop}
    (hinv : IsTailInvariant A) (hBP : HasBaireProperty A) :
    IsMeager A ∨ IsComeager A := by
  obtain ⟨U, hUopen, ⟨E, hEnwd, hEcov⟩⟩ := hBP
  cases hLEM (∃ x : Cantor, U x) with
  | inr hno =>
    left
    refine ⟨E, hEnwd, fun x hAx => hEcov x (Or.inl ⟨hAx, fun hUx => hno ⟨x, hUx⟩⟩)⟩
  | inl hyes =>
    right
    obtain ⟨x₀, hUx₀⟩ := hyes
    obtain ⟨s, _, hsU⟩ := hUopen x₀ hUx₀
    let p : Nat → List Bool := fun k => xorList (bitList s.length k) s
    refine meager_double_family (F := fun k n x => E n (xorShift (p k) x))
      (fun k n => nowhereDense_preimage_xorShift (p k) (hEnwd n)) ?_
    intro x hnAx
    let k := prefixCode x s.length
    have hblen : (bitList s.length k).length ≤ s.length := by
      rw [bitList_length]; exact Nat.le_refl _
    have hplen : (p k).length = s.length := xorList_length_ge (bitList s.length k) s hblen
    have hcyl : cylinder s (xorShift (p k) x) := by
      intro i hi
      have hip : i < (p k).length := hplen.symm ▸ hi
      unfold xorShift
      simp only [dif_pos hip]
      have hgu := getElem_xorList_ge (bitList s.length k) s hblen i hip hi
      have hib : i < (bitList s.length k).length := by rw [bitList_length]; exact hi
      simp only [dif_pos hib] at hgu
      have hbi : (bitList s.length k)[i] = x i := bitList_prefixCode x s.length i hib
      rw [hgu, hbi, bool_xor_self_left]
    have hUy : U (xorShift (p k) x) := hsU _ hcyl
    have hnAy : ¬ A (xorShift (p k) x) := fun hAy =>
      hnAx ((hinv _ _ (tailEquiv_xorShift (p k) x)).mp hAy)
    obtain ⟨n, hEn⟩ := hEcov (xorShift (p k) x) (Or.inr ⟨hUy, hnAy⟩)
    exact ⟨k, n, hEn⟩

private theorem degInvariant_isTailInvariant {D : DegreePreorder} {A : Cantor → Prop}
    (hA : IsDegInvariant D A) : IsTailInvariant A := by
  intro x y hxy
  have hsymm : TailEquiv y x := by
    obtain ⟨N, hN⟩ := hxy
    exact ⟨N, fun n hn => (hN n hn).symm⟩
  exact hA x y ⟨D.leT_of_tail x y hxy, D.leT_of_tail y x hsymm⟩

private theorem part2_zero_one :
    DependentChoice0 → LEM →
      (∀ A : Cantor → Prop, IsTailInvariant A → HasBaireProperty A →
        IsMeager A ∨ IsComeager A) ∧
      (∀ (D : DegreePreorder) (A : Cantor → Prop),
        IsDegInvariant D A → HasBaireProperty A →
        (IsMeager A ∨ IsComeager A) ∧ (¬ IsMeager A → HasPerfectSubset A)) := by
  intro hDC hLEM
  refine ⟨fun _ hinv hBP => baire_zero_one_tail hLEM hinv hBP, fun D A hinv hBP => ?_⟩
  have h01 := baire_zero_one_tail hLEM (degInvariant_isTailInvariant hinv) hBP
  refine ⟨h01, fun hnM => ?_⟩
  cases h01 with
  | inl hM => exact False.elim (hnM hM)
  | inr hC => exact comeager_hasPerfectSubset hDC hLEM hC

/-! ### Section 4: Part 3 — Degree Cones, Meagerness, and PSP => TPSP -/

private theorem singleton_nowhereDense (z : Cantor) : IsNowhereDense (fun x => x = z) := by
  intro s
  refine ⟨[!(z s.length)], fun x hx heq => ?_⟩
  have hi : s.length < (s ++ [!(z s.length)]).length := by
    rw [List.length_append, List.length_singleton]
    exact Nat.lt_succ_self s.length
  have h1 := hx s.length hi
  simp only [List.getElem_append_right (Nat.le_refl s.length), Nat.sub_self, List.getElem_cons_zero] at h1
  rw [heq] at h1
  cases hz : z s.length <;> rw [hz] at h1 <;> cases h1

private theorem countable_meager {A : Cantor → Prop} (hA : IsCountable A) : IsMeager A := by
  obtain ⟨f, hf⟩ := hA
  refine ⟨fun n x => x = f n, fun n => singleton_nowhereDense (f n), fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hf x hx
  exact ⟨n, hn.symm⟩

private theorem part3_degrees :
    LEM → ∀ D : DegreePreorder,
      (∀ a : Cantor, IsMeager (fun x => D.leT x a)) ∧
      (∀ a : Cantor, IsMeager (fun x => D.equivT x a)) ∧
      (∀ a : Cantor, IsDegInvariant D (fun x => D.leT a x)) ∧
      (PSP → TPSP D) := by
  intro _ D
  refine ⟨fun a => countable_meager (D.lower_countable a),
    fun a => meager_subset (fun _ h => h.1) (countable_meager (D.lower_countable a)),
    fun a x y hxy => ⟨fun hax => D.leT_trans a x y hax hxy.1, fun hay => D.leT_trans a y x hay hxy.2⟩,
    fun hPSP A _ hunc => hPSP A hunc⟩

/-! ### Section 5: Part 4 — Vitali / E_0-Transversal Obstruction -/

private theorem e0_transversal_not_bp (hDC : DependentChoice0) (hLEM : LEM)
    {V : Cantor → Prop} (hV : IsE0Transversal V) : ¬ HasBaireProperty V := by
  rintro ⟨U, hUopen, ⟨E, hEnwd, hEcov⟩⟩
  cases hLEM (∃ x : Cantor, U x) with
  | inr hno =>
    let allLists : Nat → List Bool := fun k => bitList (unpairNat k).1 (unpairNat k).2
    have hfull : IsMeager (cylinder []) := by
      refine meager_double_family (F := fun k n x => E n (xorShift (allLists k) x))
        (fun k n => nowhereDense_preimage_xorShift (allLists k) (hEnwd n)) ?_
      intro x _
      obtain ⟨y, ⟨N, hN⟩, hVy⟩ := hV.1 x
      let code := prefixCode (fun i => xor (x i) (y i)) N
      let k := pairNat N code
      have hak : allLists k = bitList N code := by
        unfold allLists k
        rw [unpair_pair]
      have hshift_eq : xorShift (allLists k) x = y := by
        rw [hak]
        funext i
        unfold xorShift
        cases Nat.lt_or_ge i (bitList N code).length with
        | inl hi =>
          simp only [dif_pos hi]
          have hbi : (bitList N code)[i] = xor (x i) (y i) :=
            bitList_prefixCode (fun j => xor (x j) (y j)) N i hi
          rw [hbi, bool_xor_self_left]
        | inr hge =>
          have hi : ¬ i < (bitList N code).length := Nat.not_lt.mpr hge
          simp only [dif_neg hi]
          rw [bitList_length] at hge
          exact hN i hge
      have hsymm : symmDiff V U (xorShift (allLists k) x) := by
        rw [hshift_eq]
        exact Or.inl ⟨hVy, fun hUy => hno ⟨y, hUy⟩⟩
      obtain ⟨n, hEn⟩ := hEcov _ hsymm
      exact ⟨k, n, hEn⟩
    exact not_meager_cylinder hDC [] hfull
  | inl hyes =>
    obtain ⟨x₀, hUx₀⟩ := hyes
    obtain ⟨s, _, hsU⟩ := hUopen x₀ hUx₀
    let fp : List Bool := List.replicate s.length false ++ [true]
    have hfplen : fp.length = s.length + 1 := by
      simp only [fp, List.length_append, List.length_replicate, List.length_singleton]
    have hτ_cyl : ∀ x : Cantor, cylinder s x → cylinder s (xorShift fp x) := by
      intro x hx i hi
      have hifp : i < fp.length := by rw [hfplen]; exact Nat.lt_succ_of_lt hi
      unfold xorShift
      simp only [dif_pos hifp]
      have hrep : i < (List.replicate s.length false).length := by
        rw [List.length_replicate]; exact hi
      have hfpi : fp[i] = false := by
        simp only [fp, List.getElem_append_left hrep, List.getElem_replicate]
      rw [hfpi, bool_xor_false]
      exact hx i hi
    have hτ_ne : ∀ x : Cantor, xorShift fp x ≠ x := by
      intro x heq
      have h1 : xorShift fp x s.length = x s.length := congrFun heq s.length
      have hifp : s.length < fp.length := by rw [hfplen]; exact Nat.lt_succ_self s.length
      unfold xorShift at h1
      simp only [dif_pos hifp] at h1
      have hge : (List.replicate s.length false).length ≤ s.length := by
        rw [List.length_replicate]; exact Nat.le_refl _
      have hfpi : fp[s.length] = true := by
        simp only [fp, List.getElem_append_right hge, List.length_replicate, Nat.sub_self,
          List.getElem_cons_zero]
      rw [hfpi] at h1
      exact bool_xor_true_ne (x s.length) h1
    have hM1 : IsMeager (fun x => ∃ n : Nat, E n x) := ⟨E, hEnwd, fun _ h => h⟩
    have hM2 : IsMeager (fun x => ∃ n : Nat, E n (xorShift fp x)) :=
      ⟨fun n x => E n (xorShift fp x), fun n => nowhereDense_preimage_xorShift fp (hEnwd n), fun _ h => h⟩
    have hcylM : IsMeager (cylinder s) := by
      apply meager_subset (B := fun x => (∃ n : Nat, E n x) ∨ (∃ n : Nat, E n (xorShift fp x)))
      · intro x hxs
        cases hLEM (V x) with
        | inr hnVx =>
          exact Or.inl (hEcov x (Or.inr ⟨hsU x hxs, hnVx⟩))
        | inl hVx =>
          have hnVτ : ¬ V (xorShift fp x) := fun hVτ =>
            hτ_ne x (hV.2 _ _ hVτ hVx (tailEquiv_xorShift fp x))
          exact Or.inr (hEcov (xorShift fp x) (Or.inr ⟨hsU _ (hτ_cyl x hxs), hnVτ⟩))
      · exact meager_union hM1 hM2
    exact not_meager_cylinder hDC s hcylM

private theorem part4_vitali :
    DependentChoice0 → LEM →
      (∀ V : Cantor → Prop, IsE0Transversal V → ¬ HasBaireProperty V) ∧
      (AllSetsBP → ¬ ∃ V : Cantor → Prop, IsE0Transversal V) :=
  fun hDC hLEM =>
    ⟨fun _ hV => e0_transversal_not_bp hDC hLEM hV,
     fun hAll ⟨V, hV⟩ => e0_transversal_not_bp hDC hLEM hV (hAll V)⟩

/-! ### Main Theorem -/

private theorem main_proof :
    (DependentChoice0 → LEM →
      (∀ s : List Bool, ¬ IsMeager (cylinder s)) ∧
      (∀ A : Cantor → Prop, ¬ (IsMeager A ∧ IsComeager A)) ∧
      (∀ A : Cantor → Prop, IsComeager A → HasPerfectSubset A) ∧
      (∀ A : Cantor → Prop, HasPerfectSubset A → ¬ IsCountable A)) ∧
    (DependentChoice0 → LEM →
      (∀ A : Cantor → Prop, IsTailInvariant A → HasBaireProperty A →
        IsMeager A ∨ IsComeager A) ∧
      (∀ (D : DegreePreorder) (A : Cantor → Prop),
        IsDegInvariant D A → HasBaireProperty A →
        (IsMeager A ∨ IsComeager A) ∧ (¬ IsMeager A → HasPerfectSubset A))) ∧
    (LEM → ∀ D : DegreePreorder,
      (∀ a : Cantor, IsMeager (fun x => D.leT x a)) ∧
      (∀ a : Cantor, IsMeager (fun x => D.equivT x a)) ∧
      (∀ a : Cantor, IsDegInvariant D (fun x => D.leT a x)) ∧
      (PSP → TPSP D)) ∧
    (DependentChoice0 → LEM →
      (∀ V : Cantor → Prop, IsE0Transversal V → ¬ HasBaireProperty V) ∧
      (AllSetsBP → ¬ ∃ V : Cantor → Prop, IsE0Transversal V)) :=
  ⟨part1_baire_perfect, part2_zero_one, part3_degrees, part4_vitali⟩

end OMA.S_mo_337122

theorem OMA.solution : type_of% @OMA.S_mo_337122.main :=
  OMA.S_mo_337122.main_proof
