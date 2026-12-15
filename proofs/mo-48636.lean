import OMAStatements.S_mo_48636

namespace OMA.S_mo_48636.Proof

/-! ### Part 1: Linearity helpers and centrality of the cubic Casimir `Ω_c` -/

private theorem actH_zero {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) : M.actH 0 = 0 := by
  have h := M.actH_smul 0 (0 : V)
  rw [zero_smul, zero_smul] at h
  exact h

private theorem actE_zero {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) : M.actE 0 = 0 := by
  have h := M.actE_smul 0 (0 : V)
  rw [zero_smul, zero_smul] at h
  exact h

private theorem actF_zero {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) : M.actF 0 = 0 := by
  have h := M.actF_smul 0 (0 : V)
  rw [zero_smul, zero_smul] at h
  exact h

private theorem actH_neg {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) (v : V) : M.actH (-v) = -M.actH v := by
  have h := M.actH_smul (-1 : k) v
  rw [neg_one_smul, neg_one_smul] at h
  exact h

private theorem actH_sub {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) (u v : V) : M.actH (u - v) = M.actH u - M.actH v := by
  rw [sub_eq_add_neg, M.actH_add, actH_neg, ← sub_eq_add_neg]

private theorem actE_neg {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) (v : V) : M.actE (-v) = -M.actE v := by
  have h := M.actE_smul (-1 : k) v
  rw [neg_one_smul, neg_one_smul] at h
  exact h

private theorem actE_sub {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) (u v : V) : M.actE (u - v) = M.actE u - M.actE v := by
  rw [sub_eq_add_neg, M.actE_add, actE_neg, ← sub_eq_add_neg]

private theorem actF_neg {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) (v : V) : M.actF (-v) = -M.actF v := by
  have h := M.actF_smul (-1 : k) v
  rw [neg_one_smul, neg_one_smul] at h
  exact h

private theorem actF_sub {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) (u v : V) : M.actF (u - v) = M.actF u - M.actF v := by
  rw [sub_eq_add_neg, M.actF_add, actF_neg, ← sub_eq_add_neg]

private theorem two_smul_eq {k V : Type} [Field k] [AddCommGroup V] [Module k V] (v : V) :
    (2 : k) • v = v + v := by
  have h2 : (2 : k) = 1 + 1 := by
    rw [← Nat.cast_ofNat (n := 2), Nat.cast_succ, Nat.cast_one]
  rw [h2, add_smul, one_smul]

private theorem three_smul_eq {k V : Type} [Field k] [AddCommGroup V] [Module k V] (v : V) :
    (3 : k) • v = v + v + v := by
  have h3 : (3 : k) = 1 + 1 + 1 := by
    rw [← Nat.cast_ofNat (n := 3), Nat.cast_succ, Nat.cast_succ, Nat.cast_one]
  rw [h3, add_smul, add_smul, one_smul]

private theorem smul_eq_zero_left {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {a : k} {v : V} (h : a • v = 0) (hv : v ≠ 0) : a = 0 := by
  by_cases ha : a = 0
  · exact ha
  · exfalso
    have h1 : v = 0 := by
      have h2 := congrArg (fun t => a⁻¹ • t) h
      rw [smul_smul, inv_mul_cancel₀ ha, one_smul, smul_zero] at h2
      exact h2
    exact hv h1

private theorem casimir_alt {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) (v : V) :
    casimir M v =
      M.actF (M.actE v) -
        (M.actH (M.actH (M.actH v)) + (3 : k) • M.actH (M.actH v) + (2 : k) • M.actH v -
          c • M.actH v - c • v) := by
  unfold casimir
  have hEF : M.actE (M.actF v) =
      M.actF (M.actE v) - (3 : k) • M.actH (M.actH v) - (3 : k) • M.actH v + c • v := by
    have h := M.comm_EF v
    have h' := congrArg (fun t => t + M.actF (M.actE v)) h
    rw [sub_add_cancel] at h'
    rw [h']
    simp only [sub_eq_add_neg, add_assoc]
    rw [add_comm (c • v) (M.actF (M.actE v)), add_left_comm (-((3 : k) • M.actH v)), add_left_comm (-((3 : k) • M.actH (M.actH v)))]
  rw [hEF, three_smul_eq (M.actH v), two_smul_eq (M.actH v)]
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
  have hcancel : M.actH v + -M.actH v = 0 := add_neg_cancel _
  calc M.actF (M.actE v) + (-((3 : k) • M.actH (M.actH v)) +
        (-(M.actH v) + (-(M.actH v) + (-(M.actH v) + (c • v +
        (-(M.actH (M.actH (M.actH v))) + (M.actH v + c • M.actH v)))))))
      = M.actF (M.actE v) + (-(M.actH (M.actH (M.actH v))) + (-((3 : k) • M.actH (M.actH v)) +
        (-(M.actH v) + (-(M.actH v) + (c • M.actH v + (c • v + (M.actH v + -(M.actH v)))))))) := by
          ac_rfl
    _ = M.actF (M.actE v) + (-(M.actH (M.actH (M.actH v))) + (-((3 : k) • M.actH (M.actH v)) +
        (-(M.actH v) + (-(M.actH v) + (c • M.actH v + c • v))))) := by
          rw [hcancel, add_zero]

private theorem casimir_central (k : Type) [Field k] (c : k) (V : Type) [AddCommGroup V]
    [Module k V] (M : SmithMod k c V) (v : V) :
    casimir M (M.actH v) = M.actH (casimir M v) ∧
    casimir M (M.actE v) = M.actE (casimir M v) ∧
    casimir M (M.actF v) = M.actF (casimir M v) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold casimir
    rw [actH_sub, actH_sub, actH_sub, M.actH_smul]
    have hHEF : M.actH (M.actE (M.actF v)) = M.actE (M.actF (M.actH v)) := by
      rw [M.comm_HE, M.comm_HF, actE_sub, sub_add_cancel]
    rw [hHEF]
  · rw [casimir, casimir_alt]
    rw [actE_sub, actE_sub, actE_sub, M.actE_add, M.actE_add,
        M.actE_smul, M.actE_smul, M.actE_smul, M.actE_smul]
    have h1 : M.actH (M.actE v) = M.actE (M.actH v) + M.actE v := M.comm_HE v
    have h2 : M.actH (M.actH (M.actE v)) =
        M.actE (M.actH (M.actH v)) + (2 : k) • M.actE (M.actH v) + M.actE v := by
      rw [h1, M.actH_add, M.comm_HE, M.comm_HE, two_smul_eq]
      ac_rfl
    have h3 : M.actH (M.actH (M.actH (M.actE v))) =
        M.actE (M.actH (M.actH (M.actH v))) + (3 : k) • M.actE (M.actH (M.actH v)) +
          (3 : k) • M.actE (M.actH v) + M.actE v := by
      rw [h2, M.actH_add, M.actH_add, M.actH_smul, M.comm_HE, M.comm_HE, M.comm_HE,
          two_smul_eq, three_smul_eq, three_smul_eq]
      ac_rfl
    rw [h3, h1, smul_add, three_smul_eq (M.actE (M.actH v)), two_smul_eq (M.actE (M.actH v))]
    simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    have hcancelE : M.actE v + -M.actE v = 0 := add_neg_cancel _
    have hcancelHE : M.actE (M.actH v) + -M.actE (M.actH v) = 0 := add_neg_cancel _
    congr 1
    calc -(M.actE (M.actH (M.actH (M.actH v)))) + (-((3 : k) • M.actE (M.actH (M.actH v))) +
          (-(M.actE (M.actH v)) + (-(M.actE (M.actH v)) + (-(M.actE (M.actH v)) +
            (-(M.actE v) + (M.actE (M.actH v) + (M.actE v +
              (c • M.actE (M.actH v) + c • M.actE v))))))))
        = -(M.actE (M.actH (M.actH (M.actH v)))) + (-((3 : k) • M.actE (M.actH (M.actH v))) +
          (-(M.actE (M.actH v)) + (-(M.actE (M.actH v)) +
            (c • M.actE (M.actH v) + (c • M.actE v +
              ((M.actE (M.actH v) + -M.actE (M.actH v)) + (M.actE v + -M.actE v))))))) := by
          ac_rfl
      _ = -(M.actE (M.actH (M.actH (M.actH v)))) + (-((3 : k) • M.actE (M.actH (M.actH v))) +
          (-(M.actE (M.actH v)) + (-(M.actE (M.actH v)) +
            (c • M.actE (M.actH v) + c • M.actE v)))) := by
          rw [hcancelHE, hcancelE, add_zero, add_zero]
  · rw [casimir_alt, casimir]
    rw [actF_sub, actF_sub, actF_sub, M.actF_smul]
    let x3 := M.actF (M.actH (M.actH (M.actH v)))
    let x2 := M.actF (M.actH (M.actH v))
    let x1 := M.actF (M.actH v)
    let x0 := M.actF v
    have h1 : M.actH (M.actF v) = x1 - x0 := M.comm_HF v
    have h2 : M.actH (M.actH (M.actF v)) = x2 - (x1 + x1) + x0 := by
      rw [h1, actH_sub, M.comm_HF, M.comm_HF]
      simp only [x2, x1, x0, sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    have h3 : M.actH (M.actH (M.actH (M.actF v))) = x3 - (x2 + x2 + x2) + (x1 + x1 + x1) - x0 := by
      rw [h2, M.actH_add, actH_sub, M.actH_add, M.comm_HF, M.comm_HF, M.comm_HF]
      simp only [x3, x2, x1, x0, sub_eq_add_neg, neg_add, neg_neg, add_assoc]
      rw [add_left_comm (M.actF (M.actH v)) (-M.actF (M.actH (M.actH v)))]
    have hpoly :
        M.actH (M.actH (M.actH (M.actF v))) + (3 : k) • M.actH (M.actH (M.actF v)) +
          (2 : k) • M.actH (M.actF v) - c • M.actH (M.actF v) - c • M.actF v =
        x3 - x1 - c • x1 := by
      rw [h3, h2, h1, three_smul_eq, two_smul_eq, smul_sub]
      simp only [x3, x2, x1, x0, sub_eq_add_neg, neg_add, neg_neg, add_assoc]
      have hc2 : x2 + -x2 = 0 := add_neg_cancel _
      have hc1 : x1 + -x1 = 0 := add_neg_cancel _
      have hc0 : x0 + -x0 = 0 := add_neg_cancel _
      have hcc : c • x0 + -(c • x0) = 0 := add_neg_cancel _
      calc x3 + (-x2 + (-x2 + (-x2 + (x1 + (x1 + (x1 + (-x0 +
            (x2 + (-x1 + (-x1 + (x0 + (x2 + (-x1 + (-x1 + (x0 +
            (x2 + (-x1 + (-x1 + (x0 + (x1 + (-x0 + (x1 + (-x0 +
            (-(c • x1) + (c • x0 + -(c • x0))))))))))))))))))))))))))
          = x3 + (-x1 + (-(c • x1) +
            ((x2 + -x2) + ((x2 + -x2) + ((x2 + -x2) +
            ((x1 + -x1) + ((x1 + -x1) + ((x1 + -x1) + ((x1 + -x1) + ((x1 + -x1) +
            ((x0 + -x0) + ((x0 + -x0) + ((x0 + -x0) + (c • x0 + -(c • x0))))))))))))))) := by ac_rfl
        _ = x3 + (-x1 + -(c • x1)) := by
            rw [hc2, hc1, hc0, hcc]
            simp only [add_zero]
    rw [hpoly]

/-! ### Part 2: Finite sums, linear independence, and Steinitz exchange -/

private theorem finSum_zero {V : Type} [AddCommGroup V] :
    ∀ {n : Nat}, finSum (fun _ : Fin n => (0 : V)) = 0
  | 0 => rfl
  | _ + 1 => by
      simp only [finSum, zero_add]
      exact finSum_zero

private theorem finSum_add {V : Type} [AddCommGroup V] :
    ∀ {n : Nat} (f g : Fin n → V),
      finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => (add_zero 0).symm
  | _ + 1, f, g => by
      simp only [finSum]
      rw [finSum_add (fun i => f i.succ) (fun i => g i.succ)]
      ac_rfl

private theorem finSum_smul {k V : Type} [Field k] [AddCommGroup V] [Module k V] :
    ∀ {n : Nat} (a : k) (f : Fin n → V),
      finSum (fun i => a • f i) = a • finSum f
  | 0, a, _ => (smul_zero a).symm
  | _ + 1, a, f => by
      simp only [finSum, smul_add]
      rw [finSum_smul a (fun i => f i.succ)]

private theorem finSum_actH {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) :
    ∀ {n : Nat} (f : Fin n → V),
      M.actH (finSum f) = finSum (fun i => M.actH (f i))
  | 0, _ => actH_zero M
  | _ + 1, f => by
      simp only [finSum, M.actH_add]
      rw [finSum_actH M (fun i => f i.succ)]

private theorem finSum_single {V : Type} [AddCommGroup V] :
    ∀ {n : Nat} (j : Fin n) (f : Fin n → V),
      (∀ i : Fin n, i ≠ j → f i = 0) →
      finSum f = f j
  | 0, j, _, _ => Fin.elim0 j
  | m + 1, j, f, h => by
      refine Fin.cases (motive := fun j => (∀ i : Fin (m + 1), i ≠ j → f i = 0) → finSum f = f j) ?_ ?_ j h
      · intro h0
        simp only [finSum]
        have hrest : finSum (fun i : Fin m => f i.succ) = 0 := by
          have heq : (fun i : Fin m => f i.succ) = fun _ => (0 : V) :=
            funext fun i => h0 i.succ (Fin.succ_ne_zero i)
          rw [heq, finSum_zero]
        rw [hrest, add_zero]
      · intro j' hj'
        simp only [finSum]
        have h0 : f 0 = 0 := hj' 0 (Fin.succ_ne_zero j').symm
        rw [h0, zero_add]
        exact finSum_single j' (fun i => f i.succ) (fun i hi => hj' i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

private def LinearIndep {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {n : Nat} (u : Fin n → V) : Prop :=
  ∀ a : Fin n → k, finSum (fun i => a i • u i) = 0 → ∀ i : Fin n, a i = 0

private def swap0 {n : Nat} (j₀ : Fin (n + 1)) (i : Fin (n + 1)) : Fin (n + 1) :=
  if i = 0 then j₀ else if i = j₀ then 0 else i

private theorem swap0_invol {n : Nat} (j₀ i : Fin (n + 1)) :
    swap0 j₀ (swap0 j₀ i) = i := by
  unfold swap0
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j₀ = 0
    · simp [hj0]
    · simp [hj0]
  · by_cases hij : i = j₀
    · subst hij
      simp [hi0]
    · simp [hi0, hij]

private theorem swap0_finSum {V : Type} [AddCommGroup V] {n : Nat} (j₀ : Fin (n + 1))
    (f : Fin (n + 1) → V) :
    finSum (fun i => f (swap0 j₀ i)) = finSum f := by
  by_cases hj0 : j₀ = 0
  · subst hj0
    have hsw : ∀ i : Fin (n + 1), swap0 0 i = i := by
      intro i; unfold swap0; split <;> simp_all
    simp only [hsw]
  · have hexk : ∃ k : Fin n, j₀ = k.succ :=
      ⟨⟨j₀.1 - 1, by
        have hpos : 0 < j₀.1 := Nat.pos_of_ne_zero (fun h0 => hj0 (Fin.ext h0))
        omega⟩, Fin.ext (by
        have hpos : 0 < j₀.1 := Nat.pos_of_ne_zero (fun h0 => hj0 (Fin.ext h0))
        show j₀.1 = (j₀.1 - 1) + 1
        omega)⟩
    rcases hexk with ⟨k, rfl⟩
    have hsplit : ∀ (g : Fin (n + 1) → V) (r : Fin n),
        finSum g = g 0 + g r.succ +
          finSum (fun i : Fin n => if i = r then 0 else g i.succ) := by
      intro g r
      simp only [finSum]
      have hsub : ∀ {m : Nat} (h : Fin m → V) (r : Fin m),
          finSum h = h r + finSum (fun i : Fin m => if i = r then 0 else h i) := by
        intro m
        induction m with
        | zero => intro _ r; exact Fin.elim0 r
        | succ m ih =>
            intro h r
            refine Fin.cases ?_ ?_ r
            · simp only [finSum, ↓reduceIte, zero_add]
              congr 1
            · intro r'
              simp only [finSum]
              rw [if_neg (Fin.succ_ne_zero r').symm]
              rw [ih (fun i => h i.succ) r']
              have hfun : (fun i : Fin m => if i.succ = r'.succ then 0 else h i.succ) =
                  fun i => if i = r' then 0 else h i.succ :=
                funext fun i => by
                  by_cases h' : i = r'
                  · simp [h']
                  · have hne : i.succ ≠ r'.succ := fun heq => h' (Fin.succ_inj.mp heq)
                    simp [h', hne]
              rw [hfun]
              ac_rfl
      rw [hsub (fun i => g i.succ) r]
      ac_rfl
    rw [hsplit f k, hsplit (fun i => f (swap0 k.succ i)) k]
    have h0 : swap0 k.succ 0 = k.succ := by unfold swap0; simp
    have hk : swap0 k.succ k.succ = 0 := by unfold swap0; simp [Fin.succ_ne_zero]
    rw [h0, hk]
    have hrest :
        (fun i : Fin n => if i = k then (0 : V) else f (swap0 k.succ i.succ)) =
        (fun i : Fin n => if i = k then (0 : V) else f i.succ) := by
      funext i
      by_cases hik : i = k
      · simp [hik]
      · have hne : i.succ ≠ k.succ := fun heq => hik (Fin.succ_inj.mp heq)
        have hsw : swap0 k.succ i.succ = i.succ := by
          unfold swap0
          simp [Fin.succ_ne_zero, hne]
        simp [hik, hsw]
    rw [hrest]
    ac_rfl

private theorem find_nonzero_coeff {k : Type} [Field k] :
    ∀ {n : Nat} (c : Fin n → k), (∀ i, c i = 0) ∨ ∃ j, c j ≠ 0
  | 0, _ => Or.inl (fun i => Fin.elim0 i)
  | _ + 1, c => by
      by_cases h0 : c 0 = 0
      · rcases find_nonzero_coeff (fun i => c i.succ) with hall | ⟨j, hj⟩
        · refine Or.inl (fun i => Fin.cases h0 hall i)
        · exact Or.inr ⟨j.succ, hj⟩
      · exact Or.inr ⟨0, h0⟩

/-- Steinitz exchange bound: if `V` is spanned by `m` vectors, any linearly independent
family in `V` has size at most `m`. -/
private theorem steinitz_bound {k V : Type} [Field k] [AddCommGroup V] [Module k V] :
    ∀ {m n : Nat} (b : Fin m → V) (u : Fin n → V),
      (∀ j : Fin n, ∃ a : Fin m → k, u j = finSum (fun i => a i • b i)) →
      LinearIndep (k := k) u →
      n ≤ m
  | 0, 0, _, _, _, _ => Nat.le_refl 0
  | 0, _ + 1, _, u, hspan, hind => by
      rcases hspan 0 with ⟨a, ha⟩
      simp only [finSum] at ha
      have hcoeff : ∀ i : Fin (_ + 1), (if i = 0 then (1 : k) else 0) = 0 :=
        hind (fun i => if i = 0 then (1 : k) else 0) (by
          rw [finSum_single 0]
          · simp [ha]
          · intro i hi; simp [hi])
      have h10 : (1 : k) = 0 := by simpa using hcoeff 0
      exact absurd h10 one_ne_zero
  | m + 1, 0, _, _, _, _ => Nat.zero_le (m + 1)
  | m + 1, n + 1, b, u, hspan, hind => by
      have hsplit : ∀ j : Fin (n + 1),
          ∃ (c0 : k) (crest : Fin m → k),
            u j = c0 • b 0 + finSum (fun i => crest i • b i.succ) := by
        intro j
        rcases hspan j with ⟨a, ha⟩
        exact ⟨a 0, fun i => a i.succ, ha⟩
      let c0 : Fin (n + 1) → k := fun j => (hsplit j).choose
      let crest : Fin (n + 1) → Fin m → k := fun j => (hsplit j).choose_spec.choose
      have hdecomp : ∀ j : Fin (n + 1),
          u j = c0 j • b 0 + finSum (fun i => crest j i • b i.succ) :=
        fun j => (hsplit j).choose_spec.choose_spec
      rcases find_nonzero_coeff c0 with hall0 | ⟨j₀, hj₀⟩
      · have hspan' : ∀ j : Fin (n + 1), ∃ a : Fin m → k, u j = finSum (fun i => a i • b i.succ) := by
          intro j
          refine ⟨crest j, ?_⟩
          rw [hdecomp j, hall0 j, zero_smul, zero_add]
        exact Nat.le_succ_of_le (steinitz_bound (fun i => b i.succ) u hspan' hind)
      · let uSw : Fin (n + 1) → V := fun i => u (swap0 j₀ i)
        let cSw : Fin (n + 1) → k := fun i => c0 (swap0 j₀ i)
        let rSw : Fin (n + 1) → Fin m → k := fun i => crest (swap0 j₀ i)
        have hcSw0 : cSw 0 ≠ 0 := by
          have : swap0 j₀ 0 = j₀ := by unfold swap0; simp
          simpa [cSw, this] using hj₀
        have hindSw : LinearIndep (k := k) uSw := by
          intro a ha i
          have ha' : finSum (fun t => a (swap0 j₀ t) • u t) = 0 := by
            have h := swap0_finSum j₀ (fun t => a (swap0 j₀ t) • u t)
            simp only [swap0_invol] at h
            rw [← h]
            exact ha
          have h0 := hind (fun t => a (swap0 j₀ t)) ha' (swap0 j₀ i)
          simpa [swap0_invol] using h0
        let u' : Fin n → V := fun j => uSw j.succ - (cSw j.succ * (cSw 0)⁻¹) • uSw 0
        have hspan' : ∀ j : Fin n, ∃ a : Fin m → k, u' j = finSum (fun i => a i • b i.succ) := by
          intro j
          refine ⟨fun i => rSw j.succ i - (cSw j.succ * (cSw 0)⁻¹) * rSw 0 i, ?_⟩
          have hd1 : uSw j.succ = cSw j.succ • b 0 + finSum (fun i => rSw j.succ i • b i.succ) :=
            hdecomp (swap0 j₀ j.succ)
          have hd0 : uSw 0 = cSw 0 • b 0 + finSum (fun i => rSw 0 i • b i.succ) :=
            hdecomp (swap0 j₀ 0)
          simp only [u', hd1, hd0, smul_add, ← finSum_smul]
          have hcCancel : (cSw j.succ * (cSw 0)⁻¹) • (cSw 0 • b 0) = cSw j.succ • b 0 := by
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ hcSw0, mul_one]
          rw [hcCancel]
          have hsub : ∀ x y z : V, (x + y) - (x + z) = y - z := by
            intro x y z
            rw [sub_eq_add_neg, neg_add]
            calc x + y + (-x + -z) = (x + -x) + (y + -z) := by ac_rfl
              _ = y - z := by rw [add_neg_cancel, zero_add, ← sub_eq_add_neg]
          rw [hsub]
          have hfinSub :
              finSum (fun i => (rSw j.succ i - cSw j.succ * (cSw 0)⁻¹ * rSw 0 i) • b i.succ) =
              finSum (fun i => rSw j.succ i • b i.succ) -
                finSum (fun i => (cSw j.succ * (cSw 0)⁻¹) • (rSw 0 i • b i.succ)) := by
            have hpoint :
                (fun i => (rSw j.succ i - cSw j.succ * (cSw 0)⁻¹ * rSw 0 i) • b i.succ) =
                (fun i => rSw j.succ i • b i.succ +
                  -((cSw j.succ * (cSw 0)⁻¹) • (rSw 0 i • b i.succ))) := by
              funext i
              rw [sub_smul, smul_smul, sub_eq_add_neg]
            rw [hpoint, finSum_add, sub_eq_add_neg]
            congr 1
            have hneg : ∀ {p : Nat} (g : Fin p → V), finSum (fun i => -g i) = -finSum g := by
              intro p
              induction p with
              | zero => intro _; exact neg_zero.symm
              | succ p ih =>
                  intro g
                  simp only [finSum, neg_add]
                  rw [ih (fun i => g i.succ)]
            exact hneg _
          exact hfinSub.symm
        have hind' : LinearIndep (k := k) u' := by
          intro a ha
          let a0 : k := -finSum (fun j => a j * (cSw j.succ * (cSw 0)⁻¹))
          let aExt : Fin (n + 1) → k := Fin.cases a0 a
          have hsum : finSum (fun i => aExt i • uSw i) = 0 := by
            simp only [finSum, aExt, Fin.cases_zero, Fin.cases_succ]
            have hexp : finSum (fun j => a j • u' j) =
                a0 • uSw 0 + finSum (fun j => a j • uSw j.succ) := by
              have hpoint : (fun j => a j • u' j) =
                  (fun j => a j • uSw j.succ + -(a j * (cSw j.succ * (cSw 0)⁻¹)) • uSw 0) := by
                funext j
                dsimp only [u']
                rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
              rw [hpoint, finSum_add]
              have hpull : ∀ {p : Nat} (f : Fin p → k) (w : V),
                  finSum (fun j => f j • w) = finSum f • w := by
                intro p
                induction p with
                | zero => intro _ w; simp only [finSum, zero_smul]
                | succ p ih =>
                    intro f w
                    simp only [finSum, add_smul]
                    rw [ih (fun j => f j.succ) w]
              have hnegsum :
                  finSum (fun j => -(a j * (cSw j.succ * (cSw 0)⁻¹)) • uSw 0) = a0 • uSw 0 := by
                rw [hpull]
                congr 1
                have hneg : ∀ {p : Nat} (g : Fin p → k), finSum (fun i => -g i) = -finSum g := by
                  intro p
                  induction p with
                  | zero => intro _; exact neg_zero.symm
                  | succ p ih =>
                      intro g
                      simp only [finSum, neg_add]
                      rw [ih (fun i => g i.succ)]
                exact hneg _
              rw [hnegsum, add_comm]
            rw [← hexp]
            exact ha
          intro j
          simpa [aExt] using hindSw aExt hsum j.succ
        exact Nat.succ_le_succ (steinitz_bound (fun i => b i.succ) u' hspan' hind')

/-- Eigenvectors of `H` with pairwise distinct eigenvalues are linearly independent. -/
private theorem eigenvectors_linearIndep {k : Type} {c : k} {V : Type} [Field k]
    [AddCommGroup V] [Module k V] (M : SmithMod k c V) :
    ∀ {n : Nat} (u : Fin n → V) (lam : Fin n → k),
      (∀ i, u i ≠ 0) →
      (∀ i, M.actH (u i) = lam i • u i) →
      (∀ i j, i ≠ j → lam i ≠ lam j) →
      LinearIndep (k := k) u
  | 0, _, _, _, _, _ => fun _ _ i => Fin.elim0 i
  | m + 1, u, lam, hne, heig, hdist => by
      intro a hsum
      have hHsum : finSum (fun i => (a i * lam i) • u i) = 0 := by
        have h := congrArg M.actH hsum
        rw [actH_zero, finSum_actH] at h
        have hpt : (fun i => M.actH (a i • u i)) = fun i => (a i * lam i) • u i := by
          funext i
          rw [M.actH_smul, heig i, smul_smul]
        rwa [hpt] at h
      have hdiff : finSum (fun i => (a i.succ * (lam i.succ - lam 0)) • u i.succ) = 0 := by
        have hsub : finSum (fun i => (a i * lam i) • u i) -
            lam 0 • finSum (fun i => a i • u i) = 0 := by
          rw [hHsum, hsum, smul_zero, sub_self]
        simp only [finSum, smul_add, ← finSum_smul] at hsub
        have h0cancel : (a 0 * lam 0) • u 0 = lam 0 • (a 0 • u 0) := by
          rw [smul_smul, mul_comm]
        rw [h0cancel] at hsub
        have hrm : ∀ x y z : V, (x + y) - (x + z) = y - z := by
          intro x y z
          rw [sub_eq_add_neg, neg_add]
          calc x + y + (-x + -z) = (x + -x) + (y + -z) := by ac_rfl
            _ = y - z := by rw [add_neg_cancel, zero_add, ← sub_eq_add_neg]
        rw [hrm] at hsub
        have hcomb :
            finSum (fun i => (a i.succ * (lam i.succ - lam 0)) • u i.succ) =
            finSum (fun i => (a i.succ * lam i.succ) • u i.succ) -
              finSum (fun i => lam 0 • (a i.succ • u i.succ)) := by
          have hpt :
              (fun i : Fin m => (a i.succ * (lam i.succ - lam 0)) • u i.succ) =
              (fun i : Fin m => (a i.succ * lam i.succ) • u i.succ + -(lam 0 • (a i.succ • u i.succ))) := by
            funext i
            rw [mul_sub, sub_smul, smul_smul, mul_comm (lam 0), sub_eq_add_neg]
          rw [hpt, finSum_add, sub_eq_add_neg]
          congr 1
          have hneg : ∀ {p : Nat} (g : Fin p → V), finSum (fun i => -g i) = -finSum g := by
            intro p
            induction p with
            | zero => intro _; exact neg_zero.symm
            | succ p ih =>
                intro g
                simp only [finSum, neg_add]
                rw [ih (fun i => g i.succ)]
          exact hneg _
        rw [hcomb]
        exact hsub
      have hih := eigenvectors_linearIndep M (fun i => u i.succ) (fun i => lam i.succ)
        (fun i => hne i.succ) (fun i => heig i.succ)
        (fun i j hij => hdist i.succ j.succ (fun heq => hij (Fin.succ_inj.mp heq)))
        (fun i => a i.succ * (lam i.succ - lam 0)) hdiff
      have hsucc0 : ∀ i : Fin m, a i.succ = 0 := by
        intro i
        have hprod := hih i
        have hlamNe : lam i.succ - lam 0 ≠ 0 :=
          sub_ne_zero.mpr (hdist i.succ 0 (Fin.succ_ne_zero i))
        exact (mul_eq_zero.mp hprod).resolve_right hlamNe
      have ha0 : a 0 = 0 := by
        simp only [finSum] at hsum
        have hrest : finSum (fun i => a i.succ • u i.succ) = 0 := by
          have heq : (fun i : Fin m => a i.succ • u i.succ) = fun _ => (0 : V) :=
            funext fun i => by rw [hsucc0 i, zero_smul]
          rw [heq, finSum_zero]
        rw [hrest, add_zero] at hsum
        exact smul_eq_zero_left hsum (hne 0)
      intro i
      exact Fin.cases ha0 hsucc0 i

/-! ### Part 3: Classification of finite-dimensional irreps at trivial central character -/

private def iterE {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) : Nat → V → V
  | 0, v => v
  | r + 1, v => M.actE (iterE M r v)

private def iterF {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) : Nat → V → V
  | 0, v => v
  | r + 1, v => M.actF (iterF M r v)

private theorem iterE_weight {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) (lam : k) (v : V) (hv : M.actH v = lam • v) :
    ∀ r : Nat, M.actH (iterE M r v) = (lam + (r : k)) • iterE M r v
  | 0 => by simpa [iterE] using hv
  | r + 1 => by
      simp only [iterE]
      rw [M.comm_HE, iterE_weight M lam v hv r, M.actE_smul, Nat.cast_succ, ← add_assoc,
          add_smul (lam + (r : k)) 1, one_smul]

private theorem iterF_weight {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) (lam : k) (v : V) (hv : M.actH v = lam • v) :
    ∀ r : Nat, M.actH (iterF M r v) = (lam - (r : k)) • iterF M r v
  | 0 => by simpa [iterF] using hv
  | r + 1 => by
      simp only [iterF]
      rw [M.comm_HF, iterF_weight M lam v hv r, M.actF_smul, Nat.cast_succ,
          sub_add_eq_sub_sub, sub_smul (lam - (r : k)) 1, one_smul]

private theorem nat_cast_inj_charZero {k : Type} [Field k] (hchar : FieldCharZero k)
    {a b : Nat} (h : (a : k) = (b : k)) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · rcases Nat.exists_eq_add_of_lt hlt with ⟨d, rfl⟩
    have hdiff : ((d + 1 : Nat) : k) = 0 := by
      have hcast : ((a + d + 1 : Nat) : k) = (a : k) + ((d + 1 : Nat) : k) := by
        rw [Nat.add_assoc, Nat.cast_add]
      rw [hcast] at h
      have hsub := congrArg (fun t => t - (a : k)) h.symm
      simpa using hsub
    exact absurd hdiff (hchar d)
  · exact heq
  · rcases Nat.exists_eq_add_of_lt hgt with ⟨d, rfl⟩
    have hdiff : ((d + 1 : Nat) : k) = 0 := by
      have hcast : ((b + d + 1 : Nat) : k) = (b : k) + ((d + 1 : Nat) : k) := by
        rw [Nat.add_assoc, Nat.cast_add]
      rw [hcast] at h
      have hsub := congrArg (fun t => t - (b : k)) h
      simpa using hsub
    exact absurd hdiff (hchar d)

private theorem find_zero_in_fin {V : Type} [AddCommGroup V] :
    ∀ {p : Nat} (g : Nat → V), ¬ (∀ i : Fin p, g i.1 ≠ 0) →
      ∃ r : Nat, r < p ∧ g r = 0
  | 0, _, hnot => absurd (fun i => Fin.elim0 i) hnot
  | p + 1, g, hnot => by
      by_cases hp : g p = 0
      · exact ⟨p, Nat.lt_succ_self p, hp⟩
      · have hnot' : ¬ (∀ i : Fin p, g i.1 ≠ 0) := by
          intro hall
          apply hnot
          intro i
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.2) with hlt | heq
          · exact hall ⟨i.1, hlt⟩
          · simpa [heq] using hp
        rcases find_zero_in_fin g hnot' with ⟨r, hr, hgr⟩
        exact ⟨r, Nat.lt_succ_of_lt hr, hgr⟩

private theorem find_first_zero {V : Type} [AddCommGroup V] (f : Nat → V) :
    ∀ n : Nat, (∃ r : Nat, r ≤ n ∧ f r = 0) → f 0 ≠ 0 →
      ∃ r : Nat, r < n ∧ f r ≠ 0 ∧ f (r + 1) = 0
  | 0, ⟨r, hr, hfr⟩, h0 => by
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hr0
      exact absurd hfr h0
  | n + 1, ⟨r, hr, hfr⟩, h0 => by
      by_cases hprev : ∃ s : Nat, s ≤ n ∧ f s = 0
      · rcases find_first_zero f n hprev h0 with ⟨s, hs, hfs, hfs1⟩
        exact ⟨s, Nat.lt_succ_of_lt hs, hfs, hfs1⟩
      · have hr_eq : r = n + 1 := by
          rcases Nat.eq_or_lt_of_le hr with heq | hlt
          · exact heq
          · exact absurd ⟨r, Nat.le_of_lt_succ hlt, hfr⟩ hprev
        subst hr_eq
        have hfn : f n ≠ 0 := fun hfn0 => hprev ⟨n, Nat.le_refl n, hfn0⟩
        exact ⟨n, Nat.lt_succ_self n, hfn, hfr⟩

private theorem trivial_EF_on_eigenvector {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k 0 V) (hTriv : HasTrivialCentralChar M) {lam : k} {v : V}
    (hv : M.actH v = lam • v) :
    M.actE (M.actF v) = cubicQ lam • v := by
  have hcas := hTriv v
  unfold casimir at hcas
  rw [zero_smul, sub_zero, sub_eq_zero] at hcas
  rw [hcas, hv, M.actH_smul, hv, M.actH_smul, M.actH_smul, hv, smul_smul, smul_smul, ← sub_smul]
  rfl

private theorem trivial_FE_on_eigenvector {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k 0 V) (hTriv : HasTrivialCentralChar M) {lam : k} {v : V}
    (hv : M.actH v = lam • v) :
    M.actF (M.actE v) = cubicQ (lam + 1) • v := by
  have hEF := trivial_EF_on_eigenvector M hTriv hv
  have hcomm := M.comm_EF v
  rw [zero_smul, add_zero, hEF, hv, M.actH_smul, hv] at hcomm
  rw [smul_smul lam lam v] at hcomm
  have hFE : M.actF (M.actE v) =
      cubicQ lam • v + (3 : k) • ((lam * lam) • v) + (3 : k) • (lam • v) := by
    have h1 := congrArg (fun t => t + M.actF (M.actE v)) hcomm
    rw [sub_add_cancel] at h1
    have h2 := congrArg (fun t => t + (3 : k) • ((lam * lam) • v) + (3 : k) • (lam • v)) h1
    symm
    rw [h2]
    simp only [sub_eq_add_neg, add_assoc]
    calc -((3 : k) • ((lam * lam) • v)) + (-((3 : k) • (lam • v)) +
          (M.actF (M.actE v) + ((3 : k) • ((lam * lam) • v) + (3 : k) • (lam • v))))
        = M.actF (M.actE v) +
          ((-((3 : k) • ((lam * lam) • v)) + (3 : k) • ((lam * lam) • v)) +
          (-((3 : k) • (lam • v)) + (3 : k) • (lam • v))) := by ac_rfl
      _ = M.actF (M.actE v) := by rw [neg_add_cancel, neg_add_cancel, add_zero, add_zero]
  rw [hFE, smul_smul, smul_smul, ← add_smul, ← add_smul]
  congr 1
  unfold cubicQ
  have h3 : (3 : k) = 1 + 1 + 1 := by
    rw [← Nat.cast_ofNat (n := 3), Nat.cast_succ, Nat.cast_succ, Nat.cast_one]
  rw [h3]
  simp only [add_mul, mul_add, one_mul, mul_one, sub_eq_add_neg, neg_add, add_assoc]
  have h1c : ∀ a : k, a + (1 + (-lam + -1)) = a + -lam := by
    intro a
    calc a + (1 + (-lam + -1)) = a + (-lam + (1 + -1)) := by ac_rfl
      _ = a + -lam := by rw [add_neg_cancel, add_zero]
  have hrhs :
      lam * lam * lam + (lam * lam + (lam * lam + (lam + (lam * lam +
        (lam + (lam + (1 + (-lam + -1)))))))) =
      lam * lam * lam + (lam * lam + (lam * lam + (lam + (lam * lam +
        (lam + (lam + -lam)))))) :=
    congrArg (fun t => lam * lam * lam + (lam * lam + (lam * lam + (lam + (lam * lam + (lam + t)))))) (h1c lam)
  rw [hrhs]
  ac_rfl

private theorem cubicQ_factor {k : Type} [Field k] (x : k) :
    cubicQ x = (x + 1) * x * (x - 1) := by
  unfold cubicQ
  rw [add_mul, one_mul, mul_sub, mul_one, add_mul, sub_eq_add_neg, sub_eq_add_neg, neg_add]
  calc x * x * x + -x
      = x * x * x + (-x + (x * x + -(x * x))) := by rw [add_neg_cancel, add_zero]
    _ = x * x * x + x * x + (-(x * x) + -x) := by ac_rfl

private theorem cubicQ_eq_zero {k : Type} [Field k] {x : k} (h : cubicQ x = 0) :
    x = -1 ∨ x = 0 ∨ x = 1 := by
  rw [cubicQ_factor] at h
  rcases mul_eq_zero.mp h with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (eq_neg_of_add_eq_zero_left h1)
    · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

private theorem cubicQ_neg_ge2_ne_zero {k : Type} [Field k] (hchar : FieldCharZero k) (j : Nat) :
    cubicQ (-((j + 2 : Nat) : k)) ≠ 0 := by
  rw [cubicQ_factor]
  have h1 : -((j + 2 : Nat) : k) + 1 = -((j + 1 : Nat) : k) := by
    rw [Nat.cast_succ (j + 1), neg_add, add_assoc, neg_add_cancel, add_zero]
  have h3 : -((j + 2 : Nat) : k) - 1 = -((j + 3 : Nat) : k) := by
    rw [Nat.cast_succ (j + 2), neg_add, sub_eq_add_neg]
  rw [h1, h3]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hchar j)) (neg_ne_zero.mpr (hchar (j + 1))))
    (neg_ne_zero.mpr (hchar (j + 2)))

private theorem cubicQ_pos_ge2_ne_zero {k : Type} [Field k] (hchar : FieldCharZero k) (j : Nat) :
    cubicQ ((j + 2 : Nat) : k) ≠ 0 := by
  rw [cubicQ_factor]
  have h1 : ((j + 2 : Nat) : k) + 1 = ((j + 3 : Nat) : k) := (Nat.cast_succ (j + 2)).symm
  have h3 : ((j + 2 : Nat) : k) - 1 = ((j + 1 : Nat) : k) := by
    rw [Nat.cast_succ (j + 1), add_sub_cancel_right]
  rw [h1, h3]
  exact mul_ne_zero (mul_ne_zero (hchar (j + 2)) (hchar (j + 1))) (hchar j)

private theorem no_hwv_neg2 {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (hchar : FieldCharZero k) (M : SmithMod k 0 V)
    (hTriv : HasTrivialCentralChar M) (hFin : IsFiniteDim k V)
    {w : V} (hH : M.actH w = (-2 : k) • w) :
    w = 0 := by
  by_cases hw : w = 0
  · exact hw
  · exfalso
    rcases hFin with ⟨m, b, hspan⟩
    have hex0 : ∃ r : Nat, r ≤ m ∧ iterF M r w = 0 := by
      by_cases h : ∀ i : Fin (m + 1), iterF M i.1 w ≠ 0
      · have hdist : ∀ i j : Fin (m + 1), i ≠ j →
            (-2 : k) - (i.1 : k) ≠ (-2 : k) - (j.1 : k) := by
          intro i j hij heq
          have heq' : (i.1 : k) = (j.1 : k) := by
            have h1 := congrArg (fun t => (-2 : k) - t) heq
            simpa using h1
          exact hij (Fin.ext (nat_cast_inj_charZero hchar heq'))
        have hind := eigenvectors_linearIndep M (fun i : Fin (m + 1) => iterF M i.1 w)
          (fun i : Fin (m + 1) => (-2 : k) - (i.1 : k)) h
          (fun i => iterF_weight M (-2 : k) w hH i.1) hdist
        have hle := steinitz_bound b (fun i : Fin (m + 1) => iterF M i.1 w)
          (fun j => hspan (iterF M j.1 w)) hind
        exact absurd hle (Nat.not_succ_le_self m)
      · rcases find_zero_in_fin (fun r => iterF M r w) h with ⟨r, hr, hfr⟩
        exact ⟨r, Nat.le_of_lt_succ hr, hfr⟩
    rcases find_first_zero (fun r => iterF M r w) m hex0 hw with ⟨d, _, hfd_ne, hfd1⟩
    have hE_step : M.actE (iterF M (d + 1) w) = cubicQ ((-2 : k) - (d : k)) • iterF M d w := by
      simp only [iterF]
      exact trivial_EF_on_eigenvector M hTriv (iterF_weight M (-2 : k) w hH d)
    rw [hfd1, actE_zero] at hE_step
    have hq0 : cubicQ ((-2 : k) - (d : k)) = 0 :=
      smul_eq_zero_left hE_step.symm hfd_ne
    have hneg2 : (-2 : k) - (d : k) = -((d + 2 : Nat) : k) := by
      rw [Nat.cast_add, Nat.cast_ofNat, neg_add, sub_eq_add_neg, add_comm]
    rw [hneg2] at hq0
    exact cubicQ_neg_ge2_ne_zero hchar d hq0

private theorem irrepNeg1_props (k : Type) [Field k] :
    HasTrivialCentralChar (irrepNeg1 k) ∧
    IsIrreducible (irrepNeg1 k) ∧
    IsFiniteDim k k := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    unfold casimir irrepNeg1
    change (0 : k) - (((-1 : k) * ((-1 : k) * ((-1 : k) * v))) - ((-1 : k) * v) - (0 : k) * ((-1 : k) * v)) = 0
    rw [zero_mul, sub_zero, neg_one_mul, neg_one_mul, neg_neg, neg_one_mul, sub_self, sub_self]
  · refine ⟨⟨1, one_ne_zero⟩, ?_⟩
    intro S hS
    by_cases h1 : S 1
    · exact Or.inr (fun v => by simpa [mul_one] using hS.2.2.1 v 1 h1)
    · refine Or.inl (fun v hv => ?_)
      by_cases hv0 : v = 0
      · exact hv0
      · exfalso
        have h1' : S 1 := by
          have h := hS.2.2.1 v⁻¹ v hv
          simpa [inv_mul_cancel₀ hv0] using h
        exact h1 h1'
  · refine ⟨1, fun _ => (1 : k), fun v => ⟨fun _ => v, ?_⟩⟩
    simp [finSum]

private theorem irrepZero_props (k : Type) [Field k] :
    HasTrivialCentralChar (irrepZero k) ∧
    IsIrreducible (irrepZero k) := by
  refine ⟨?_, ?_⟩
  · intro v
    unfold casimir irrepZero
    simp
  · refine ⟨⟨1, one_ne_zero⟩, ?_⟩
    intro S hS
    by_cases h1 : S 1
    · exact Or.inr (fun v => by simpa [mul_one] using hS.2.2.1 v 1 h1)
    · refine Or.inl (fun v hv => ?_)
      by_cases hv0 : v = 0
      · exact hv0
      · exfalso
        have h1' : S 1 := by
          have h := hS.2.2.1 v⁻¹ v hv
          simpa [inv_mul_cancel₀ hv0] using h
        exact h1 h1'

private theorem irrepNeg1_not_iso_irrepZero (k : Type) [Field k] :
    ¬ IsIso (irrepNeg1 k) (irrepZero k) := by
  rintro ⟨f, g, hgf, _, _, hsmul, hH, _, _⟩
  have hf0 : f 0 = 0 := by
    have h := hsmul 0 0
    rw [zero_smul, zero_smul] at h
    exact h
  have hfneg1 : f (-1) = 0 := by
    have h := hH 1
    simpa [irrepNeg1, irrepZero] using h
  have heq : (-1 : k) = 0 := by
    calc (-1 : k) = g (f (-1)) := (hgf (-1)).symm
      _ = g 0 := by rw [hfneg1]
      _ = g (f 0) := by rw [hf0]
      _ = 0 := hgf 0
  exact neg_ne_zero.mpr one_ne_zero heq

private theorem iso_of_span_1d_neg1 {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k 0 V) (v₀ : V) (hv₀ : v₀ ≠ 0)
    (hH : M.actH v₀ = (-1 : k) • v₀) (hE : M.actE v₀ = 0) (hF : M.actF v₀ = 0)
    (hSpan : ∀ w : V, ∃ a : k, w = a • v₀) :
    IsIso M (irrepNeg1 k) := by
  let f : V → k := fun w => (hSpan w).choose
  have hf : ∀ w : V, w = f w • v₀ := fun w => (hSpan w).choose_spec
  have hf_uniq : ∀ (a : k) (w : V), w = a • v₀ → f w = a := by
    intro a w hw
    have heq : f w • v₀ = a • v₀ := (hf w).symm.trans hw
    have hsub : (f w - a) • v₀ = 0 := by rw [sub_smul, heq, sub_self]
    exact sub_eq_zero.mp (smul_eq_zero_left hsub hv₀)
  refine ⟨f, fun a => a • v₀, fun v => (hf v).symm, fun a => hf_uniq a (a • v₀) rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    exact hf_uniq (f u + f v) (u + v) (by rw [add_smul, ← hf u, ← hf v])
  · intro a v
    exact hf_uniq (a * f v) (a • v) (by rw [mul_smul, ← hf v])
  · intro v
    exact hf_uniq ((-1 : k) * f v) (M.actH v) (by
      conv_lhs => rw [hf v]
      rw [M.actH_smul, hH, smul_smul, mul_comm])
  · intro v
    exact hf_uniq 0 (M.actE v) (by
      conv_lhs => rw [hf v]
      rw [M.actE_smul, hE, smul_zero, zero_smul])
  · intro v
    exact hf_uniq 0 (M.actF v) (by
      conv_lhs => rw [hf v]
      rw [M.actF_smul, hF, smul_zero, zero_smul])

private theorem iso_of_span_1d_zero {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k 0 V) (v₀ : V) (hv₀ : v₀ ≠ 0)
    (hH : M.actH v₀ = 0) (hE : M.actE v₀ = 0) (hF : M.actF v₀ = 0)
    (hSpan : ∀ w : V, ∃ a : k, w = a • v₀) :
    IsIso M (irrepZero k) := by
  let f : V → k := fun w => (hSpan w).choose
  have hf : ∀ w : V, w = f w • v₀ := fun w => (hSpan w).choose_spec
  have hf_uniq : ∀ (a : k) (w : V), w = a • v₀ → f w = a := by
    intro a w hw
    have heq : f w • v₀ = a • v₀ := (hf w).symm.trans hw
    have hsub : (f w - a) • v₀ = 0 := by rw [sub_smul, heq, sub_self]
    exact sub_eq_zero.mp (smul_eq_zero_left hsub hv₀)
  refine ⟨f, fun a => a • v₀, fun v => (hf v).symm, fun a => hf_uniq a (a • v₀) rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    exact hf_uniq (f u + f v) (u + v) (by rw [add_smul, ← hf u, ← hf v])
  · intro a v
    exact hf_uniq (a * f v) (a • v) (by rw [mul_smul, ← hf v])
  · intro v
    exact hf_uniq 0 (M.actH v) (by
      conv_lhs => rw [hf v]
      rw [M.actH_smul, hH, smul_zero, zero_smul])
  · intro v
    exact hf_uniq 0 (M.actE v) (by
      conv_lhs => rw [hf v]
      rw [M.actE_smul, hE, smul_zero, zero_smul])
  · intro v
    exact hf_uniq 0 (M.actF v) (by
      conv_lhs => rw [hf v]
      rw [M.actF_smul, hF, smul_zero, zero_smul])

private theorem span_1d_submod {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k 0 V) (lam : k) (v₀ : V)
    (hH : M.actH v₀ = lam • v₀) (hE : M.actE v₀ = 0) (hF : M.actF v₀ = 0) :
    IsSubmod M (fun w => ∃ a : k, w = a • v₀) := by
  refine ⟨⟨0, (zero_smul k v₀).symm⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (add_smul a b v₀).symm⟩
  · rintro c _ ⟨a, rfl⟩
    exact ⟨c * a, (mul_smul c a v₀).symm⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a * lam, by rw [M.actH_smul, hH, smul_smul]⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨0, by rw [M.actE_smul, hE, smul_zero, zero_smul]⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨0, by rw [M.actF_smul, hF, smul_zero, zero_smul]⟩

/-- Complete classification of finite-dimensional irreducible weight modules of `U_0(sl_3, e_min)`. -/
private theorem classify_fd_irreps {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (hchar : FieldCharZero k) (M : SmithMod k 0 V)
    (hTriv : HasTrivialCentralChar M) (hIrr : IsIrreducible M)
    (hFin : IsFiniteDim k V) (hWt : HasWeightVec M) :
    IsIso M (irrepNeg1 k) ∨ IsIso M (irrepZero k) := by
  rcases hWt with ⟨lam, v, hv_ne, hv_H⟩
  rcases hFin with ⟨m, b, hspan⟩
  have hFin' : IsFiniteDim k V := ⟨m, b, hspan⟩
  -- Step 1: find a highest weight vector `v₀ = iterE M r v`
  have hexE0 : ∃ r : Nat, r ≤ m ∧ iterE M r v = 0 := by
    by_cases h : ∀ i : Fin (m + 1), iterE M i.1 v ≠ 0
    · have hdist : ∀ i j : Fin (m + 1), i ≠ j →
          lam + (i.1 : k) ≠ lam + (j.1 : k) := by
        intro i j hij heq
        have heq' : (i.1 : k) = (j.1 : k) := add_left_cancel heq
        exact hij (Fin.ext (nat_cast_inj_charZero hchar heq'))
      have hind := eigenvectors_linearIndep M (fun i : Fin (m + 1) => iterE M i.1 v)
        (fun i : Fin (m + 1) => lam + (i.1 : k)) h
        (fun i => iterE_weight M lam v hv_H i.1) hdist
      have hle := steinitz_bound b (fun i : Fin (m + 1) => iterE M i.1 v)
        (fun j => hspan (iterE M j.1 v)) hind
      exact absurd hle (Nat.not_succ_le_self m)
    · rcases find_zero_in_fin (fun r => iterE M r v) h with ⟨r, hr, hfr⟩
      exact ⟨r, Nat.le_of_lt_succ hr, hfr⟩
  rcases find_first_zero (fun r => iterE M r v) m hexE0 hv_ne with ⟨r, _, hv0_ne, hv0_E⟩
  let v₀ := iterE M r v
  let mu := lam + (r : k)
  have hv0_H : M.actH v₀ = mu • v₀ := iterE_weight M lam v hv_H r
  -- Step 2: `F(E v₀) = 0 = cubicQ (mu + 1) • v₀` forces `mu ∈ {-2, -1, 0}`
  have hFE0 : M.actF (M.actE v₀) = cubicQ (mu + 1) • v₀ :=
    trivial_FE_on_eigenvector M hTriv hv0_H
  have hv0_E' : M.actE v₀ = 0 := hv0_E
  rw [hv0_E', actF_zero] at hFE0
  have hq0 : cubicQ (mu + 1) = 0 := smul_eq_zero_left hFE0.symm hv0_ne
  rcases cubicQ_eq_zero hq0 with hmu_neg2 | hmu_neg1 | hmu_zero
  · -- Case `mu + 1 = -1`, i.e., `mu = -2`: impossible in finite dimension!
    have hmu : mu = -2 := by
      have h1 := congrArg (fun t => t - 1) hmu_neg2
      rw [add_sub_cancel_right] at h1
      rw [h1]
      have h2 : (2 : k) = 1 + 1 := by
        rw [← Nat.cast_ofNat (n := 2), Nat.cast_succ, Nat.cast_one]
      rw [h2, neg_add, sub_eq_add_neg]
    rw [hmu] at hv0_H
    exact absurd (no_hwv_neg2 hchar M hTriv hFin' hv0_H) hv0_ne
  · -- Case `mu + 1 = 0`, i.e., `mu = -1`: `F v₀` has weight `-2`, hence `F v₀ = 0`!
    have hmu : mu = -1 := eq_neg_of_add_eq_zero_left hmu_neg1
    rw [hmu] at hv0_H
    have hFv0_H : M.actH (M.actF v₀) = (-2 : k) • M.actF v₀ := by
      rw [M.comm_HF, hv0_H, M.actF_smul]
      have h2 : (-2 : k) = -1 - 1 := by
        have h2' : (2 : k) = 1 + 1 := by
          rw [← Nat.cast_ofNat (n := 2), Nat.cast_succ, Nat.cast_one]
        rw [h2', neg_add, sub_eq_add_neg]
      rw [h2, sub_smul, one_smul]
    have hFv0 : M.actF v₀ = 0 := no_hwv_neg2 hchar M hTriv hFin' hFv0_H
    have hSub := span_1d_submod M (-1 : k) v₀ hv0_H hv0_E' hFv0
    rcases hIrr.2 _ hSub with hzero | htop
    · exact absurd (hzero v₀ ⟨1, (one_smul k v₀).symm⟩) hv0_ne
    · exact Or.inl (iso_of_span_1d_neg1 M v₀ hv0_ne hv0_H hv0_E' hFv0 htop)
  · -- Case `mu + 1 = 1`, i.e., `mu = 0`: show `F v₀ = 0`, hence `M ≅ irrepZero k`!
    have hmu : mu = 0 := by
      have h1 := congrArg (fun t => t - 1) hmu_zero
      simpa using h1
    rw [hmu, zero_smul] at hv0_H
    have hFv0_H : M.actH (M.actF v₀) = (-1 : k) • M.actF v₀ := by
      rw [M.comm_HF, hv0_H, actF_zero, zero_sub, neg_one_smul]
    have hFv0_E : M.actE (M.actF v₀) = 0 := by
      have h := trivial_EF_on_eigenvector M hTriv (by rw [zero_smul]; exact hv0_H)
      unfold cubicQ at h
      simpa using h
    have hFFv0_H : M.actH (M.actF (M.actF v₀)) = (-2 : k) • M.actF (M.actF v₀) := by
      rw [M.comm_HF, hFv0_H, M.actF_smul]
      have h2 : (-2 : k) = -1 - 1 := by
        have h2' : (2 : k) = 1 + 1 := by
          rw [← Nat.cast_ofNat (n := 2), Nat.cast_succ, Nat.cast_one]
        rw [h2', neg_add, sub_eq_add_neg]
      rw [h2, sub_smul, one_smul]
    have hFFv0 : M.actF (M.actF v₀) = 0 := no_hwv_neg2 hchar M hTriv hFin' hFFv0_H
    have hFv0 : M.actF v₀ = 0 := by
      by_cases hFne : M.actF v₀ = 0
      · exact hFne
      · exfalso
        have hSubF := span_1d_submod M (-1 : k) (M.actF v₀) hFv0_H hFv0_E hFFv0
        rcases hIrr.2 _ hSubF with hzero | htop
        · exact absurd (hzero (M.actF v₀) ⟨1, (one_smul k _).symm⟩) hFne
        · rcases htop v₀ with ⟨a, ha⟩
          have hH0 : M.actH v₀ = (-1 : k) • v₀ := by
            rw [ha, M.actH_smul, hFv0_H, smul_smul, mul_comm, ← smul_smul]
          rw [hv0_H, neg_one_smul] at hH0
          exact hv0_ne (neg_eq_zero.mp hH0.symm)
    have hSub := span_1d_submod M (0 : k) v₀ (by rw [zero_smul]; exact hv0_H) hv0_E' hFv0
    rcases hIrr.2 _ hSub with hzero | htop
    · exact absurd (hzero v₀ ⟨1, (one_smul k v₀).symm⟩) hv0_ne
    · exact Or.inr (iso_of_span_1d_zero M v₀ hv0_ne hv0_H hv0_E' hFv0 htop)

/-! ### Part 4: Standard Young tableaux of shape `(2, 1)` (Brundan–Kleshchev Theorem C) -/

private theorem syt21_count :
    ∃ t₁ t₂ : Fin 3 × Fin 3 × Fin 3,
      IsSYT21 t₁ ∧ IsSYT21 t₂ ∧ t₁ ≠ t₂ ∧
      ∀ t : Fin 3 × Fin 3 × Fin 3, IsSYT21 t → t = t₁ ∨ t = t₂ := by
  refine ⟨(0, 1, 2), (0, 2, 1), ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · rintro ⟨a, b, c⟩ ⟨hab, hac, hbc, hlt1, hlt2⟩
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    rcases c with ⟨c, hc⟩
    have hlt1' : a < b := hlt1
    have hlt2' : a < c := hlt2
    have hbc' : b ≠ c := fun h => hbc (Fin.ext h)
    have ha0 : a = 0 := by omega
    subst ha0
    have hcases : (b = 1 ∧ c = 2) ∨ (b = 2 ∧ c = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-! ### Part 5: Infinite-dimensional integral-weight irreps `vermaNeg2` and `lowestPos1` -/

private def basisSeq (k : Type) [Field k] (j : Nat) : FinSeq k :=
  ⟨fun i => if i = j then 1 else 0,
   ⟨j + 1, fun i hi => if_neg (by omega)⟩⟩

private theorem finSum_finSeq_apply {k : Type} [Field k] :
    ∀ {n : Nat} (f : Fin n → FinSeq k) (idx : Nat),
      (finSum f).1 idx = finSum (fun i => (f i).1 idx)
  | 0, _, _ => rfl
  | _ + 1, f, idx => by
      simp only [finSum]
      exact congrArg (fun t => (f 0).1 idx + t) (finSum_finSeq_apply (fun i => f i.succ) idx)

private theorem finSeq_eq_finSum_basis {k : Type} [Field k] (u : FinSeq k) (N : Nat)
    (hN : ∀ i : Nat, N ≤ i → u.1 i = 0) :
    u = finSum (fun i : Fin N => u.1 i.1 • basisSeq k i.1) := by
  apply Subtype.ext
  funext idx
  rw [finSum_finSeq_apply]
  by_cases hlt : idx < N
  · rw [finSum_single ⟨idx, hlt⟩]
    · change u.1 idx = u.1 idx * (if idx = idx then 1 else 0)
      simp
    · intro i hi
      change u.1 i.1 * (if idx = i.1 then 1 else 0) = 0
      have hne : idx ≠ i.1 := fun h => hi (Fin.ext h.symm)
      simp [hne]
  · have hge : N ≤ idx := Nat.le_of_not_lt hlt
    rw [hN idx hge]
    have hzero : (fun i : Fin N => (u.1 i.1 • basisSeq k i.1).1 idx) = fun _ => (0 : k) := by
      funext i
      change u.1 i.1 * (if idx = i.1 then 1 else 0) = 0
      have hne : idx ≠ i.1 := by omega
      simp [hne]
    rw [hzero, finSum_zero]

private theorem submod_finSum {k : Type} {c : k} {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (M : SmithMod k c V) {S : V → Prop} (hS : IsSubmod M S) :
    ∀ {n : Nat} (f : Fin n → V), (∀ i, S (f i)) → S (finSum f)
  | 0, _, _ => hS.1
  | _ + 1, f, hf => hS.2.1 _ _ (hf 0) (submod_finSum M hS (fun i => f i.succ) (fun i => hf i.succ))

private theorem find_top_nonzero {k : Type} [Field k] (f : Nat → k) :
    ∀ N : Nat, (∀ i, N ≤ i → f i = 0) → (∃ i, f i ≠ 0) →
      ∃ m : Nat, f m ≠ 0 ∧ ∀ i : Nat, m < i → f i = 0
  | 0, hN, ⟨i, hi⟩ => absurd (hN i (Nat.zero_le i)) hi
  | N + 1, hN, hex => by
      by_cases htop : f N = 0
      · have hN' : ∀ i, N ≤ i → f i = 0 := by
          intro i hi
          rcases Nat.eq_or_lt_of_le hi with rfl | hlt
          · exact htop
          · exact hN i hlt
        exact find_top_nonzero f N hN' hex
      · exact ⟨N, htop, fun i hi => hN i hi⟩

private theorem vermaNeg2_trivial (k : Type) [Field k] :
    HasTrivialCentralChar (vermaNeg2 k) := by
  intro u
  apply Subtype.ext
  funext i
  change cubicQ (-((i + 2 : Nat) : k)) * u.1 i -
    (-((i + 2 : Nat) : k) * (-((i + 2 : Nat) : k) * (-((i + 2 : Nat) : k) * u.1 i)) -
      -((i + 2 : Nat) : k) * u.1 i - (0 : k) * (-((i + 2 : Nat) : k) * u.1 i)) = 0
  unfold cubicQ
  rw [zero_mul, sub_zero, ← mul_assoc, ← mul_assoc, ← sub_mul, sub_self]

private theorem lowestPos1_trivial (k : Type) [Field k] :
    HasTrivialCentralChar (lowestPos1 k) := by
  intro u
  apply Subtype.ext
  funext i
  cases i with
  | zero =>
      change (0 : k) - (((1 : Nat) : k) * (((1 : Nat) : k) * (((1 : Nat) : k) * u.1 0)) -
        ((1 : Nat) : k) * u.1 0 - (0 : k) * (((1 : Nat) : k) * u.1 0)) = 0
      rw [zero_mul, sub_zero, Nat.cast_one, one_mul, one_mul, one_mul, sub_self, sub_self]
  | succ j =>
      change cubicQ ((j + 2 : Nat) : k) * u.1 (j + 1) -
        (((j + 2 : Nat) : k) * (((j + 2 : Nat) : k) * (((j + 2 : Nat) : k) * u.1 (j + 1))) -
          ((j + 2 : Nat) : k) * u.1 (j + 1) - (0 : k) * (((j + 2 : Nat) : k) * u.1 (j + 1))) = 0
      unfold cubicQ
      rw [zero_mul, sub_zero, ← mul_assoc, ← mul_assoc, ← sub_mul, sub_self]

private theorem vermaNeg2_iterE_apply {k : Type} [Field k] (hchar : FieldCharZero k) :
    ∀ (r : Nat) (u : FinSeq k),
      (∀ i : Nat, r < i → u.1 i = 0) →
      u.1 r ≠ 0 →
      (iterE (vermaNeg2 k) r u).1 0 ≠ 0 ∧
      ∀ i : Nat, 0 < i → (iterE (vermaNeg2 k) r u).1 i = 0
  | 0, u, htop, hne => ⟨hne, htop⟩
  | r + 1, u, htop, hne => by
      have hu' : ∀ i : Nat, r < i → ((vermaNeg2 k).actE u).1 i = 0 := by
        intro i hi
        change cubicQ (-((i + 2 : Nat) : k)) * u.1 (i + 1) = 0
        rw [htop (i + 1) (Nat.succ_lt_succ hi), mul_zero]
      have hne' : ((vermaNeg2 k).actE u).1 r ≠ 0 := by
        change cubicQ (-((r + 2 : Nat) : k)) * u.1 (r + 1) ≠ 0
        exact mul_ne_zero (cubicQ_neg_ge2_ne_zero hchar r) hne
      have hshift : ∀ s : Nat, iterE (vermaNeg2 k) (s + 1) u = iterE (vermaNeg2 k) s ((vermaNeg2 k).actE u) := by
        intro s
        induction s with
        | zero => rfl
        | succ s ih =>
            simp only [iterE]
            exact congrArg (vermaNeg2 k).actE ih
      rw [hshift r]
      exact vermaNeg2_iterE_apply hchar r ((vermaNeg2 k).actE u) hu' hne'

private theorem vermaNeg2_iterF_basis {k : Type} [Field k] :
    ∀ j : Nat, iterF (vermaNeg2 k) j (basisSeq k 0) = basisSeq k j
  | 0 => rfl
  | j + 1 => by
      simp only [iterF, vermaNeg2_iterF_basis j]
      apply Subtype.ext
      funext i
      cases i with
      | zero => rfl
      | succ i' =>
          change (if i' = j then (1 : k) else 0) = if i' + 1 = j + 1 then 1 else 0
          by_cases h : i' = j
          · simp [h]
          · simp [h]

private theorem vermaNeg2_irred {k : Type} [Field k] (hchar : FieldCharZero k) :
    IsIrreducible (vermaNeg2 k) := by
  refine ⟨⟨basisSeq k 0, fun h => by
    have h0 := congrArg (fun s : FinSeq k => s.1 0) h
    exact one_ne_zero h0⟩, ?_⟩
  intro S hS
  by_cases hzero : ∀ u : FinSeq k, S u → u = 0
  · exact Or.inl hzero
  · right
    have hexU : ∃ u : FinSeq k, S u ∧ u ≠ 0 := by
      by_cases h : ∃ u : FinSeq k, S u ∧ u ≠ 0
      · exact h
      · exfalso
        apply hzero
        intro u hu
        by_cases hu0 : u = 0
        · exact hu0
        · exact absurd ⟨u, hu, hu0⟩ h
    rcases hexU with ⟨u, huS, hu_ne⟩
    have hexCoord : ∃ i : Nat, u.1 i ≠ 0 := by
      by_cases h : ∃ i : Nat, u.1 i ≠ 0
      · exact h
      · exfalso
        apply hu_ne
        apply Subtype.ext
        funext i
        by_cases hi : u.1 i = 0
        · exact hi
        · exact absurd ⟨i, hi⟩ h
    rcases u.2 with ⟨N, hN⟩
    rcases find_top_nonzero u.1 N hN hexCoord with ⟨m, hm_ne, hm_top⟩
    have hiterS : ∀ r : Nat, S (iterE (vermaNeg2 k) r u) := by
      intro r
      induction r with
      | zero => exact huS
      | succ r ih => exact hS.2.2.2.2.1 _ ih
    have hEmS : S (iterE (vermaNeg2 k) m u) := hiterS m
    rcases vermaNeg2_iterE_apply hchar m u hm_top hm_ne with ⟨hc0_ne, hrest0⟩
    let c0 := (iterE (vermaNeg2 k) m u).1 0
    have he0Eq : c0⁻¹ • iterE (vermaNeg2 k) m u = basisSeq k 0 := by
      apply Subtype.ext
      funext i
      cases i with
      | zero =>
          change c0⁻¹ * c0 = 1
          exact inv_mul_cancel₀ hc0_ne
      | succ j =>
          change c0⁻¹ * (iterE (vermaNeg2 k) m u).1 (j + 1) = 0
          rw [hrest0 (j + 1) (Nat.succ_pos j), mul_zero]
    have he0S : S (basisSeq k 0) := by
      rw [← he0Eq]
      exact hS.2.2.1 c0⁻¹ _ hEmS
    have hbasisS : ∀ j : Nat, S (basisSeq k j) := by
      intro j
      rw [← vermaNeg2_iterF_basis j]
      induction j with
      | zero => exact he0S
      | succ j ih => exact hS.2.2.2.2.2 _ ih
    intro w
    rcases w.2 with ⟨Nw, hNw⟩
    rw [finSeq_eq_finSum_basis w Nw hNw]
    exact submod_finSum (vermaNeg2 k) hS _ (fun i => hS.2.2.1 (w.1 i.1) _ (hbasisS i.1))

private theorem lowestPos1_iterF_apply {k : Type} [Field k] (hchar : FieldCharZero k) :
    ∀ (r : Nat) (u : FinSeq k),
      (∀ i : Nat, r < i → u.1 i = 0) →
      u.1 r ≠ 0 →
      (iterF (lowestPos1 k) r u).1 0 ≠ 0 ∧
      ∀ i : Nat, 0 < i → (iterF (lowestPos1 k) r u).1 i = 0
  | 0, u, htop, hne => ⟨hne, htop⟩
  | r + 1, u, htop, hne => by
      have hu' : ∀ i : Nat, r < i → ((lowestPos1 k).actF u).1 i = 0 := by
        intro i hi
        change cubicQ ((i + 2 : Nat) : k) * u.1 (i + 1) = 0
        rw [htop (i + 1) (Nat.succ_lt_succ hi), mul_zero]
      have hne' : ((lowestPos1 k).actF u).1 r ≠ 0 := by
        change cubicQ ((r + 2 : Nat) : k) * u.1 (r + 1) ≠ 0
        exact mul_ne_zero (cubicQ_pos_ge2_ne_zero hchar r) hne
      have hshift : ∀ s : Nat, iterF (lowestPos1 k) (s + 1) u = iterF (lowestPos1 k) s ((lowestPos1 k).actF u) := by
        intro s
        induction s with
        | zero => rfl
        | succ s ih =>
            simp only [iterF]
            exact congrArg (lowestPos1 k).actF ih
      rw [hshift r]
      exact lowestPos1_iterF_apply hchar r ((lowestPos1 k).actF u) hu' hne'

private theorem lowestPos1_iterE_basis {k : Type} [Field k] :
    ∀ j : Nat, iterE (lowestPos1 k) j (basisSeq k 0) = basisSeq k j
  | 0 => rfl
  | j + 1 => by
      simp only [iterE, lowestPos1_iterE_basis j]
      apply Subtype.ext
      funext i
      cases i with
      | zero => rfl
      | succ i' =>
          change (if i' = j then (1 : k) else 0) = if i' + 1 = j + 1 then 1 else 0
          by_cases h : i' = j
          · simp [h]
          · simp [h]

private theorem lowestPos1_irred {k : Type} [Field k] (hchar : FieldCharZero k) :
    IsIrreducible (lowestPos1 k) := by
  refine ⟨⟨basisSeq k 0, fun h => by
    have h0 := congrArg (fun s : FinSeq k => s.1 0) h
    exact one_ne_zero h0⟩, ?_⟩
  intro S hS
  by_cases hzero : ∀ u : FinSeq k, S u → u = 0
  · exact Or.inl hzero
  · right
    have hexU : ∃ u : FinSeq k, S u ∧ u ≠ 0 := by
      by_cases h : ∃ u : FinSeq k, S u ∧ u ≠ 0
      · exact h
      · exfalso
        apply hzero
        intro u hu
        by_cases hu0 : u = 0
        · exact hu0
        · exact absurd ⟨u, hu, hu0⟩ h
    rcases hexU with ⟨u, huS, hu_ne⟩
    have hexCoord : ∃ i : Nat, u.1 i ≠ 0 := by
      by_cases h : ∃ i : Nat, u.1 i ≠ 0
      · exact h
      · exfalso
        apply hu_ne
        apply Subtype.ext
        funext i
        by_cases hi : u.1 i = 0
        · exact hi
        · exact absurd ⟨i, hi⟩ h
    rcases u.2 with ⟨N, hN⟩
    rcases find_top_nonzero u.1 N hN hexCoord with ⟨m, hm_ne, hm_top⟩
    have hiterS : ∀ r : Nat, S (iterF (lowestPos1 k) r u) := by
      intro r
      induction r with
      | zero => exact huS
      | succ r ih => exact hS.2.2.2.2.2 _ ih
    have hFmS : S (iterF (lowestPos1 k) m u) := hiterS m
    rcases lowestPos1_iterF_apply hchar m u hm_top hm_ne with ⟨hc0_ne, hrest0⟩
    let c0 := (iterF (lowestPos1 k) m u).1 0
    have he0Eq : c0⁻¹ • iterF (lowestPos1 k) m u = basisSeq k 0 := by
      apply Subtype.ext
      funext i
      cases i with
      | zero =>
          change c0⁻¹ * c0 = 1
          exact inv_mul_cancel₀ hc0_ne
      | succ j =>
          change c0⁻¹ * (iterF (lowestPos1 k) m u).1 (j + 1) = 0
          rw [hrest0 (j + 1) (Nat.succ_pos j), mul_zero]
    have he0S : S (basisSeq k 0) := by
      rw [← he0Eq]
      exact hS.2.2.1 c0⁻¹ _ hFmS
    have hbasisS : ∀ j : Nat, S (basisSeq k j) := by
      intro j
      rw [← lowestPos1_iterE_basis j]
      induction j with
      | zero => exact he0S
      | succ j ih => exact hS.2.2.2.2.1 _ ih
    intro w
    rcases w.2 with ⟨Nw, hNw⟩
    rw [finSeq_eq_finSum_basis w Nw hNw]
    exact submod_finSum (lowestPos1 k) hS _ (fun i => hS.2.2.1 (w.1 i.1) _ (hbasisS i.1))

private theorem finSeq_not_finiteDim (k : Type) [Field k] :
    ¬ IsFiniteDim k (FinSeq k) := by
  rintro ⟨m, b, hspan⟩
  have hind : LinearIndep (k := k) (fun i : Fin (m + 1) => basisSeq k i.1) := by
    intro a ha j
    have hj := congrArg (fun s : FinSeq k => s.1 j.1) ha
    rw [finSum_finSeq_apply] at hj
    rw [finSum_single j] at hj
    · change a j * (if j.1 = j.1 then 1 else 0) = 0 at hj
      simpa using hj
    · intro i hi
      change a i * (if j.1 = i.1 then 1 else 0) = 0
      have hne : j.1 ≠ i.1 := fun h => hi (Fin.ext h.symm)
      simp [hne]
  have hle := steinitz_bound b (fun i : Fin (m + 1) => basisSeq k i.1)
    (fun j => hspan (basisSeq k j.1)) hind
  exact absurd hle (Nat.not_succ_le_self m)

private theorem vermaNeg2_not_iso_lowestPos1 {k : Type} [Field k] (hchar : FieldCharZero k) :
    ¬ IsIso (vermaNeg2 k) (lowestPos1 k) := by
  rintro ⟨f, g, hgf, _, _, hsmul, hH, _, _⟩
  let e0 := basisSeq k 0
  have he0_ne : e0 ≠ 0 := fun h => one_ne_zero (congrArg (fun s : FinSeq k => s.1 0) h)
  have hf0 : f 0 = 0 := by
    have h := hsmul 0 0
    rw [zero_smul, zero_smul] at h
    exact h
  have hfe0_ne : f e0 ≠ 0 := by
    intro h
    have h1 : e0 = 0 := by
      calc e0 = g (f e0) := (hgf e0).symm
        _ = g 0 := by rw [h]
        _ = g (f 0) := by rw [hf0]
        _ = 0 := hgf 0
    exact he0_ne h1
  have he0_H : (vermaNeg2 k).actH e0 = (-2 : k) • e0 := by
    apply Subtype.ext
    funext i
    cases i with
    | zero =>
        change -((2 : Nat) : k) * 1 = (-2 : k) * 1
        simp
    | succ j =>
        change -((j + 3 : Nat) : k) * 0 = (-2 : k) * 0
        rw [mul_zero, mul_zero]
  have hfe0_H : (lowestPos1 k).actH (f e0) = (-2 : k) • f e0 := by
    rw [← hH e0, he0_H, hsmul]
  apply hfe0_ne
  apply Subtype.ext
  funext i
  have hi := congrArg (fun s : FinSeq k => s.1 i) hfe0_H
  change ((i + 1 : Nat) : k) * (f e0).1 i = (-2 : k) * (f e0).1 i at hi
  have hdiff : (((i + 3 : Nat) : k)) * (f e0).1 i = 0 := by
    have hcast : ((i + 3 : Nat) : k) = ((i + 1 : Nat) : k) - (-2 : k) := by
      rw [sub_neg_eq_add, Nat.cast_succ (i + 2), Nat.cast_succ (i + 1), add_assoc]
      congr 1
      rw [← Nat.cast_ofNat (n := 2), Nat.cast_succ, Nat.cast_one]
    rw [hcast, sub_mul, hi, sub_self]
  exact (mul_eq_zero.mp hdiff).resolve_left (hchar (i + 2))

end OMA.S_mo_48636.Proof

theorem OMA.solution : type_of% @OMA.S_mo_48636.main :=
  ⟨OMA.S_mo_48636.Proof.casimir_central,
   fun k _ hchar =>
     let ⟨hN1T, hN1I, hFD⟩ := OMA.S_mo_48636.Proof.irrepNeg1_props k
     let ⟨hZ0T, hZ0I⟩ := OMA.S_mo_48636.Proof.irrepZero_props k
     ⟨hN1T, hZ0T, hN1I, hZ0I, hFD,
      OMA.S_mo_48636.Proof.irrepNeg1_not_iso_irrepZero k,
      fun _ _ _ M hT hI hF hW =>
        OMA.S_mo_48636.Proof.classify_fd_irreps hchar M hT hI hF hW⟩,
   OMA.S_mo_48636.Proof.syt21_count,
   fun k _ hchar =>
     ⟨OMA.S_mo_48636.Proof.vermaNeg2_trivial k,
      OMA.S_mo_48636.Proof.lowestPos1_trivial k,
      OMA.S_mo_48636.Proof.vermaNeg2_irred hchar,
      OMA.S_mo_48636.Proof.lowestPos1_irred hchar,
      OMA.S_mo_48636.Proof.finSeq_not_finiteDim k,
      OMA.S_mo_48636.Proof.vermaNeg2_not_iso_lowestPos1 hchar⟩⟩
