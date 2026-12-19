import OMAStatements.S_mo_321179

namespace OMA.P_mo_321179

open OMA.S_mo_321179

/-! ### 1. Basic `BaseField` and `GradedAlg` algebraic lemmas -/

private theorem field_neg_add (K : BaseField) (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem field_right_distrib (K : BaseField) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem field_add_left_cancel (K : BaseField) (a b c : K.Carrier)
    (h : K.add a b = K.add a c) : b = c := by
  have h1 : K.add (K.neg a) (K.add a b) = K.add (K.neg a) (K.add a c) :=
    congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, field_neg_add, K.zero_add, K.zero_add] at h1
  exact h1

private theorem field_neg_mul (K : BaseField) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  apply field_add_left_cancel K (K.mul a b)
  rw [K.add_neg, ← field_right_distrib, K.add_neg, K.zero_mul]

private theorem alg_add_zero {K : BaseField} (A : GradedAlg K) (x : A.Carrier) :
    A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem alg_neg_add {K : BaseField} (A : GradedAlg K) (x : A.Carrier) :
    A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem alg_neg_zero {K : BaseField} (A : GradedAlg K) :
    A.neg A.zero = A.zero := by
  have h := alg_neg_add A A.zero
  rw [alg_add_zero] at h
  exact h

private theorem alg_add_left_cancel {K : BaseField} (A : GradedAlg K) (x y z : A.Carrier)
    (h : A.add x y = A.add x z) : y = z := by
  have h1 : A.add (A.neg x) (A.add x y) = A.add (A.neg x) (A.add x z) :=
    congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, alg_neg_add, A.zero_add, A.zero_add] at h1
  exact h1

private theorem alg_neg_smul {K : BaseField} (A : GradedAlg K) (c : K.Carrier) (x : A.Carrier) :
    A.smul (K.neg c) x = A.neg (A.smul c x) := by
  apply alg_add_left_cancel A (A.smul c x)
  rw [A.add_neg, ← A.add_smul, K.add_neg, A.zero_smul]

private theorem alg_eq_zero_of_smul_eq_zero {K : BaseField} (A : GradedAlg K)
    (c : K.Carrier) (x : A.Carrier) (hx : x ≠ A.zero) (h : A.smul c x = A.zero) :
    c = K.zero := by
  cases K.decEq c K.zero with
  | isTrue hc => exact hc
  | isFalse hc =>
    exfalso
    apply hx
    have h1 : A.smul (K.inv c) (A.smul c x) = A.smul (K.inv c) A.zero :=
      congrArg (A.smul (K.inv c)) h
    rw [← A.mul_smul, K.mul_inv_cancel c hc, A.one_smul, A.smul_zero] at h1
    exact h1

/-! ### 2. `linComb` and `InSpan` helpers -/

private theorem linComb_append {K : BaseField} (A : GradedAlg K)
    (l₁ l₂ : List (K.Carrier × A.Carrier)) :
    linComb A (l₁ ++ l₂) = A.add (linComb A l₁) (linComb A l₂) := by
  induction l₁ with
  | nil => simp [linComb, A.zero_add]
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp [linComb, ih, A.add_assoc]

private theorem zip_append_eq {α β : Type} (l₁ l₂ : List α) (r₁ r₂ : List β)
    (h : l₁.length = r₁.length) :
    (l₁ ++ l₂).zip (r₁ ++ r₂) = l₁.zip r₁ ++ l₂.zip r₂ := by
  induction l₁ generalizing r₁ with
  | nil =>
    cases r₁ with
    | nil => rfl
    | cons _ _ => cases h
  | cons a l₁ ih =>
    cases r₁ with
    | nil => cases h
    | cons b r₁ =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [List.zip_cons_cons, ih r₁ h]

private theorem linComb_zeros {K : BaseField} (A : GradedAlg K)
    (cs : List K.Carrier) (vs : List A.Carrier) (h : ∀ c ∈ cs, c = K.zero) :
    linComb A (cs.zip vs) = A.zero := by
  induction cs generalizing vs with
  | nil => rfl
  | cons c cs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      have hc : c = K.zero := h c (by simp)
      have hcs : ∀ c' ∈ cs, c' = K.zero := fun c' hc' => h c' (by simp [hc'])
      simp only [List.zip_cons_cons, linComb, hc, A.zero_smul, ih vs hcs, A.zero_add]

private theorem linComb_smul {K : BaseField} (A : GradedAlg K)
    (a : K.Carrier) (cs : List K.Carrier) (vs : List A.Carrier) :
    A.smul a (linComb A (cs.zip vs)) = linComb A ((cs.map (K.mul a)).zip vs) := by
  induction cs generalizing vs with
  | nil => simp [linComb, A.smul_zero]
  | cons c cs ih =>
    cases vs with
    | nil => simp [linComb, A.smul_zero]
    | cons v vs =>
      simp only [List.zip_cons_cons, List.map_cons, linComb, A.smul_add, A.mul_smul, ih vs]

private theorem linComb_add_same {K : BaseField} (A : GradedAlg K)
    (cs₁ cs₂ : List K.Carrier) (vs : List A.Carrier)
    (h₁ : cs₁.length = vs.length) (h₂ : cs₂.length = vs.length) :
    A.add (linComb A (cs₁.zip vs)) (linComb A (cs₂.zip vs)) =
    linComb A ((List.zipWith K.add cs₁ cs₂).zip vs) := by
  induction vs generalizing cs₁ cs₂ with
  | nil =>
    cases cs₁ with
    | nil =>
      cases cs₂ with
      | nil => exact A.zero_add A.zero
      | cons _ _ => cases h₂
    | cons _ _ => cases h₁
  | cons v vs ih =>
    cases cs₁ with
    | nil => cases h₁
    | cons c₁ cs₁ =>
      cases cs₂ with
      | nil => cases h₂
      | cons c₂ cs₂ =>
        simp only [List.length_cons, Nat.succ.injEq] at h₁ h₂
        simp only [List.zip_cons_cons, List.zipWith_cons_cons, linComb]
        rw [A.add_smul, ← ih cs₁ cs₂ h₁ h₂]
        rw [A.add_assoc, ← A.add_assoc (linComb A (cs₁.zip vs)),
            A.add_comm (linComb A (cs₁.zip vs)) (A.smul c₂ v),
            A.add_assoc (A.smul c₂ v), ← A.add_assoc]

private theorem linComb_map_hom {K : BaseField} {A B : GradedAlg K}
    (φ : GradedAlgHom A B) (cs : List K.Carrier) (vs : List A.Carrier) :
    φ.toFun (linComb A (cs.zip vs)) = linComb B (cs.zip (vs.map φ.toFun)) := by
  induction cs generalizing vs with
  | nil => exact φ.map_zero
  | cons c cs ih =>
    cases vs with
    | nil => exact φ.map_zero
    | cons v vs =>
      simp only [List.zip_cons_cons, List.map_cons, linComb]
      rw [φ.map_add, φ.map_smul, ih vs]

private theorem linComb_proj {K : BaseField} (A : GradedAlg K) (n : Nat)
    (cs : List K.Carrier) (vs : List A.Carrier) :
    A.proj n (linComb A (cs.zip vs)) = linComb A (cs.zip (vs.map (A.proj n))) := by
  induction cs generalizing vs with
  | nil => exact A.proj_zero n
  | cons c cs ih =>
    cases vs with
    | nil => exact A.proj_zero n
    | cons v vs =>
      simp only [List.zip_cons_cons, List.map_cons, linComb]
      rw [A.proj_add, A.proj_smul, ih vs]

private theorem inSpan_zero {K : BaseField} (A : GradedAlg K) (vs : List A.Carrier) :
    InSpan A vs A.zero := by
  refine ⟨List.replicate vs.length K.zero, by simp, ?_⟩
  apply linComb_zeros
  intro c hc
  exact List.eq_of_mem_replicate hc

private theorem inSpan_smul {K : BaseField} (A : GradedAlg K) (vs : List A.Carrier)
    (a : K.Carrier) (x : A.Carrier) (hx : InSpan A vs x) :
    InSpan A vs (A.smul a x) := by
  rcases hx with ⟨cs, hlen, rfl⟩
  exact ⟨cs.map (K.mul a), by simp [hlen], (linComb_smul A a cs vs).symm⟩

private theorem inSpan_add {K : BaseField} (A : GradedAlg K) (vs : List A.Carrier)
    (x y : A.Carrier) (hx : InSpan A vs x) (hy : InSpan A vs y) :
    InSpan A vs (A.add x y) := by
  rcases hx with ⟨cs₁, hlen₁, rfl⟩
  rcases hy with ⟨cs₂, hlen₂, rfl⟩
  refine ⟨List.zipWith K.add cs₁ cs₂, ?_, (linComb_add_same A cs₁ cs₂ vs hlen₁ hlen₂).symm⟩
  simp [hlen₁, hlen₂]

private theorem inSpan_cons_of_inSpan {K : BaseField} (A : GradedAlg K)
    (u : A.Carrier) (vs : List A.Carrier) (x : A.Carrier) (hx : InSpan A vs x) :
    InSpan A (u :: vs) x := by
  rcases hx with ⟨cs, hlen, rfl⟩
  refine ⟨K.zero :: cs, by simp [hlen], ?_⟩
  simp [linComb, A.zero_smul, A.zero_add]

private theorem inSpan_of_mem {K : BaseField} (A : GradedAlg K)
    (vs : List A.Carrier) (v : A.Carrier) (hv : v ∈ vs) :
    InSpan A vs v := by
  induction vs with
  | nil => cases hv
  | cons w rest ih =>
    cases hv with
    | head =>
      refine ⟨K.one :: List.replicate rest.length K.zero, by simp, ?_⟩
      simp only [List.zip_cons_cons, linComb, A.one_smul]
      rw [linComb_zeros A (List.replicate rest.length K.zero) rest
            (fun c hc => List.eq_of_mem_replicate hc), alg_add_zero]
    | tail _ hmem =>
      exact inSpan_cons_of_inSpan A w rest v (ih hmem)

private theorem inSpan_trans {K : BaseField} (A : GradedAlg K)
    (us vs : List A.Carrier) (x : A.Carrier)
    (huv : ∀ u ∈ us, InSpan A vs u) (hx : InSpan A us x) :
    InSpan A vs x := by
  rcases hx with ⟨cs, hlen, rfl⟩
  induction us generalizing cs with
  | nil =>
    cases cs with
    | nil => exact inSpan_zero A vs
    | cons _ _ => cases hlen
  | cons u us ih =>
    cases cs with
    | nil => cases hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, linComb]
      apply inSpan_add A vs
      · exact inSpan_smul A vs c u (huv u (by simp))
      · exact ih (fun u' hu' => huv u' (by simp [hu'])) cs hlen

/-! ### 3. Constructive Steinitz Exchange Lemma (zero `Classical.choice`) -/

private def dotProd (K : BaseField) : List K.Carrier → List K.Carrier → K.Carrier
  | [], _ => K.zero
  | _, [] => K.zero
  | a :: as, b :: bs => K.add (K.mul a b) (dotProd K as bs)

private theorem find_nonzero_coeff {K : BaseField} (A : GradedAlg K)
    (cs : List K.Carrier) (vs : List A.Carrier)
    (hlen : cs.length = vs.length) (hne : linComb A (cs.zip vs) ≠ A.zero) :
    ∃ cs₁ c cs₂ vs₁ v vs₂,
      cs = cs₁ ++ c :: cs₂ ∧
      vs = vs₁ ++ v :: vs₂ ∧
      cs₁.length = vs₁.length ∧
      cs₂.length = vs₂.length ∧
      c ≠ K.zero := by
  induction cs generalizing vs with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    cases vs with
    | nil => cases hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases K.decEq c K.zero with
      | isFalse hc =>
        exact ⟨[], c, cs, [], v, vs, rfl, rfl, rfl, hlen, hc⟩
      | isTrue hc =>
        have hne' : linComb A (cs.zip vs) ≠ A.zero := by
          intro h0
          apply hne
          simp only [List.zip_cons_cons, linComb, hc, A.zero_smul, h0, A.zero_add]
        rcases ih vs hlen hne' with ⟨cs₁, c', cs₂, vs₁, v', vs₂, hcs, hvs, hl1, hl2, hc'⟩
        exact ⟨c :: cs₁, c', cs₂, v :: vs₁, v', vs₂,
          by simp [hcs], by simp [hvs], by simp [hl1], hl2, hc'⟩

private theorem exchange_span {K : BaseField} (A : GradedAlg K)
    (cs₁ cs₂ : List K.Carrier) (c : K.Carrier) (vs₁ vs₂ : List A.Carrier) (v u : A.Carrier)
    (hl1 : cs₁.length = vs₁.length) (hl2 : cs₂.length = vs₂.length)
    (hc : c ≠ K.zero)
    (hu : linComb A ((cs₁ ++ c :: cs₂).zip (vs₁ ++ v :: vs₂)) = u) :
    ∀ w ∈ vs₁ ++ v :: vs₂, InSpan A (u :: (vs₁ ++ vs₂)) w := by
  have hv_in : InSpan A (u :: (vs₁ ++ vs₂)) v := by
    have hu' : A.add (A.smul c v) (A.add (linComb A (cs₁.zip vs₁)) (linComb A (cs₂.zip vs₂))) = u := by
      rw [zip_append_eq cs₁ (c :: cs₂) vs₁ (v :: vs₂) hl1, linComb_append] at hu
      simp only [List.zip_cons_cons, linComb] at hu
      rw [← hu, ← A.add_assoc, A.add_comm (A.smul c v) (linComb A (cs₁.zip vs₁)), A.add_assoc]
    have hrest : InSpan A (u :: (vs₁ ++ vs₂))
        (A.add (linComb A (cs₁.zip vs₁)) (linComb A (cs₂.zip vs₂))) := by
      apply inSpan_cons_of_inSpan
      refine ⟨cs₁ ++ cs₂, by simp [hl1, hl2], ?_⟩
      rw [zip_append_eq cs₁ cs₂ vs₁ vs₂ hl1, linComb_append]
    have hu_in : InSpan A (u :: (vs₁ ++ vs₂)) u := inSpan_of_mem A _ u (by simp)
    have hcv : A.smul c v =
        A.add u (A.smul (K.neg K.one) (A.add (linComb A (cs₁.zip vs₁)) (linComb A (cs₂.zip vs₂)))) := by
      rw [alg_neg_smul, A.one_smul, ← hu', A.add_assoc, A.add_neg, alg_add_zero]
    have hv_eq : v = A.smul (K.inv c) (A.smul c v) := by
      rw [← A.mul_smul, K.mul_inv_cancel c hc, A.one_smul]
    rw [hv_eq, hcv]
    apply inSpan_smul
    apply inSpan_add
    · exact hu_in
    · exact inSpan_smul A _ (K.neg K.one) _ hrest
  intro w hw
  rw [List.mem_append] at hw
  cases hw with
  | inl hw1 =>
    exact inSpan_cons_of_inSpan A u (vs₁ ++ vs₂) w
      (inSpan_of_mem A (vs₁ ++ vs₂) w (List.mem_append_left vs₂ hw1))
  | inr hw2 =>
    cases hw2 with
    | head => exact hv_in
    | tail _ hw2' =>
      exact inSpan_cons_of_inSpan A u (vs₁ ++ vs₂) w
        (inSpan_of_mem A (vs₁ ++ vs₂) w (List.mem_append_right vs₁ hw2'))

private theorem extract_decomps {K : BaseField} (A : GradedAlg K)
    (u : A.Carrier) (us' vs' : List A.Carrier)
    (h : ∀ w ∈ us', InSpan A (u :: vs') w) :
    ∃ (as : List K.Carrier) (ws : List A.Carrier),
      as.length = us'.length ∧
      ws.length = us'.length ∧
      (∀ w' ∈ ws, InSpan A vs' w') ∧
      ∀ ds : List K.Carrier, ds.length = us'.length →
        linComb A (ds.zip ws) =
        A.add (A.smul (K.neg (dotProd K ds as)) u) (linComb A (ds.zip us')) := by
  induction us' with
  | nil =>
    refine ⟨[], [], rfl, rfl, (fun _ hw => by cases hw), ?_⟩
    intro ds hds
    cases ds with
    | nil =>
      simp only [dotProd, linComb, List.zip_nil_right]
      rw [alg_neg_smul, A.zero_smul, alg_neg_zero, A.zero_add]
    | cons _ _ => cases hds
  | cons w us' ih =>
    rcases h w (by simp) with ⟨cs, hlen, hcw⟩
    cases cs with
    | nil => cases hlen
    | cons a cs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, linComb] at hcw
      rcases ih (fun w' hw' => h w' (by simp [hw'])) with ⟨as, ws, hla, hlw, hspan, hrel⟩
      let w0 := linComb A (cs'.zip vs')
      have hw0_span : InSpan A vs' w0 := ⟨cs', hlen, rfl⟩
      have hw0_eq : w0 = A.add (A.smul (K.neg a) u) w := by
        rw [alg_neg_smul, ← hcw, ← A.add_assoc, alg_neg_add, A.zero_add]
      refine ⟨a :: as, w0 :: ws, by simp [hla], by simp [hlw], ?_, ?_⟩
      · intro w' hw'
        cases hw' with
        | head => exact hw0_span
        | tail _ hm => exact hspan w' hm
      · intro ds hds
        cases ds with
        | nil => cases hds
        | cons d ds =>
          simp only [List.length_cons, Nat.succ.injEq] at hds
          simp only [List.zip_cons_cons, linComb, dotProd]
          rw [hrel ds hds, hw0_eq, A.smul_add, ← A.mul_smul,
              field_mul_comm_neg_helper K d a, alg_neg_smul]
          have hneg_add : A.smul (K.neg (K.add (K.mul d a) (dotProd K ds as))) u =
              A.add (A.neg (A.smul (K.mul d a) u)) (A.smul (K.neg (dotProd K ds as)) u) := by
            apply alg_add_left_cancel A (A.smul (K.add (K.mul d a) (dotProd K ds as)) u)
            rw [← A.add_smul, K.add_neg, A.zero_smul, A.add_smul, alg_neg_smul]
            rw [← A.add_assoc,
                A.add_assoc (A.smul (K.mul d a) u),
                A.add_comm (A.smul (dotProd K ds as) u) (A.neg (A.smul (K.mul d a) u)),
                ← A.add_assoc (A.smul (K.mul d a) u),
                A.add_neg, A.zero_add, A.add_neg]
          rw [hneg_add, A.add_assoc, A.add_assoc,
              ← A.add_assoc (A.smul d w),
              A.add_comm (A.smul d w) (A.smul (K.neg (dotProd K ds as)) u),
              A.add_assoc (A.smul (K.neg (dotProd K ds as)) u)]
where
  field_mul_comm_neg_helper (K : BaseField) (d a : K.Carrier) :
      K.mul d (K.neg a) = K.neg (K.mul d a) := by
    rw [K.mul_comm, field_neg_mul, K.mul_comm]

private theorem steinitz_aux {K : BaseField} (A : GradedAlg K) (n : Nat) :
    ∀ (us vs : List A.Carrier),
      us.length = n →
      LinIndep A us →
      (∀ u ∈ us, InSpan A vs u) →
      n ≤ vs.length := by
  induction n with
  | zero => intro _ _ _ _ _; exact Nat.zero_le _
  | succ n ih =>
    intro us vs hlen_us hind hspan
    cases us with
    | nil => cases hlen_us
    | cons u us' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen_us
      have hu_ne : u ≠ A.zero := by
        intro hu0
        have h0 : linComb A ((K.one :: List.replicate us'.length K.zero).zip (u :: us')) = A.zero := by
          simp only [List.zip_cons_cons, linComb, hu0, A.smul_zero, A.zero_add]
          exact linComb_zeros A (List.replicate us'.length K.zero) us'
            (fun c hc => List.eq_of_mem_replicate hc)
        have h1 := hind (K.one :: List.replicate us'.length K.zero) (by simp) h0 K.one (by simp)
        exact K.one_ne_zero h1
      rcases hspan u (by simp) with ⟨cs, hlen, hcu⟩
      have hne : linComb A (cs.zip vs) ≠ A.zero := by rw [hcu]; exact hu_ne
      rcases find_nonzero_coeff A cs vs hlen hne with
        ⟨cs₁, c, cs₂, vs₁, v, vs₂, hcs, hvs, hl1, hl2, hc⟩
      rw [hcs, hvs] at hcu
      have hexch : ∀ w ∈ vs₁ ++ v :: vs₂, InSpan A (u :: (vs₁ ++ vs₂)) w :=
        exchange_span A cs₁ cs₂ c vs₁ vs₂ v u hl1 hl2 hc hcu
      have hus'_span : ∀ w ∈ us', InSpan A (u :: (vs₁ ++ vs₂)) w := by
        intro w hw
        have hw_vs : InSpan A (vs₁ ++ v :: vs₂) w := by
          rw [← hvs]; exact hspan w (by simp [hw])
        exact inSpan_trans A (vs₁ ++ v :: vs₂) (u :: (vs₁ ++ vs₂)) w hexch hw_vs
      rcases extract_decomps A u us' (vs₁ ++ vs₂) hus'_span with
        ⟨as, ws, _, hlw, hws_span, hrel⟩
      have hws_ind : LinIndep A ws := by
        intro ds hds hdz
        have hds' : ds.length = us'.length := hds.trans hlw
        have hrel' := hrel ds hds'
        rw [hdz] at hrel'
        have hcomb : linComb A ((K.neg (dotProd K ds as) :: ds).zip (u :: us')) = A.zero := by
          simp only [List.zip_cons_cons, linComb]
          exact hrel'.symm
        intro d hd
        exact hind (K.neg (dotProd K ds as) :: ds) (by simp [hds']) hcomb d (by simp [hd])
      have hle := ih ws (vs₁ ++ vs₂) (hlw.trans hlen_us) hws_ind hws_span
      rw [hvs]
      simp only [List.length_append, List.length_cons] at hle ⊢
      omega

private theorem steinitz {K : BaseField} (A : GradedAlg K)
    (us vs : List A.Carrier)
    (hind : LinIndep A us) (hspan : ∀ u ∈ us, InSpan A vs u) :
    us.length ≤ vs.length :=
  steinitz_aux A us.length us vs rfl hind hspan

private theorem dim_le_of_subset {K : BaseField} (A : GradedAlg K)
    (P Q : A.Carrier → Prop) (m n : Nat)
    (hm : HasDimAtLeast A P m) (hn : HasDimAtMost A Q n) (hPQ : ∀ x, P x → Q x) :
    m ≤ n := by
  rcases hm with ⟨us, hlus, hP, hind⟩
  rcases hn with ⟨vs, hlvs, hQ⟩
  have hle : us.length ≤ vs.length :=
    steinitz A us vs hind (fun u hu => hQ u (hPQ u (hP u hu)))
  omega

/-! ### 4. Powers, Homogeneity, and Linear Independence of Distinct Degrees -/

private theorem algPow_add {K : BaseField} (A : GradedAlg K) (x : A.Carrier) (m n : Nat) :
    algPow A x (m + n) = A.mul (algPow A x m) (algPow A x n) := by
  induction n with
  | zero => simp [algPow, A.mul_one]
  | succ n ih =>
    rw [← Nat.add_assoc, algPow, ih, algPow, A.mul_assoc]

private theorem algPow_mul_comm {K : BaseField} (A : GradedAlg K) (x : A.Carrier) (n : Nat) :
    A.mul x (algPow A x n) = algPow A x (n + 1) := by
  induction n with
  | zero => simp [algPow, A.mul_one, A.one_mul]
  | succ m ih =>
    change A.mul x (A.mul (algPow A x m) x) = A.mul (algPow A x (m + 1)) x
    rw [← A.mul_assoc, ih]

private theorem map_algPow {K : BaseField} {A B : GradedAlg K}
    (φ : GradedAlgHom A B) (x : A.Carrier) (k : Nat) :
    φ.toFun (algPow A x k) = algPow B (φ.toFun x) k := by
  induction k with
  | zero => exact φ.map_one
  | succ k ih => simp only [algPow, φ.map_mul, ih]

private theorem homog_algPow {K : BaseField} (A : GradedAlg K)
    (α : A.Carrier) (degα k : Nat) (hα : A.Homog degα α) :
    A.Homog (k * degα) (algPow A α k) := by
  induction k with
  | zero => simpa [algPow] using A.homog_one
  | succ k ih =>
    rw [Nat.succ_mul]
    exact A.homog_mul (k * degα) degα (algPow A α k) α ih hα

private theorem algPow_eq_zero_of_ge {K : BaseField} {A B : GradedAlg K}
    (φ : GradedAlgHom A B) (α : A.Carrier) (d m : Nat)
    (hd : φ.toFun (algPow A α d) = B.zero) (hdm : d ≤ m) :
    φ.toFun (algPow A α m) = B.zero := by
  have hm : m = d + (m - d) := (Nat.add_sub_of_le hdm).symm
  rw [hm, algPow_add, φ.map_mul, hd, B.zero_mul]

private theorem proj_linComb_zero_of_ne {K : BaseField} (A : GradedAlg K) (n : Nat)
    (cs : List K.Carrier) (ps : List (Nat × A.Carrier))
    (h : ∀ p ∈ ps, A.Homog p.1 p.2 ∧ p.1 ≠ n) :
    A.proj n (linComb A (cs.zip (ps.map Prod.snd))) = A.zero := by
  rw [linComb_proj]
  induction cs generalizing ps with
  | nil => rfl
  | cons c cs ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      have hp := h p (by simp)
      have hps : ∀ q ∈ ps, A.Homog q.1 q.2 ∧ q.1 ≠ n := fun q hq => h q (by simp [hq])
      simp only [List.map_cons, List.zip_cons_cons, linComb]
      rw [A.proj_homog_ne p.1 n p.2 hp.1 hp.2, A.smul_zero, A.zero_add]
      exact ih ps hps

private theorem linIndep_distinct_homog {K : BaseField} (A : GradedAlg K)
    (ps : List (Nat × A.Carrier))
    (h : ∀ p ∈ ps, A.Homog p.1 p.2 ∧ p.2 ≠ A.zero)
    (hdist : (ps.map Prod.fst).Nodup) :
    LinIndep A (ps.map Prod.snd) := by
  induction ps with
  | nil =>
    intro cs hlen _ c hc
    cases cs with
    | nil => cases hc
    | cons _ _ => cases hlen
  | cons p ps ih =>
    intro cs hlen hcomb
    cases cs with
    | nil => cases hlen
    | cons c cs =>
      simp only [List.map_cons, List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, List.nodup_cons] at hdist
      rcases hdist with ⟨hp_not_mem, hps_nodup⟩
      have hp := h p (by simp)
      have hps : ∀ q ∈ ps, A.Homog q.1 q.2 ∧ q.2 ≠ A.zero := fun q hq => h q (by simp [hq])
      have htail_proj : A.proj p.1 (linComb A (cs.zip (ps.map Prod.snd))) = A.zero := by
        apply proj_linComb_zero_of_ne A p.1 cs ps
        intro q hq
        refine ⟨(hps q hq).1, ?_⟩
        intro hqp
        apply hp_not_mem
        rw [← hqp]
        exact List.mem_map_of_mem hq
      have hproj := congrArg (A.proj p.1) hcomb
      simp only [List.map_cons, List.zip_cons_cons, linComb] at hproj
      rw [A.proj_add, A.proj_smul, A.proj_homog_eq p.1 p.2 hp.1,
          htail_proj, alg_add_zero, A.proj_zero] at hproj
      have hc0 : c = K.zero := alg_eq_zero_of_smul_eq_zero A c p.2 hp.2 hproj
      have hcomb' : linComb A (cs.zip (ps.map Prod.snd)) = A.zero := by
        simp only [List.map_cons, List.zip_cons_cons, linComb, hc0, A.zero_smul, A.zero_add] at hcomb
        exact hcomb
      intro c' hc'
      cases hc' with
      | head => exact hc0
      | tail _ hcm => exact ih hps hps_nodup cs hlen hcomb' c' hcm

private theorem mem_range_lt {a n : Nat} (h : a ∈ List.range n) : a < n := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rw [List.range_succ, List.mem_append] at h
    cases h with
    | inl h1 => exact Nat.lt_succ_of_lt (ih h1)
    | inr h2 =>
      cases h2 with
      | head => exact Nat.lt_succ_self _
      | tail _ h3 => cases h3

private theorem nodup_range_constructive (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ, List.Nodup, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    cases hb with
    | head => exact Nat.ne_of_lt (mem_range_lt ha)
    | tail _ h3 => cases h3

private theorem nodup_map_mul {degα n : Nat} (hd : degα > 0) :
    ((List.range n).map (fun k => k * degα)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact (nodup_range_constructive n).imp (fun hne heq => hne (Nat.eq_of_mul_eq_mul_right hd heq))

private theorem fr_dim_at_least {K : BaseField} {A B : GradedAlg K}
    (φ : GradedAlgHom A B) (α : A.Carrier) (degα dFR : Nat)
    (hdeg : degα > 0) (hα : A.Homog degα α) (hFR : HasFRIndex φ α dFR) :
    HasDimAtLeast B (InImg φ) dFR := by
  let ps : List (Nat × B.Carrier) :=
    (List.range dFR).map (fun k => (k * degα, φ.toFun (algPow A α k)))
  have hvs_eq : ps.map Prod.snd = (List.range dFR).map (fun k => φ.toFun (algPow A α k)) := by
    simp [ps]
  refine ⟨ps.map Prod.snd, by simp [ps], ?_, ?_⟩
  · intro v hv
    rw [hvs_eq, List.mem_map] at hv
    rcases hv with ⟨k, _, rfl⟩
    exact ⟨algPow A α k, rfl⟩
  · apply linIndep_distinct_homog B ps
    · intro p hp
      simp only [ps, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩
      exact ⟨φ.map_homog (k * degα) _ (homog_algPow A α degα k hα), hFR.1 k hk⟩
    · have hfst : ps.map Prod.fst = (List.range dFR).map (fun k => k * degα) := by
        simp [ps]
      rw [hfst]
      exact nodup_map_mul hdeg

private theorem powerList_map_hom {K : BaseField} {A B : GradedAlg K}
    (φ : GradedAlgHom A B) (α : A.Carrier) (n : Nat) :
    (powerList A α n).map φ.toFun = powerList B (φ.toFun α) n := by
  simp only [powerList, List.map_map]
  apply List.map_congr_left
  intro k _
  exact map_algPow φ α k

private theorem inSpan_powerList_trunc {K : BaseField} {A B : GradedAlg K}
    (φ : GradedAlgHom A B) (α : A.Carrier) (dFR n : Nat)
    (hzero : φ.toFun (algPow A α dFR) = B.zero) :
    ∀ v ∈ powerList B (φ.toFun α) n, InSpan B (powerList B (φ.toFun α) dFR) v := by
  intro v hv
  simp only [powerList, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨k, _, rfl⟩
  cases Nat.lt_or_ge k dFR with
  | inl hk =>
    apply inSpan_of_mem
    simp only [powerList, List.mem_map, List.mem_range]
    exact ⟨k, hk, rfl⟩
  | inr hge =>
    have h0 : algPow B (φ.toFun α) k = B.zero := by
      rw [← map_algPow φ α k]
      exact algPow_eq_zero_of_ge φ α dFR k hzero hge
    rw [h0]
    exact inSpan_zero B _

/-! ### 5. Cup-length bound helper -/

private theorem foldl_replicate_eq_algPow {K : BaseField} (B : GradedAlg K)
    (d : Nat) (x : B.Carrier) (k : Nat) :
    (List.replicate k (d, x)).foldl (fun acc p => B.mul acc p.2) B.one = algPow B x k := by
  have hgen : ∀ (n : Nat) (acc : B.Carrier),
      (List.replicate n (d, x)).foldl (fun a p => B.mul a p.2) acc = B.mul acc (algPow B x n) := by
    intro n
    induction n with
    | zero => intro acc; simp [algPow, B.mul_one]
    | succ n ih =>
      intro acc
      simp only [List.replicate_succ, List.foldl_cons]
      rw [ih (B.mul acc x), B.mul_assoc, algPow_mul_comm B x n]
  rw [hgen k B.one, B.one_mul]

/-! ### 6. Concrete GF(2) witness proofs -/

private theorem gf2Dual_linIndep (d : Nat) (hd : d > 0) :
    LinIndep (gf2DualAlg d hd) [(true, false), (false, true)] := by
  intro cs hlen hcomb c hc
  cases cs with
  | nil => cases hlen
  | cons c1 cs =>
    cases cs with
    | nil => cases hlen
    | cons c2 cs =>
      cases cs with
      | cons _ _ => cases hlen
      | nil =>
        cases c1 <;> cases c2
        · cases hc with
          | head => rfl
          | tail _ hc =>
            cases hc with
            | head => rfl
            | tail _ hc => cases hc
        · exact absurd hcomb (by intro h; cases h)
        · exact absurd hcomb (by intro h; cases h)
        · exact absurd hcomb (by intro h; cases h)

private theorem gf2Dual_spans (d : Nat) (hd : d > 0) (y : Bool × Bool) :
    InSpan (gf2DualAlg d hd) [(true, false), (false, true)] y := by
  refine ⟨[y.1, y.2], rfl, ?_⟩
  rcases y with ⟨y1, y2⟩
  cases y1 <;> cases y2 <;> rfl

private theorem gf2Deg0_linIndep : LinIndep gf2Deg0Alg [true] := by
  intro cs hlen hcomb c hc
  cases cs with
  | nil => cases hlen
  | cons c1 cs =>
    cases cs with
    | cons _ _ => cases hlen
    | nil =>
      cases c1 with
      | false =>
        cases hc with
        | head => rfl
        | tail _ hc => cases hc
      | true =>
        exact absurd hcomb (by intro h; cases h)

private theorem gf2Deg0_spans (y : Bool) : InSpan gf2Deg0Alg [true] y := by
  refine ⟨[y], rfl, ?_⟩
  cases y <;> rfl

private theorem witness_projTwoToOne :
    HasFRIndex projTwoToOne (false, true, false) 1 ∧
    HasGiventalIndex projTwoToOne 2 := by
  constructor
  · constructor
    · intro k hk
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      intro h; cases h
    · rfl
  · constructor
    · refine ⟨[(true, false), (false, true)], rfl, ?_, gf2Dual_linIndep 2 (by decide)⟩
      intro v hv
      cases hv with
      | head => exact ⟨(true, false, false), rfl⟩
      | tail _ hv =>
        cases hv with
        | head => exact ⟨(false, false, true), rfl⟩
        | tail _ hv => cases hv
    · refine ⟨[(true, false), (false, true)], Nat.le_refl 2, ?_⟩
      intro y _
      exact gf2Dual_spans 2 (by decide) y

private theorem witness_inclDiskToCircle :
    HasGiventalIndex inclDiskToCircle 1 ∧
    HasCupLength (gf2DualAlg 1 (by decide)) 1 ∧
    HasCupLength gf2Deg0Alg 0 ∧
    HasBettiSum (gf2DualAlg 1 (by decide)) 2 ∧
    HasBettiSum gf2Deg0Alg 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- HasGiventalIndex inclDiskToCircle 1
    constructor
    · refine ⟨[(true, false)], rfl, ?_, ?_⟩
      · intro v hv
        cases hv with
        | head => exact ⟨true, rfl⟩
        | tail _ hv => cases hv
      · intro cs hlen hcomb c hc
        cases cs with
        | nil => cases hlen
        | cons c1 cs =>
          cases cs with
          | cons _ _ => cases hlen
          | nil =>
            cases c1 with
            | false =>
              cases hc with
              | head => rfl
              | tail _ hc => cases hc
            | true =>
              exact absurd hcomb (by intro h; cases h)
    · refine ⟨[(true, false)], Nat.le_refl 1, ?_⟩
      intro y hy
      rcases hy with ⟨x, rfl⟩
      refine ⟨[x], rfl, ?_⟩
      cases x <;> rfl
  · -- HasCupLength (gf2DualAlg 1 _) 1
    constructor
    · refine ⟨[(1, (false, true))], rfl, ?_, fun h => by cases h⟩
      intro p hp
      cases hp with
      | head => exact ⟨by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      | tail _ hp => cases hp
    · intro h2
      rcases h2 with ⟨xs, hlen, hpos, hne⟩
      cases xs with
      | nil => cases hlen
      | cons p1 rest =>
        cases rest with
        | nil => cases hlen
        | cons p2 rest2 =>
          cases rest2 with
          | cons _ _ => cases hlen
          | nil =>
            have hp1 := hpos p1 (by simp)
            have hp2 := hpos p2 (by simp)
            have h1fst : p1.2.1 = false := by
              rcases hp1.2 with ⟨h0, _⟩ | ⟨_, hf⟩ | h0
              · exact absurd h0 (Nat.ne_of_gt hp1.1)
              · exact hf
              · rw [h0]
            have h2fst : p2.2.1 = false := by
              rcases hp2.2 with ⟨h0, _⟩ | ⟨_, hf⟩ | h0
              · exact absurd h0 (Nat.ne_of_gt hp2.1)
              · exact hf
              · rw [h0]
            apply hne
            rcases p1 with ⟨d1, ⟨a1, b1⟩⟩
            rcases p2 with ⟨d2, ⟨a2, b2⟩⟩
            simp only at h1fst h2fst
            subst h1fst; subst h2fst
            cases b1 <;> cases b2 <;> rfl
  · -- HasCupLength gf2Deg0Alg 0
    constructor
    · exact ⟨[], rfl, (fun _ hp => by cases hp), (fun h => by cases h)⟩
    · intro h1
      rcases h1 with ⟨xs, hlen, hpos, hne⟩
      cases xs with
      | nil => cases hlen
      | cons p1 rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hp1 := hpos p1 (by simp)
          have h1z : p1.2 = false := by
            rcases hp1.2 with h0 | hf
            · exact absurd h0 (Nat.ne_of_gt hp1.1)
            · exact hf
          apply hne
          show (true && p1.2) = false
          rw [h1z]; rfl
  · -- HasBettiSum (gf2DualAlg 1 _) 2
    exact ⟨⟨[(true, false), (false, true)], rfl, fun _ _ => trivial,
            gf2Dual_linIndep 1 (by decide)⟩,
           ⟨[(true, false), (false, true)], Nat.le_refl 2,
            fun y _ => gf2Dual_spans 1 (by decide) y⟩⟩
  · -- HasBettiSum gf2Deg0Alg 1
    exact ⟨⟨[true], rfl, fun _ _ => trivial, gf2Deg0_linIndep⟩,
           ⟨[true], Nat.le_refl 1, fun y _ => gf2Deg0_spans y⟩⟩

end OMA.P_mo_321179

theorem OMA.solution : type_of% @OMA.S_mo_321179.main := by
  open OMA.S_mo_321179 OMA.P_mo_321179 in
  refine ⟨?_, ?_, ?_, witness_projTwoToOne, witness_inclDiskToCircle⟩
  · -- Conjunct 1: Index inequalities & singly-generated equality
    intro K A B φ α degα dFR dGiv c b hdeg hα hFR
    have hAtLeast : HasDimAtLeast B (InImg φ) dFR :=
      fr_dim_at_least φ α degα dFR hdeg hα hFR
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- ind_α(φ) ≤ ind̃(φ)
      intro hGiv
      exact dim_le_of_subset B (InImg φ) (InImg φ) dFR dGiv hAtLeast hGiv.2 (fun _ h => h)
    · -- ind̃(φ) ≤ BS(B)
      intro hGiv hBS
      exact dim_le_of_subset B (InImg φ) (fun _ => True) dGiv b hGiv.1 hBS.2 (fun _ _ => trivial)
    · -- ind_α(φ) ≤ CL(B) + 1
      intro hCL
      cases dFR with
      | zero => exact Nat.zero_le _
      | succ k =>
        cases Nat.lt_or_ge c k with
        | inr hkc => exact Nat.succ_le_succ hkc
        | inl hck =>
          exfalso
          have hne_c1 : algPow B (φ.toFun α) (c + 1) ≠ B.zero := by
            intro hz
            apply hFR.1 k (Nat.lt_succ_self k)
            rw [map_algPow φ α k]
            have hkm : k = (c + 1) + (k - (c + 1)) := (Nat.add_sub_of_le hck).symm
            rw [hkm, algPow_add, hz, B.zero_mul]
          apply hCL.2
          refine ⟨List.replicate (c + 1) (degα, φ.toFun α), by simp, ?_, ?_⟩
          · intro p hp
            rw [List.eq_of_mem_replicate hp]
            exact ⟨hdeg, φ.map_homog degα α hα⟩
          · rw [foldl_replicate_eq_algPow]
            exact hne_c1
    · -- IsSinglyGenerated A α → HasGiventalIndex φ dFR
      intro hGen
      refine ⟨hAtLeast, ?_⟩
      refine ⟨powerList B (φ.toFun α) dFR, by simp [powerList], ?_⟩
      intro y hy
      rcases hy with ⟨x, rfl⟩
      rcases hGen x with ⟨n, cs, hlen, hcx⟩
      have hy_span : InSpan B (powerList B (φ.toFun α) n) (φ.toFun x) := by
        refine ⟨cs, by simp [powerList, hlen], ?_⟩
        rw [← powerList_map_hom φ α n, ← linComb_map_hom φ cs (powerList A α n), hcx]
      exact inSpan_trans B (powerList B (φ.toFun α) n) (powerList B (φ.toFun α) dFR) (φ.toFun x)
        (inSpan_powerList_trunc φ α dFR n hFR.2) hy_span
  · -- Conjunct 2: Monotonicity under equivariant factorizations
    intro K A BX BY φY ψ α dX dY gX gY
    constructor
    · intro hFRX hFRY
      cases Nat.lt_or_ge dY dX with
      | inr hle => exact hle
      | inl hlt =>
        exfalso
        apply hFRX.1 dY hlt
        change ψ.toFun (φY.toFun (algPow A α dY)) = BX.zero
        rw [hFRY.2, ψ.map_zero]
    · intro hGivX hGivY
      rcases hGivY.2 with ⟨vs, hlen, hspan⟩
      have hMostX : HasDimAtMost BX (InImg (ψ.comp φY)) gY := by
        refine ⟨vs.map ψ.toFun, by simp [hlen], ?_⟩
        intro z hz
        rcases hz with ⟨x, rfl⟩
        rcases hspan (φY.toFun x) ⟨x, rfl⟩ with ⟨cs, hclen, hcx⟩
        refine ⟨cs, by simp [hclen], ?_⟩
        rw [← linComb_map_hom ψ cs vs, hcx]
        rfl
      exact dim_le_of_subset BX (InImg (ψ.comp φY)) (InImg (ψ.comp φY)) gX gY
        hGivX.1 hMostX (fun _ h => h)
  · -- Conjunct 3: Subadditivity & critical-set jump
    intro K A B BU BV φ rU rV α dX dU dV hAnn hFRX hFRU hFRV
    have hzero : φ.toFun (algPow A α (dU + dV)) = B.zero := by
      rw [algPow_add, φ.map_mul]
      exact hAnn _ _ hFRU.2 hFRV.2
    have hle : dX ≤ dU + dV := by
      cases Nat.lt_or_ge (dU + dV) dX with
      | inr h => exact h
      | inl hgt =>
        exfalso
        exact hFRX.1 (dU + dV) hgt hzero
    exact ⟨hle, fun hgt => by omega⟩
