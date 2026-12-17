import OMAStatements.S_mo_95088

open OMA.S_mo_95088

private def flipSign (n : Nat) (s : Int) : Int :=
  if n % 2 = 0 then s else -s

private lemma flipSign_zero (s : Int) : flipSign 0 s = s := rfl

private lemma flipSign_add (m n : Nat) (s : Int) :
    flipSign (m + n) s = flipSign m (flipSign n s) := by
  unfold flipSign
  rw [Nat.add_mod]
  by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
  · simp [hm, hn]
  · have hn1 : n % 2 = 1 := by omega
    simp [hm, hn1]
  · have hm1 : m % 2 = 1 := by omega
    simp [hm1, hn]
  · have hm1 : m % 2 = 1 := by omega
    have hn1 : n % 2 = 1 := by omega
    simp [hm1, hn1]

private lemma flipSign_two_mul (n : Nat) (s : Int) :
    flipSign (n + n) s = s := by
  unfold flipSign
  have h : (n + n) % 2 = 0 := by omega
  simp [h]

private lemma flipSign_mul_left (n : Nat) (s1 s2 : Int) :
    s1 * flipSign n s2 = flipSign n (s1 * s2) := by
  unfold flipSign
  split
  · rfl
  · exact Int.mul_neg s1 s2

private lemma flipSign_mul_right (n : Nat) (s1 s2 : Int) :
    flipSign n s1 * s2 = flipSign n (s1 * s2) := by
  unfold flipSign
  split
  · rfl
  · exact Int.neg_mul s1 s2

private lemma strictlySorted_tail {a : Nat} {t : List Nat}
    (h : StrictlySorted (a :: t)) : StrictlySorted t := by
  cases t with
  | nil => trivial
  | cons b t' => exact h.2

private lemma strictlySorted_head_lt_mem {a : Nat} {t : List Nat}
    (h : StrictlySorted (a :: t)) : ∀ x, x ∈ t → a < x := by
  induction t generalizing a with
  | nil => intro x hx; cases hx
  | cons b t' ih =>
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hxt => exact Nat.lt_trans h.1 (ih h.2 x hxt)

private lemma strictlySorted_cons {a : Nat} {t : List Nat}
    (ht : StrictlySorted t) (hlt : ∀ x, x ∈ t → a < x) : StrictlySorted (a :: t) := by
  cases t with
  | nil => trivial
  | cons b t' => exact ⟨hlt b List.mem_cons_self, ht⟩

private lemma extMulBasis_mem : ∀ (I J : List Nat) (s : Int) (K : List Nat),
    extMulBasis I J = some (s, K) → ∀ x, x ∈ K ↔ x ∈ I ∨ x ∈ J
  | [], J, s, K, h => by
    simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    intro x
    simp
  | a :: I', [], s, K, h => by
    simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    intro x
    simp
  | a :: I', b :: J', s, K, h => by
    unfold extMulBasis at h
    by_cases hab : a < b
    · rw [if_pos hab] at h
      cases hm : extMulBasis I' (b :: J') with
      | none => rw [hm] at h; cases h
      | some p =>
        rw [hm] at h
        cases h
        intro x
        have ih := extMulBasis_mem I' (b :: J') p.1 p.2 hm x
        simp only [List.mem_cons] at ih ⊢
        exact ⟨fun h => h.elim (fun ha => Or.inl (Or.inl ha)) (fun hp => (ih.mp hp).elim (fun hi => Or.inl (Or.inr hi)) Or.inr), fun h => h.elim (fun ha => ha.elim Or.inl (fun hi => Or.inr (ih.mpr (Or.inl hi)))) (fun hj => Or.inr (ih.mpr (Or.inr hj)))⟩
    · rw [if_neg hab] at h
      by_cases hba : b < a
      · rw [if_pos hba] at h
        cases hm : extMulBasis (a :: I') J' with
        | none => rw [hm] at h; cases h
        | some p =>
          rw [hm] at h
          cases h
          intro x
          have ih := extMulBasis_mem (a :: I') J' p.1 p.2 hm x
          simp only [List.mem_cons] at ih ⊢
          exact ⟨fun h => h.elim (fun hb => Or.inr (Or.inl hb)) (fun hp => (ih.mp hp).elim Or.inl (fun hj => Or.inr (Or.inr hj))), fun h => h.elim (fun hi => Or.inr (ih.mpr (Or.inl hi))) (fun hb => hb.elim Or.inl (fun hj => Or.inr (ih.mpr (Or.inr hj))))⟩
      · rw [if_neg hba] at h; cases h

private lemma extMulBasis_len_deg_sign : ∀ (I J : List Nat) (s : Int) (K : List Nat),
    extMulBasis I J = some (s, K) →
      K.length = I.length + J.length ∧
      totalDeg K = totalDeg I + totalDeg J ∧
      (s = 1 ∨ s = -1)
  | [], J, s, K, h => by
    simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp, by simp [totalDeg], Or.inl rfl⟩
  | a :: I', [], s, K, h => by
    simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp, by simp [totalDeg], Or.inl rfl⟩
  | a :: I', b :: J', s, K, h => by
    unfold extMulBasis at h
    by_cases hab : a < b
    · rw [if_pos hab] at h
      cases hm : extMulBasis I' (b :: J') with
      | none => rw [hm] at h; cases h
      | some p =>
        rw [hm] at h
        cases h
        rcases extMulBasis_len_deg_sign I' (b :: J') p.1 p.2 hm with ⟨hlen, hdeg, hsign⟩
        refine ⟨by simp [hlen]; omega, by simp [totalDeg, hdeg]; omega, hsign⟩
    · rw [if_neg hab] at h
      by_cases hba : b < a
      · rw [if_pos hba] at h
        cases hm : extMulBasis (a :: I') J' with
        | none => rw [hm] at h; cases h
        | some p =>
          rw [hm] at h
          cases h
          rcases extMulBasis_len_deg_sign (a :: I') J' p.1 p.2 hm with ⟨hlen, hdeg, hsign⟩
          refine ⟨by simp [hlen]; omega, by simp [totalDeg, hdeg]; omega, ?_⟩
          split
          · exact hsign
          · rcases hsign with hp | hp <;> simp [hp]
      · rw [if_neg hba] at h; cases h

private lemma extMulBasis_sorted : ∀ (I J : List Nat) (s : Int) (K : List Nat),
    StrictlySorted I → StrictlySorted J → extMulBasis I J = some (s, K) → StrictlySorted K
  | [], J, s, K, _, hJ, h => by
    simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact hJ
  | a :: I', [], s, K, hI, _, h => by
    simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact hI
  | a :: I', b :: J', s, K, hI, hJ, h => by
    unfold extMulBasis at h
    by_cases hab : a < b
    · rw [if_pos hab] at h
      cases hm : extMulBasis I' (b :: J') with
      | none => rw [hm] at h; cases h
      | some p =>
        rw [hm] at h
        cases h
        have hK := extMulBasis_sorted I' (b :: J') p.1 p.2 (strictlySorted_tail hI) hJ hm
        apply strictlySorted_cons hK
        intro x hx
        rcases (extMulBasis_mem I' (b :: J') p.1 p.2 hm x).mp hx with hxI | hxJ
        · exact strictlySorted_head_lt_mem hI x hxI
        · cases hxJ with
          | head => exact hab
          | tail _ hxJ' => exact Nat.lt_trans hab (strictlySorted_head_lt_mem hJ x hxJ')
    · rw [if_neg hab] at h
      by_cases hba : b < a
      · rw [if_pos hba] at h
        cases hm : extMulBasis (a :: I') J' with
        | none => rw [hm] at h; cases h
        | some p =>
          rw [hm] at h
          cases h
          have hK := extMulBasis_sorted (a :: I') J' p.1 p.2 hI (strictlySorted_tail hJ) hm
          apply strictlySorted_cons hK
          intro x hx
          rcases (extMulBasis_mem (a :: I') J' p.1 p.2 hm x).mp hx with hxI | hxJ
          · cases hxI with
            | head => exact hba
            | tail _ hxI' => exact Nat.lt_trans hba (strictlySorted_head_lt_mem hI x hxI')
          · exact strictlySorted_head_lt_mem hJ x hxJ
      · rw [if_neg hba] at h; cases h

private lemma extMulBasis_comm_aux : ∀ (I J : List Nat),
    (extMulBasis I J = none → extMulBasis J I = none) ∧
    (∀ s K, extMulBasis I J = some (s, K) →
      extMulBasis J I = some (flipSign (I.length * J.length) s, K))
  | [], J => by
    cases J with
    | nil =>
      refine ⟨fun h => (by simp [extMulBasis] at h), fun s K h => ?_⟩
      simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [extMulBasis, flipSign]
    | cons b J' =>
      refine ⟨fun h => (by simp [extMulBasis] at h), fun s K h => ?_⟩
      simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [extMulBasis, flipSign]
  | a :: I', [] => by
    refine ⟨fun h => (by simp [extMulBasis] at h), fun s K h => ?_⟩
    simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [extMulBasis, flipSign]
  | a :: I', b :: J' => by
    by_cases hab : a < b
    · have hba : ¬ (b < a) := by omega
      rcases extMulBasis_comm_aux I' (b :: J') with ⟨ihNone, ihSome⟩
      constructor
      · intro h
        unfold extMulBasis at h ⊢
        rw [if_pos hab] at h
        rw [if_neg hba, if_pos hab]
        cases hm : extMulBasis I' (b :: J') with
        | none =>
          rw [ihNone hm]
        | some p =>
          rw [hm] at h; cases h
      · intro s K h
        unfold extMulBasis at h ⊢
        rw [if_pos hab] at h
        rw [if_neg hba, if_pos hab]
        cases hm : extMulBasis I' (b :: J') with
        | none => rw [hm] at h; cases h
        | some p =>
          rw [hm] at h
          cases h
          rw [ihSome p.1 p.2 hm]
          have hmul : (a :: I').length * (b :: J').length =
              (b :: J').length + I'.length * (b :: J').length := by
            simp only [List.length_cons]
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          rw [hmul, flipSign_add]
          rfl
    · by_cases hba : b < a
      · rcases extMulBasis_comm_aux (a :: I') J' with ⟨ihNone, ihSome⟩
        constructor
        · intro h
          unfold extMulBasis at h ⊢
          rw [if_neg hab, if_pos hba] at h
          rw [if_pos hba]
          cases hm : extMulBasis (a :: I') J' with
          | none =>
            rw [ihNone hm]
          | some p =>
            rw [hm] at h; cases h
        · intro s K h
          unfold extMulBasis at h ⊢
          rw [if_neg hab, if_pos hba] at h
          rw [if_pos hba]
          cases hm : extMulBasis (a :: I') J' with
          | none => rw [hm] at h; cases h
          | some p =>
            rw [hm] at h
            cases h
            rw [ihSome p.1 p.2 hm]
            have hmul : (a :: I').length * (b :: J').length =
                (a :: I').length * J'.length + (a :: I').length := by
              simp only [List.length_cons]
              rw [Nat.mul_add, Nat.mul_one]
            change some (flipSign ((a :: I').length * J'.length) p.1, b :: p.2) =
              some (flipSign ((a :: I').length * (b :: J').length)
                (flipSign (a :: I').length p.1), b :: p.2)
            rw [hmul, flipSign_add ((a :: I').length * J'.length) (a :: I').length, ← flipSign_add (a :: I').length (a :: I').length, flipSign_two_mul]
      · constructor
        · intro _
          unfold extMulBasis
          rw [if_neg hba, if_neg hab]
        · intro s K h
          unfold extMulBasis at h
          rw [if_neg hab, if_neg hba] at h
          cases h

private lemma totalDeg_mod_two {I : List Nat} (hodd : AllOdd I) :
    totalDeg I % 2 = I.length % 2 := by
  induction I with
  | nil => rfl
  | cons a t ih =>
    have ha : a % 2 = 1 := hodd a List.mem_cons_self
    have ht : AllOdd t := fun d hd => hodd d (List.mem_cons_of_mem a hd)
    have iht := ih ht
    simp only [totalDeg, List.length_cons]
    omega

private lemma part1 (I J : List Nat) (hI : StrictlySorted I) (hJ : StrictlySorted J) :
    (∀ s K, extMulBasis I J = some (s, K) →
      StrictlySorted K ∧
      K.length = I.length + J.length ∧
      totalDeg K = totalDeg I + totalDeg J ∧
      (s = 1 ∨ s = -1)) ∧
    (extMulBasis I J = none ↔ extMulBasis J I = none) ∧
    (AllOdd I → AllOdd J → ∀ s K, extMulBasis I J = some (s, K) →
      extMulBasis J I = some (if (totalDeg I * totalDeg J) % 2 = 0 then s else -s, K)) ∧
    (I ≠ [] → extMulBasis I I = none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s K h
    rcases extMulBasis_len_deg_sign I J s K h with ⟨hlen, hdeg, hsign⟩
    exact ⟨extMulBasis_sorted I J s K hI hJ h, hlen, hdeg, hsign⟩
  · exact ⟨(extMulBasis_comm_aux I J).1, (extMulBasis_comm_aux J I).1⟩
  · intro hoddI hoddJ s K h
    have hc := (extMulBasis_comm_aux I J).2 s K h
    have hmod : (totalDeg I * totalDeg J) % 2 = (I.length * J.length) % 2 := by
      rw [Nat.mul_mod, totalDeg_mod_two hoddI, totalDeg_mod_two hoddJ, ← Nat.mul_mod]
    unfold flipSign at hc
    rwa [← hmod] at hc
  · intro hne
    cases I with
    | nil => exact absurd rfl hne
    | cons a t =>
      unfold extMulBasis
      simp

private lemma extMulBasis_nil_left (I : List Nat) : extMulBasis [] I = some (1, I) := by unfold extMulBasis; rfl

private lemma extMulBasis_nil_right (I : List Nat) : extMulBasis I [] = some (1, I) := by
  cases I <;> (unfold extMulBasis; rfl)

private lemma extMulBasis_lt {a b : Nat} {I' J' : List Nat} (hab : a < b) :
    extMulBasis (a :: I') (b :: J') =
      match extMulBasis I' (b :: J') with
      | none => none
      | some (s, K) => some (s, a :: K) := by
  conv_lhs => unfold extMulBasis
  rw [if_pos hab]
  rfl

private lemma extMulBasis_gt {a b : Nat} {I' J' : List Nat} (hba : b < a) :
    extMulBasis (a :: I') (b :: J') =
      match extMulBasis (a :: I') J' with
      | none => none
      | some (s, K) => some (flipSign (a :: I').length s, b :: K) := by
  have hab : ¬ (a < b) := by omega
  conv_lhs => unfold extMulBasis
  rw [if_neg hab, if_pos hba]
  rfl

private lemma extMulOpt_cons (a : Nat) (x : Option (Int × List Nat)) (K : List Nat)
    (hlt : ∀ b, b ∈ K → a < b) :
    extMulOpt (match x with | none => none | some (s, IJ) => some (s, a :: IJ)) K =
    match extMulOpt x K with | none => none | some (s, IJK) => some (s, a :: IJK) := by
  cases x with
  | none => rfl
  | some p =>
    cases K with
    | nil =>
      simp [extMulOpt, extMulBasis_nil_right]
    | cons c K' =>
      have hac : a < c := hlt c List.mem_cons_self
      simp only [extMulOpt, extMulBasis, if_pos hac]
      cases extMulBasis p.2 (c :: K') with
      | none => rfl
      | some q => rfl

private lemma extMulOptR_cons (a : Nat) (I : List Nat) (y : Option (Int × List Nat))
    (hlt : ∀ b, b ∈ I → a < b) :
    extMulOptR I (match y with | none => none | some (s, JK) => some (s, a :: JK)) =
    match extMulOptR I y with
    | none => none
    | some (s, IJK) => some (flipSign I.length s, a :: IJK) := by
  cases y with
  | none => rfl
  | some p =>
    cases I with
    | nil =>
      simp [extMulOptR, extMulBasis_nil_left, flipSign_zero]
    | cons b I' =>
      have hab : a < b := hlt b List.mem_cons_self
      have hba : ¬ (b < a) := by omega
      simp only [extMulOptR, extMulBasis, if_neg hba, if_pos hab]
      cases extMulBasis (b :: I') p.2 with
      | none => rfl
      | some q =>
        simp only [Option.some.injEq, Prod.mk.injEq, and_true]
        exact flipSign_mul_right (b :: I').length q.1 p.1

private lemma extMulOpt_flip (n : Nat) (x : Option (Int × List Nat)) (K : List Nat) :
    extMulOpt (match x with | none => none | some (s, IJ) => some (flipSign n s, IJ)) K =
    match extMulOpt x K with | none => none | some (s, IJK) => some (flipSign n s, IJK) := by
  cases x with
  | none => rfl
  | some p =>
    simp only [extMulOpt]
    cases extMulBasis p.2 K with
    | none => rfl
    | some q =>
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      exact flipSign_mul_right n p.1 q.1

private lemma extMulOptR_flip (n : Nat) (I : List Nat) (y : Option (Int × List Nat)) :
    extMulOptR I (match y with | none => none | some (s, JK) => some (flipSign n s, JK)) =
    match extMulOptR I y with | none => none | some (s, IJK) => some (flipSign n s, IJK) := by
  cases y with
  | none => rfl
  | some p =>
    simp only [extMulOptR]
    cases extMulBasis I p.2 with
    | none => rfl
    | some q =>
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      exact flipSign_mul_left n q.1 p.1

private lemma extMulBasis_assoc_aux :
    ∀ (I J K : List Nat), StrictlySorted I → StrictlySorted J → StrictlySorted K →
      extMulOpt (extMulBasis I J) K = extMulOptR I (extMulBasis J K)
  | [], J, K, _, _, _ => by
    simp only [extMulBasis_nil_left, extMulOpt, extMulOptR]
  | a :: I', [], K, _, _, _ => by
    simp only [extMulBasis_nil_right, extMulBasis_nil_left, extMulOpt, extMulOptR]
    cases extMulBasis (a :: I') K <;> simp
  | a :: I', b :: J', [], _, _, _ => by
    simp only [extMulBasis_nil_right, extMulOpt, extMulOptR]
  | a :: I', b :: J', c :: K', hI, hJ, hK => by
    have hI' := strictlySorted_tail hI
    have hJ' := strictlySorted_tail hJ
    have hK' := strictlySorted_tail hK
    by_cases hab : a < b
    · by_cases hac : a < c
      · -- a is strictly smallest
        have h1 : extMulBasis (a :: I') (b :: J') =
            match extMulBasis I' (b :: J') with
            | none => none
            | some (s, IJ) => some (s, a :: IJ) := by
          exact extMulBasis_lt hab
        rw [h1]
        have hltK : ∀ x, x ∈ c :: K' → a < x := by
          intro x hx
          cases hx with
          | head => exact hac
          | tail _ hxt => exact Nat.lt_trans hac (strictlySorted_head_lt_mem hK x hxt)
        rw [extMulOpt_cons a _ (c :: K') hltK]
        have ih := extMulBasis_assoc_aux I' (b :: J') (c :: K') hI' hJ hK
        rw [ih]
        cases hjk : extMulBasis (b :: J') (c :: K') with
        | none => rfl
        | some p =>
          simp only [extMulOptR]
          cases hjkL : p.2 with
          | nil =>
            have hlen := (extMulBasis_len_deg_sign (b :: J') (c :: K') p.1 p.2 hjk).1
            rw [hjkL] at hlen
            simp at hlen
          | cons d ds =>
            have hdmem : d ∈ b :: J' ∨ d ∈ c :: K' :=
              (extMulBasis_mem (b :: J') (c :: K') p.1 p.2 hjk d).mp (by rw [hjkL]; exact List.mem_cons_self)
            have had : a < d := by
              rcases hdmem with hdJ | hdK
              · cases hdJ with
                | head => exact hab
                | tail _ hdJ' => exact Nat.lt_trans hab (strictlySorted_head_lt_mem hJ d hdJ')
              · exact hltK d hdK
            simp only [extMulBasis, if_pos had]
            cases extMulBasis I' (d :: ds) with
            | none => rfl
            | some q => rfl
      · by_cases hca : c < a
        · -- c is strictly smallest (c < a < b)
          have hcb : c < b := Nat.lt_trans hca hab
          have hbc : ¬ (b < c) := by omega
          have h2 : extMulBasis (b :: J') (c :: K') =
              match extMulBasis (b :: J') K' with
              | none => none
              | some (s, JK) => some (flipSign (b :: J').length s, c :: JK) := by
            exact extMulBasis_gt hcb
          rw [h2]
          have hltI : ∀ x, x ∈ a :: I' → c < x := by
            intro x hx
            cases hx with
            | head => exact hca
            | tail _ hxt => exact Nat.lt_trans hca (strictlySorted_head_lt_mem hI x hxt)
          have hstep : extMulOptR (a :: I')
              (match extMulBasis (b :: J') K' with
               | none => none
               | some (s, JK) => some (flipSign (b :: J').length s, c :: JK)) =
              match extMulOptR (a :: I') (extMulBasis (b :: J') K') with
              | none => none
              | some (s, IJK) =>
                some (flipSign (a :: I').length (flipSign (b :: J').length s), c :: IJK) := by
            cases hjk : extMulBasis (b :: J') K' with
            | none => rfl
            | some p =>
              have hcon := extMulOptR_cons c (a :: I') (some (flipSign (b :: J').length p.1, p.2)) hltI
              dsimp only at hcon
              rw [hcon]
              have hfl := extMulOptR_flip (b :: J').length (a :: I') (some p)
              dsimp only at hfl
              rw [hfl]
              cases extMulOptR (a :: I') (some p) with
              | none => rfl
              | some q => rfl
          rw [hstep]
          have ih := extMulBasis_assoc_aux (a :: I') (b :: J') K' hI hJ hK'
          rw [← ih]
          cases hij : extMulBasis (a :: I') (b :: J') with
          | none => rfl
          | some p =>
            simp only [extMulOpt]
            have hlen := (extMulBasis_len_deg_sign (a :: I') (b :: J') p.1 p.2 hij).1
            cases hijL : p.2 with
            | nil => rw [hijL] at hlen; simp at hlen
            | cons d ds =>
              have hdmem : d ∈ a :: I' ∨ d ∈ b :: J' :=
                (extMulBasis_mem (a :: I') (b :: J') p.1 p.2 hij d).mp (by rw [hijL]; exact List.mem_cons_self)
              have hcd : c < d := by
                rcases hdmem with hdI | hdJ
                · exact hltI d hdI
                · cases hdJ with
                  | head => exact hcb
                  | tail _ hdJ' => exact Nat.lt_trans hcb (strictlySorted_head_lt_mem hJ d hdJ')
              have hdc : ¬ (d < c) := by omega
              simp only [extMulBasis, if_neg hdc, if_pos hcd]
              cases extMulBasis (d :: ds) K' with
              | none => rfl
              | some q =>
                simp only [Option.some.injEq, Prod.mk.injEq, and_true]
                change p.1 * flipSign (d :: ds).length q.1 =
                  flipSign (a :: I').length (flipSign (b :: J').length (p.1 * q.1))
                rw [flipSign_mul_left, ← flipSign_add, ← hijL, hlen]
        · -- a = c < b: both sides are none
          have heq : a = c := by omega
          subst heq
          have h1 : extMulBasis (a :: I') (b :: J') =
              match extMulBasis I' (b :: J') with
              | none => none
              | some (s, IJ) => some (s, a :: IJ) := by
            exact extMulBasis_lt hab
          have h2 : extMulBasis (b :: J') (a :: K') =
              match extMulBasis (b :: J') K' with
              | none => none
              | some (s, JK) => some (flipSign (b :: J').length s, a :: JK) := by
            exact extMulBasis_gt hab
          rw [h1, h2]
          have hL : extMulOpt (match extMulBasis I' (b :: J') with
              | none => none | some (s, IJ) => some (s, a :: IJ)) (a :: K') = none := by
            cases extMulBasis I' (b :: J') with
            | none => rfl
            | some p => simp [extMulOpt, extMulBasis]
          have hR : extMulOptR (a :: I') (match extMulBasis (b :: J') K' with
              | none => none | some (s, JK) => some (flipSign (b :: J').length s, a :: JK)) = none := by
            cases extMulBasis (b :: J') K' with
            | none => rfl
            | some p => simp [extMulOptR, extMulBasis]
          rw [hL, hR]
    · by_cases hba : b < a
      · by_cases hbc : b < c
        · -- b is strictly smallest
          have h1 : extMulBasis (a :: I') (b :: J') =
              match extMulBasis (a :: I') J' with
              | none => none
              | some (s, IJ) => some (flipSign (a :: I').length s, b :: IJ) := by
            exact extMulBasis_gt hba
          have h2 : extMulBasis (b :: J') (c :: K') =
              match extMulBasis J' (c :: K') with
              | none => none
              | some (s, JK) => some (s, b :: JK) := by
            exact extMulBasis_lt hbc
          rw [h1, h2]
          have hltK : ∀ x, x ∈ c :: K' → b < x := by
            intro x hx
            cases hx with
            | head => exact hbc
            | tail _ hxt => exact Nat.lt_trans hbc (strictlySorted_head_lt_mem hK x hxt)
          have hltI : ∀ x, x ∈ a :: I' → b < x := by
            intro x hx
            cases hx with
            | head => exact hba
            | tail _ hxt => exact Nat.lt_trans hba (strictlySorted_head_lt_mem hI x hxt)
          have hL : extMulOpt (match extMulBasis (a :: I') J' with
              | none => none
              | some (s, IJ) => some (flipSign (a :: I').length s, b :: IJ)) (c :: K') =
              match extMulOpt (extMulBasis (a :: I') J') (c :: K') with
              | none => none
              | some (s, IJK) => some (flipSign (a :: I').length s, b :: IJK) := by
            cases hij : extMulBasis (a :: I') J' with
            | none => rfl
            | some p =>
              have hcon := extMulOpt_cons b (some (flipSign (a :: I').length p.1, p.2)) (c :: K') hltK
              dsimp only at hcon
              rw [hcon]
              have hfl := extMulOpt_flip (a :: I').length (some p) (c :: K')
              dsimp only at hfl
              rw [hfl]
              cases extMulOpt (some p) (c :: K') with
              | none => rfl
              | some q => rfl
          rw [hL, extMulOptR_cons b (a :: I') _ hltI]
          have ih := extMulBasis_assoc_aux (a :: I') J' (c :: K') hI hJ' hK
          rw [ih]
        · by_cases hcb : c < b
          · -- c is strictly smallest (c < b < a)
            have hca : c < a := Nat.lt_trans hcb hba
            have h2 : extMulBasis (b :: J') (c :: K') =
                match extMulBasis (b :: J') K' with
                | none => none
                | some (s, JK) => some (flipSign (b :: J').length s, c :: JK) := by
              exact extMulBasis_gt hcb
            rw [h2]
            have hltI : ∀ x, x ∈ a :: I' → c < x := by
              intro x hx
              cases hx with
              | head => exact hca
              | tail _ hxt => exact Nat.lt_trans hca (strictlySorted_head_lt_mem hI x hxt)
            have hstep : extMulOptR (a :: I')
                (match extMulBasis (b :: J') K' with
                 | none => none
                 | some (s, JK) => some (flipSign (b :: J').length s, c :: JK)) =
                match extMulOptR (a :: I') (extMulBasis (b :: J') K') with
                | none => none
                | some (s, IJK) =>
                  some (flipSign (a :: I').length (flipSign (b :: J').length s), c :: IJK) := by
              cases hjk : extMulBasis (b :: J') K' with
              | none => rfl
              | some p =>
                have hcon := extMulOptR_cons c (a :: I') (some (flipSign (b :: J').length p.1, p.2)) hltI
                dsimp only at hcon
                rw [hcon]
                have hfl := extMulOptR_flip (b :: J').length (a :: I') (some p)
                dsimp only at hfl
                rw [hfl]
                cases extMulOptR (a :: I') (some p) with
                | none => rfl
                | some q => rfl
            rw [hstep]
            have ih := extMulBasis_assoc_aux (a :: I') (b :: J') K' hI hJ hK'
            rw [← ih]
            cases hij : extMulBasis (a :: I') (b :: J') with
            | none => rfl
            | some p =>
              simp only [extMulOpt]
              have hlen := (extMulBasis_len_deg_sign (a :: I') (b :: J') p.1 p.2 hij).1
              cases hijL : p.2 with
              | nil => rw [hijL] at hlen; simp at hlen
              | cons d ds =>
                have hdmem : d ∈ a :: I' ∨ d ∈ b :: J' :=
                  (extMulBasis_mem (a :: I') (b :: J') p.1 p.2 hij d).mp (by rw [hijL]; exact List.mem_cons_self)
                have hcd : c < d := by
                  rcases hdmem with hdI | hdJ
                  · exact hltI d hdI
                  · cases hdJ with
                    | head => exact hcb
                    | tail _ hdJ' => exact Nat.lt_trans hcb (strictlySorted_head_lt_mem hJ d hdJ')
                have hdc : ¬ (d < c) := by omega
                simp only [extMulBasis, if_neg hdc, if_pos hcd]
                cases extMulBasis (d :: ds) K' with
                | none => rfl
                | some q =>
                  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
                  change p.1 * flipSign (d :: ds).length q.1 =
                    flipSign (a :: I').length (flipSign (b :: J').length (p.1 * q.1))
                  rw [flipSign_mul_left, ← flipSign_add, ← hijL, hlen]
          · -- b = c < a: both sides are none
            have heq : b = c := by omega
            subst heq
            have h1 : extMulBasis (a :: I') (b :: J') =
                match extMulBasis (a :: I') J' with
                | none => none
                | some (s, IJ) => some (flipSign (a :: I').length s, b :: IJ) := by
              exact extMulBasis_gt hba
            have h2 : extMulBasis (b :: J') (b :: K') = none := by
              unfold extMulBasis; simp
            rw [h1, h2]
            have hL : extMulOpt (match extMulBasis (a :: I') J' with
                | none => none
                | some (s, IJ) => some (flipSign (a :: I').length s, b :: IJ)) (b :: K') = none := by
              cases extMulBasis (a :: I') J' with
              | none => rfl
              | some p => simp [extMulOpt, extMulBasis]
            rw [hL]
            rfl
      · -- a = b
        have heq : a = b := by omega
        subst heq
        have hL : extMulOpt (extMulBasis (a :: I') (a :: J')) (c :: K') = none := by
          simp [extMulBasis, extMulOpt]
        rw [hL]
        by_cases hac : a < c
        · have h2 : extMulBasis (a :: J') (c :: K') =
              match extMulBasis J' (c :: K') with
              | none => none
              | some (s, JK) => some (s, a :: JK) := by
            exact extMulBasis_lt hac
          rw [h2]
          cases extMulBasis J' (c :: K') with
          | none => rfl
          | some p => simp [extMulOptR, extMulBasis]
        · by_cases hca : c < a
          · have h2 : extMulBasis (a :: J') (c :: K') =
                match extMulBasis (a :: J') K' with
                | none => none
                | some (s, JK) => some (flipSign (a :: J').length s, c :: JK) := by
              exact extMulBasis_gt hca
            rw [h2]
            have hltI : ∀ x, x ∈ a :: I' → c < x := by
              intro x hx
              cases hx with
              | head => exact hca
              | tail _ hxt => exact Nat.lt_trans hca (strictlySorted_head_lt_mem hI x hxt)
            have ih := extMulBasis_assoc_aux (a :: I') (a :: J') K' hI hJ hK'
            have hL' : extMulOpt (extMulBasis (a :: I') (a :: J')) K' = none := by
              simp [extMulBasis, extMulOpt]
            rw [hL'] at ih
            cases hjk : extMulBasis (a :: J') K' with
            | none => rfl
            | some p =>
              rw [hjk] at ih
              have hcon := extMulOptR_cons c (a :: I') (some (flipSign (a :: J').length p.1, p.2)) hltI
              dsimp only at hcon
              rw [hcon]
              have hfl := extMulOptR_flip (a :: J').length (a :: I') (some p)
              dsimp only at hfl
              rw [hfl, ← ih]
          · have heq2 : a = c := by omega
            subst heq2
            simp [extMulBasis, extMulOptR]
termination_by I J K => I.length + J.length + K.length

private lemma part2 (I J K : List Nat)
    (hI : StrictlySorted I) (hJ : StrictlySorted J) (hK : StrictlySorted K) :
    extMulBasis [] I = some (1, I) ∧
    extMulBasis I [] = some (1, I) ∧
    extMulOpt (extMulBasis I J) K = extMulOptR I (extMulBasis J K) :=
  ⟨extMulBasis_nil_left I, extMulBasis_nil_right I, extMulBasis_assoc_aux I J K hI hJ hK⟩

private lemma part3 :
    (∀ v : List Nat → Int,
      IsPrimitive v ↔ ∀ I : List Nat, StrictlySorted I → I.length ≠ 1 → v I = 0) ∧
    (∀ (v : List Nat → Int) (A B C : List Nat),
      StrictlySorted A → StrictlySorted B → StrictlySorted C →
      (match extMulBasis A B with
       | none => 0
       | some (s, AB) => s * coprodCoeff v AB C) =
      (match extMulBasis B C with
       | none => 0
       | some (s, BC) => s * coprodCoeff v A BC)) := by
  constructor
  · intro v
    constructor
    · rintro ⟨hv0, hprim⟩ I hI hlen
      cases I with
      | nil => exact hv0
      | cons a t =>
        cases t with
        | nil => exact absurd rfl hlen
        | cons b t' =>
          have hA : StrictlySorted [a] := trivial
          have hB : StrictlySorted (b :: t') := strictlySorted_tail hI
          have hcop := hprim [a] (b :: t') hA hB (by simp) (by simp)
          unfold coprodCoeff at hcop
          have hmul : extMulBasis [a] (b :: t') = some (1, a :: b :: t') := by
            rw [extMulBasis_lt hI.1, extMulBasis_nil_left]
          rw [hmul] at hcop
          dsimp only at hcop
          rw [Int.one_mul] at hcop
          exact hcop
    · intro h
      refine ⟨h [] trivial (by decide), ?_⟩
      intro A B hA hB hAne hBne
      unfold coprodCoeff
      cases hm : extMulBasis A B with
      | none => rfl
      | some p =>
        have hK := extMulBasis_sorted A B p.1 p.2 hA hB hm
        have hlen := (extMulBasis_len_deg_sign A B p.1 p.2 hm).1
        have hAlen : 1 ≤ A.length := by cases A with | nil => exact absurd rfl hAne | cons _ _ => simp
        have hBlen : 1 ≤ B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
        have hne1 : p.2.length ≠ 1 := by omega
        dsimp only
        rw [h p.2 hK hne1, Int.mul_zero]
  · intro v A B C hA hB hC
    have hassoc := extMulBasis_assoc_aux A B C hA hB hC
    unfold extMulOpt extMulOptR at hassoc
    unfold coprodCoeff
    cases hab : extMulBasis A B with
    | none =>
      rw [hab] at hassoc
      cases hbc : extMulBasis B C with
      | none => rfl
      | some q =>
        rw [hbc] at hassoc
        dsimp only at hassoc ⊢
        cases ha : extMulBasis A q.2 with
        | none => simp
        | some r => rw [ha] at hassoc; cases hassoc
    | some p =>
      rw [hab] at hassoc
      cases hbc : extMulBasis B C with
      | none =>
        rw [hbc] at hassoc
        dsimp only at hassoc ⊢
        cases hc : extMulBasis p.2 C with
        | none => simp
        | some r => rw [hc] at hassoc; cases hassoc
      | some q =>
        rw [hbc] at hassoc
        dsimp only at hassoc ⊢
        cases hc : extMulBasis p.2 C with
        | none =>
          rw [hc] at hassoc
          cases ha : extMulBasis A q.2 with
          | none => simp
          | some r => rw [ha] at hassoc; cases hassoc
        | some r1 =>
          rw [hc] at hassoc
          cases ha : extMulBasis A q.2 with
          | none => rw [ha] at hassoc; cases hassoc
          | some r2 =>
            rw [ha] at hassoc
            dsimp only at hassoc ⊢
            simp only [Option.some.injEq, Prod.mk.injEq] at hassoc
            rcases hassoc with ⟨hs, hK⟩
            rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm q.1 r2.1, hs, hK]

private lemma part4 :
    (borelBetti 0, borelBetti 1, borelBetti 2, borelBetti 3, borelBetti 4,
     borelBetti 5, borelBetti 6, borelBetti 7, borelBetti 8, borelBetti 9,
     borelBetti 10, borelBetti 11, borelBetti 12, borelBetti 13, borelBetti 14) =
    (1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1) ∧
    (suBetti 0, suBetti 1, suBetti 2, suBetti 3, suBetti 4, suBetti 5,
     suBetti 6, suBetti 7, suBetti 8, suBetti 9, suBetti 10, suBetti 11, suBetti 12) =
    (1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2) :=
  ⟨rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_95088.main :=
  ⟨part1, part2, part3, part4⟩
