import OMAStatements.S_mo_249626

namespace OMA

open OMA.S_mo_249626

/-!
## Section 1: Noether–Fano Inequality & Maximal Singularity Degree Bound
-/

private lemma exists_gt_of_sumQuad_gt (n : ℕ) :
    ∀ cs : List (ℕ × ℕ), n * sumLinear cs < sumQuad cs → ∃ p ∈ cs, n < p.2
  | [], h => by simp [sumQuad, sumLinear] at h
  | p :: ps, h => by
    if hp : n < p.2 then
      exact ⟨p, List.mem_cons_self .., hp⟩
    else
      have hle : p.2 ≤ n := Nat.le_of_not_lt hp
      have hterm : p.1 * p.2 ^ 2 ≤ n * (p.1 * p.2) := by
        have h1 : p.1 * p.2 ^ 2 = (p.1 * p.2) * p.2 := by ring
        have h2 : n * (p.1 * p.2) = (p.1 * p.2) * n := by ring
        rw [h1, h2]
        exact Nat.mul_le_mul_left (p.1 * p.2) hle
      have hps : n * sumLinear ps < sumQuad ps := by
        simp only [sumQuad, sumLinear, List.map_cons, List.sum_cons, Nat.mul_add] at h ⊢
        omega
      rcases exists_gt_of_sumQuad_gt n ps hps with ⟨q, hq, hqgt⟩
      exact ⟨q, List.mem_cons_of_mem p hq, hqgt⟩

private lemma term_le_sumQuad : ∀ {p : ℕ × ℕ} {cs : List (ℕ × ℕ)},
    p ∈ cs → p.1 * p.2 ^ 2 ≤ sumQuad cs
  | _, [], h => by cases h
  | p, q :: qs, h => by
    simp only [sumQuad, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hq
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (term_le_sumQuad hq) (Nat.le_add_left _ _)

private lemma degree_lt_of_max_sing_valid {d n : ℕ} {p : ℕ × ℕ} {cs : List (ℕ × ℕ)}
    (hvalid : validCenters cs) (hp : p ∈ cs) (hgt : n < p.2) (hqle : sumQuad cs ≤ d * n ^ 2) :
    p.1 < d := by
  have hp1 : 1 ≤ p.1 := hvalid p hp
  have h1 : p.1 * p.2 ^ 2 ≤ d * n ^ 2 := Nat.le_trans (term_le_sumQuad hp) hqle
  have hsq : n ^ 2 < p.2 ^ 2 := by
    have hle : (n + 1) * (n + 1) ≤ p.2 * p.2 := Nat.mul_le_mul (by omega) (by omega)
    have h2 : n ^ 2 < (n + 1) * (n + 1) := by
      have : (n + 1) * (n + 1) = n ^ 2 + 2 * n + 1 := by ring
      omega
    have hp2 : p.2 ^ 2 = p.2 * p.2 := by ring
    omega
  if hlt : p.1 < d then
    exact hlt
  else
    exfalso
    have hge : d ≤ p.1 := Nat.le_of_not_lt hlt
    have hd1 : 1 ≤ d := by
      cases d with
      | zero =>
        simp at h1
        have hp2pos : 0 < p.2 ^ 2 := by
          have : 1 ≤ p.2 := by omega
          have hmul : 1 * 1 ≤ p.2 * p.2 := Nat.mul_le_mul this this
          have : p.2 ^ 2 = p.2 * p.2 := by ring
          omega
        have : 1 * p.2 ^ 2 ≤ p.1 * p.2 ^ 2 := Nat.mul_le_mul_right (p.2 ^ 2) hp1
        omega
      | succ _ => omega
    have h2 : d * n ^ 2 < d * p.2 ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by omega)
    have h3 : d * p.2 ^ 2 ≤ p.1 * p.2 ^ 2 := Nat.mul_le_mul_right (p.2 ^ 2) hge
    omega

lemma noether_fano_p2 (d n : ℕ) (cs : List (ℕ × ℕ)) (h : satisfiesP2 d n cs) :
    ∃ p ∈ cs, n < p.2 ∧ p.1 < d := by
  rcases h with ⟨hn, hvalid, hq, hl⟩
  have hgt : n * sumLinear cs < sumQuad cs := by
    have h1 : n * (sumLinear cs + 3) = d * n ^ 2 := by
      calc n * (sumLinear cs + 3) = n * (d * n) := by rw [hl]
        _ = d * n ^ 2 := by ring
    have h2 : n * sumLinear cs + 3 * n = sumQuad cs + 1 := by
      calc n * sumLinear cs + 3 * n = n * (sumLinear cs + 3) := by ring
        _ = d * n ^ 2 := h1
        _ = sumQuad cs + 1 := hq.symm
    omega
  rcases exists_gt_of_sumQuad_gt n cs hgt with ⟨p, hp, hpgt⟩
  exact ⟨p, hp, hpgt, degree_lt_of_max_sing_valid hvalid hp hpgt (by omega)⟩

lemma noether_fano_conic (d n : ℕ) (cs : List (ℕ × ℕ)) (h : satisfiesConic d n cs) :
    ∃ p ∈ cs, n < p.2 ∧ p.1 < d := by
  rcases h with ⟨hn, hvalid, hq, hl⟩
  have hgt : n * sumLinear cs < sumQuad cs := by
    have h1 : n * (sumLinear cs + 2) = d * n ^ 2 := by
      calc n * (sumLinear cs + 2) = n * (d * n) := by rw [hl]
        _ = d * n ^ 2 := by ring
    have h2 : n * sumLinear cs + 2 * n = sumQuad cs := by
      calc n * sumLinear cs + 2 * n = n * (sumLinear cs + 2) := by ring
        _ = d * n ^ 2 := h1
        _ = sumQuad cs := hq.symm
    omega
  rcases exists_gt_of_sumQuad_gt n cs hgt with ⟨p, hp, hpgt⟩
  exact ⟨p, hp, hpgt, degree_lt_of_max_sing_valid hvalid hp hpgt (by omega)⟩

/-!
## Section 2: Degree 1 Unconditional Non-Rationality
-/

lemma deg1_no_p2 (n : ℕ) (cs : List (ℕ × ℕ)) (h : satisfiesP2 1 n cs) : False := by
  rcases noether_fano_p2 1 n cs h with ⟨p, hp, _, hlt⟩
  have hp1 : 1 ≤ p.1 := h.2.1 p hp
  omega

lemma deg1_no_conic (n : ℕ) (cs : List (ℕ × ℕ)) (h : satisfiesConic 1 n cs) : False := by
  rcases noether_fano_conic 1 n cs h with ⟨p, hp, _, hlt⟩
  have hp1 : 1 ≤ p.1 := h.2.1 p hp
  omega

/-!
## Section 3: Untwisting Helpers & Degree 2 Bertini Descent
-/

private lemma replaceFirst_valid {d₀ ν₀ ν₁ : ℕ} :
    ∀ cs : List (ℕ × ℕ), validCenters cs → validCenters (replaceFirst d₀ ν₀ ν₁ cs)
  | [], _ => fun _ h => by cases h
  | p :: ps, hvalid => by
    simp only [replaceFirst]
    if heq : p = (d₀, ν₀) then
      simp only [heq, ↓reduceIte]
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqps
      · have := hvalid p (List.mem_cons_self ..)
        rw [heq] at this
        exact this
      · exact hvalid q (List.mem_cons_of_mem p hqps)
    else
      simp only [heq, ↓reduceIte]
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqps
      · exact hvalid q (List.mem_cons_self ..)
      · exact replaceFirst_valid ps (fun x hx => hvalid x (List.mem_cons_of_mem p hx)) q hqps

private lemma replaceFirst_sumLinear {d₀ ν₀ ν₁ : ℕ} :
    ∀ cs : List (ℕ × ℕ), (d₀, ν₀) ∈ cs →
      sumLinear (replaceFirst d₀ ν₀ ν₁ cs) + d₀ * ν₀ = sumLinear cs + d₀ * ν₁
  | [], h => by cases h
  | p :: ps, h => by
    simp only [replaceFirst]
    if heq : p = (d₀, ν₀) then
      simp only [heq, ↓reduceIte, sumLinear, List.map_cons, List.sum_cons]
      omega
    else
      simp only [heq, ↓reduceIte, sumLinear, List.map_cons, List.sum_cons]
      have hmem : (d₀, ν₀) ∈ ps := (List.mem_cons.mp h).resolve_left (fun h' => heq h'.symm)
      have ih := replaceFirst_sumLinear (d₀ := d₀) (ν₀ := ν₀) (ν₁ := ν₁) ps hmem
      simp only [sumLinear] at ih
      omega

private lemma replaceFirst_sumQuad {d₀ ν₀ ν₁ : ℕ} :
    ∀ cs : List (ℕ × ℕ), (d₀, ν₀) ∈ cs →
      sumQuad (replaceFirst d₀ ν₀ ν₁ cs) + d₀ * ν₀ ^ 2 = sumQuad cs + d₀ * ν₁ ^ 2
  | [], h => by cases h
  | p :: ps, h => by
    simp only [replaceFirst]
    if heq : p = (d₀, ν₀) then
      simp only [heq, ↓reduceIte, sumQuad, List.map_cons, List.sum_cons]
      omega
    else
      simp only [heq, ↓reduceIte, sumQuad, List.map_cons, List.sum_cons]
      have hmem : (d₀, ν₀) ∈ ps := (List.mem_cons.mp h).resolve_left (fun h' => heq h'.symm)
      have ih := replaceFirst_sumQuad (d₀ := d₀) (ν₀ := ν₀) (ν₁ := ν₁) ps hmem
      simp only [sumQuad] at ih
      omega

private lemma filter_sumQuad_le (n : ℕ) :
    ∀ cs : List (ℕ × ℕ), validCenters cs →
      (cs.filter (fun p => decide (n < p.2))).length * (n + 1) ^ 2 ≤ sumQuad cs
  | [], _ => by simp [sumQuad]
  | p :: ps, hvalid => by
    have hps := filter_sumQuad_le n ps (fun x hx => hvalid x (List.mem_cons_of_mem p hx))
    have hp1 : 1 ≤ p.1 := hvalid p (List.mem_cons_self ..)
    simp only [List.filter_cons, sumQuad, List.map_cons, List.sum_cons]
    if hgt : n < p.2 then
      have ht : decide (n < p.2) = true := decide_eq_true hgt
      simp only [ht, ↓reduceIte, List.length_cons]
      have hsq : (n + 1) ^ 2 ≤ p.1 * p.2 ^ 2 := by
        have h1 : (n + 1) * (n + 1) ≤ p.2 * p.2 := Nat.mul_le_mul (by omega) (by omega)
        have h2 : p.2 ^ 2 ≤ p.1 * p.2 ^ 2 := by
          calc p.2 ^ 2 = 1 * p.2 ^ 2 := by ring
            _ ≤ p.1 * p.2 ^ 2 := Nat.mul_le_mul_right (p.2 ^ 2) hp1
        have h3 : (n + 1) ^ 2 = (n + 1) * (n + 1) := by ring
        have h4 : p.2 ^ 2 = p.2 * p.2 := by ring
        omega
      have hmul : ((ps.filter (fun p => decide (n < p.2))).length + 1) * (n + 1) ^ 2 =
          (ps.filter (fun p => decide (n < p.2))).length * (n + 1) ^ 2 + (n + 1) ^ 2 := by ring
      unfold sumQuad at hps
      omega
    else
      have hf : decide (n < p.2) = false := decide_eq_false hgt
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      unfold sumQuad at hps
      omega

private lemma filter_length_pos_of_mem {α : Type} {f : α → Bool} {l : List α} {a : α}
    (ha : a ∈ l) (hf : f a = true) : 1 ≤ (l.filter f).length := by
  have hmem : a ∈ l.filter f := List.mem_filter.mpr ⟨ha, hf⟩
  cases h : l.filter f with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => simp

lemma deg2_proof :
    (∀ n : ℕ, ∀ cs : List (ℕ × ℕ), satisfiesP2 2 n cs →
      ∀ p ∈ cs, n < p.2 → p.1 = 1) ∧
    (∀ n : ℕ, ∀ cs : List (ℕ × ℕ), satisfiesP2 2 n cs →
      (cs.filter (fun p => decide (n < p.2))).length = 1) ∧
    (∀ n ν : ℤ,
      bertini2 (bertini2 n ν).1 (bertini2 n ν).2 = (n, ν) ∧
      2 * (bertini2 n ν).1 ^ 2 - (bertini2 n ν).2 ^ 2 = 2 * n ^ 2 - ν ^ 2 ∧
      2 * (bertini2 n ν).1 - (bertini2 n ν).2 = 2 * n - ν) ∧
    (∀ (isMobile : ℕ → List (ℕ × ℕ) → Prop),
      (∀ n cs, isMobile n cs → satisfiesP2 2 n cs →
        ∀ ν, (1, ν) ∈ cs → n < ν →
          3 * ν ≤ 4 * n ∧
          isMobile (3 * n - 2 * ν) (replaceFirst 1 ν (4 * n - 3 * ν) cs)) →
      ∀ n cs, isMobile n cs → ¬ satisfiesP2 2 n cs) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n cs h p hp hgt
    have hlt := degree_lt_of_max_sing_valid (d := 2) h.2.1 hp hgt (by have := h.2.2.1; omega)
    have hp1 := h.2.1 p hp
    omega
  · intro n cs h
    rcases noether_fano_p2 2 n cs h with ⟨p, hp, hgt, _⟩
    have hge1 : 1 ≤ (cs.filter (fun p => decide (n < p.2))).length :=
      filter_length_pos_of_mem hp (decide_eq_true hgt)
    have hle := filter_sumQuad_le n cs h.2.1
    have hq := h.2.2.1
    have hlt2 : (cs.filter (fun p => decide (n < p.2))).length < 2 := by
      if h2 : 2 ≤ (cs.filter (fun p => decide (n < p.2))).length then
        exfalso
        have hmul : 2 * (n + 1) ^ 2 ≤ (cs.filter (fun p => decide (n < p.2))).length * (n + 1) ^ 2 :=
          Nat.mul_le_mul_right ((n + 1) ^ 2) h2
        have hexp : 2 * (n + 1) ^ 2 = 2 * n ^ 2 + 4 * n + 2 := by ring
        omega
      else
        omega
    omega
  · intro n ν
    unfold bertini2
    refine ⟨Prod.ext (by ring) (by ring), by ring, by ring⟩
  · intro isMobile hclosed n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro cs hmob hsat
      rcases noether_fano_p2 2 n cs hsat with ⟨p, hp, hgt, hlt⟩
      have hp1 : p.1 = 1 := by have := hsat.2.1 p hp; omega
      have hmem : (1, p.2) ∈ cs := by
        rcases p with ⟨d₀, ν⟩
        simp only at hp1
        subst hp1
        exact hp
      set ν := p.2
      rcases hclosed n cs hmob hsat ν hmem hgt with ⟨hnef, hmob'⟩
      have hνsq : ν ^ 2 < 2 * n ^ 2 := by
        have h1 : 1 * ν ^ 2 ≤ sumQuad cs := term_le_sumQuad hmem
        have h2 := hsat.2.2.1
        omega
      have hn'pos : 2 * ν < 3 * n := by
        if hle : 3 * n ≤ 2 * ν then
          exfalso
          have hsq : (3 * n) * (3 * n) ≤ (2 * ν) * (2 * ν) := Nat.mul_le_mul hle hle
          have hl : (3 * n) * (3 * n) = 9 * n ^ 2 := by ring
          have hr : (2 * ν) * (2 * ν) = 4 * ν ^ 2 := by ring
          omega
        else
          omega
      set n' := 3 * n - 2 * ν
      set ν' := 4 * n - 3 * ν
      set cs' := replaceFirst 1 ν ν' cs
      have hn'lt : n' < n := by omega
      have hsat' : satisfiesP2 2 n' cs' := by
        refine ⟨by omega, replaceFirst_valid cs hsat.2.1, ?_, ?_⟩
        · have hq := replaceFirst_sumQuad (d₀ := 1) (ν₀ := ν) (ν₁ := ν') cs hmem
          have hq0 := hsat.2.2.1
          have hqint : (sumQuad cs' : ℤ) + (ν : ℤ) ^ 2 = (sumQuad cs : ℤ) + (ν' : ℤ) ^ 2 := by
            have : sumQuad cs' + ν ^ 2 = sumQuad cs + ν' ^ 2 := by simpa using hq
            exact_mod_cast this
          have hn'z : (n' : ℤ) = 3 * (n : ℤ) - 2 * (ν : ℤ) := by omega
          have hν'z : (ν' : ℤ) = 4 * (n : ℤ) - 3 * (ν : ℤ) := by omega
          have hq0z : (sumQuad cs : ℤ) + 1 = 2 * (n : ℤ) ^ 2 := by exact_mod_cast hq0
          have hgoal : (sumQuad cs' : ℤ) + 1 = 2 * (n' : ℤ) ^ 2 := by
            rw [hn'z]
            have hid : 2 * (3 * (n : ℤ) - 2 * (ν : ℤ)) ^ 2 - (4 * (n : ℤ) - 3 * (ν : ℤ)) ^ 2 =
                2 * (n : ℤ) ^ 2 - (ν : ℤ) ^ 2 := by ring
            rw [← hν'z] at hid
            omega
          exact_mod_cast hgoal
        · have hl : sumLinear cs' + 1 * ν = sumLinear cs + 1 * ν' :=
            replaceFirst_sumLinear (d₀ := 1) (ν₀ := ν) (ν₁ := ν') cs hmem
          have hl0 := hsat.2.2.2
          omega
      exact ih n' hn'lt cs' hmob' hsat'

/-!
## Section 4: Degree 3 Geiser & Bertini Descent (Manin's Theorem)
-/

lemma deg3_proof :
    (∀ n : ℕ, ∀ cs : List (ℕ × ℕ), satisfiesP2 3 n cs →
      ∀ p ∈ cs, n < p.2 → p.1 = 1 ∨ p.1 = 2) ∧
    (∀ n ν : ℤ,
      geiser3 (geiser3 n ν).1 (geiser3 n ν).2 = (n, ν) ∧
      3 * (geiser3 n ν).1 ^ 2 - (geiser3 n ν).2 ^ 2 = 3 * n ^ 2 - ν ^ 2 ∧
      3 * (geiser3 n ν).1 - (geiser3 n ν).2 = 3 * n - ν) ∧
    (∀ n ν : ℤ,
      bertini3 (bertini3 n ν).1 (bertini3 n ν).2 = (n, ν) ∧
      3 * (bertini3 n ν).1 ^ 2 - 2 * (bertini3 n ν).2 ^ 2 = 3 * n ^ 2 - 2 * ν ^ 2 ∧
      3 * (bertini3 n ν).1 - 2 * (bertini3 n ν).2 = 3 * n - 2 * ν) ∧
    (∀ (isMobile : ℕ → List (ℕ × ℕ) → Prop),
      (∀ n cs, isMobile n cs → satisfiesP2 3 n cs →
        (∀ ν, (1, ν) ∈ cs → n < ν →
          2 * ν ≤ 3 * n ∧
          isMobile (2 * n - ν) (replaceFirst 1 ν (3 * n - 2 * ν) cs)) ∧
        (∀ ν, (2, ν) ∈ cs → n < ν →
          5 * ν ≤ 6 * n ∧
          isMobile (5 * n - 4 * ν) (replaceFirst 2 ν (6 * n - 5 * ν) cs))) →
      ∀ n cs, isMobile n cs → ¬ satisfiesP2 3 n cs) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n cs h p hp hgt
    have hlt := degree_lt_of_max_sing_valid (d := 3) h.2.1 hp hgt (by have := h.2.2.1; omega)
    have hp1 := h.2.1 p hp
    omega
  · intro n ν
    unfold geiser3
    refine ⟨Prod.ext (by ring) (by ring), by ring, by ring⟩
  · intro n ν
    unfold bertini3
    refine ⟨Prod.ext (by ring) (by ring), by ring, by ring⟩
  · intro isMobile hclosed n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro cs hmob hsat
      rcases noether_fano_p2 3 n cs hsat with ⟨p, hp, hgt, hlt⟩
      have hp12 : p.1 = 1 ∨ p.1 = 2 := by have := hsat.2.1 p hp; omega
      rcases hp12 with hp1 | hp2
      · have hmem : (1, p.2) ∈ cs := by
          rcases p with ⟨d₀, ν⟩; simp only at hp1; subst hp1; exact hp
        set ν := p.2
        rcases (hclosed n cs hmob hsat).1 ν hmem hgt with ⟨hnef, hmob'⟩
        have hνsq : ν ^ 2 < 3 * n ^ 2 := by
          have h1 : 1 * ν ^ 2 ≤ sumQuad cs := term_le_sumQuad hmem
          have h2 := hsat.2.2.1
          omega
        have hn'pos : ν < 2 * n := by
          if hle : 2 * n ≤ ν then
            exfalso
            have hsq : (2 * n) * (2 * n) ≤ ν * ν := Nat.mul_le_mul hle hle
            have hl : (2 * n) * (2 * n) = 4 * n ^ 2 := by ring
            have hr : ν * ν = ν ^ 2 := by ring
            omega
          else omega
        set n' := 2 * n - ν
        set ν' := 3 * n - 2 * ν
        set cs' := replaceFirst 1 ν ν' cs
        have hsat' : satisfiesP2 3 n' cs' := by
          refine ⟨by omega, replaceFirst_valid cs hsat.2.1, ?_, ?_⟩
          · have hq := replaceFirst_sumQuad (d₀ := 1) (ν₀ := ν) (ν₁ := ν') cs hmem
            have hq0 := hsat.2.2.1
            have hqint : (sumQuad cs' : ℤ) + (ν : ℤ) ^ 2 = (sumQuad cs : ℤ) + (ν' : ℤ) ^ 2 := by
              have : sumQuad cs' + ν ^ 2 = sumQuad cs + ν' ^ 2 := by simpa using hq
              exact_mod_cast this
            have hn'z : (n' : ℤ) = 2 * (n : ℤ) - (ν : ℤ) := by omega
            have hν'z : (ν' : ℤ) = 3 * (n : ℤ) - 2 * (ν : ℤ) := by omega
            have hq0z : (sumQuad cs : ℤ) + 1 = 3 * (n : ℤ) ^ 2 := by exact_mod_cast hq0
            have hid : 3 * (n' : ℤ) ^ 2 - (ν' : ℤ) ^ 2 = 3 * (n : ℤ) ^ 2 - (ν : ℤ) ^ 2 := by
              rw [hn'z, hν'z]; ring
            have hgoal : (sumQuad cs' : ℤ) + 1 = 3 * (n' : ℤ) ^ 2 := by omega
            exact_mod_cast hgoal
          · have hl : sumLinear cs' + 1 * ν = sumLinear cs + 1 * ν' :=
              replaceFirst_sumLinear (d₀ := 1) (ν₀ := ν) (ν₁ := ν') cs hmem
            have hl0 := hsat.2.2.2
            omega
        exact ih n' (by omega) cs' hmob' hsat'
      · have hmem : (2, p.2) ∈ cs := by
          rcases p with ⟨d₀, ν⟩; simp only at hp2; subst hp2; exact hp
        set ν := p.2
        rcases (hclosed n cs hmob hsat).2 ν hmem hgt with ⟨hnef, hmob'⟩
        have hνsq : 2 * ν ^ 2 < 3 * n ^ 2 := by
          have h1 : 2 * ν ^ 2 ≤ sumQuad cs := term_le_sumQuad hmem
          have h2 := hsat.2.2.1
          omega
        have hn'pos : 4 * ν < 5 * n := by
          if hle : 5 * n ≤ 4 * ν then
            exfalso
            have hsq : (5 * n) * (5 * n) ≤ (4 * ν) * (4 * ν) := Nat.mul_le_mul hle hle
            have hl : (5 * n) * (5 * n) = 25 * n ^ 2 := by ring
            have hr : (4 * ν) * (4 * ν) = 16 * ν ^ 2 := by ring
            omega
          else omega
        set n' := 5 * n - 4 * ν
        set ν' := 6 * n - 5 * ν
        set cs' := replaceFirst 2 ν ν' cs
        have hsat' : satisfiesP2 3 n' cs' := by
          refine ⟨by omega, replaceFirst_valid cs hsat.2.1, ?_, ?_⟩
          · have hq := replaceFirst_sumQuad (d₀ := 2) (ν₀ := ν) (ν₁ := ν') cs hmem
            have hq0 := hsat.2.2.1
            have hqint : (sumQuad cs' : ℤ) + 2 * (ν : ℤ) ^ 2 = (sumQuad cs : ℤ) + 2 * (ν' : ℤ) ^ 2 := by
              exact_mod_cast hq
            have hn'z : (n' : ℤ) = 5 * (n : ℤ) - 4 * (ν : ℤ) := by omega
            have hν'z : (ν' : ℤ) = 6 * (n : ℤ) - 5 * (ν : ℤ) := by omega
            have hq0z : (sumQuad cs : ℤ) + 1 = 3 * (n : ℤ) ^ 2 := by exact_mod_cast hq0
            have hid : 3 * (n' : ℤ) ^ 2 - 2 * (ν' : ℤ) ^ 2 = 3 * (n : ℤ) ^ 2 - 2 * (ν : ℤ) ^ 2 := by
              rw [hn'z, hν'z]; ring
            have hgoal : (sumQuad cs' : ℤ) + 1 = 3 * (n' : ℤ) ^ 2 := by omega
            exact_mod_cast hgoal
          · have hl : sumLinear cs' + 2 * ν = sumLinear cs + 2 * ν' :=
              replaceFirst_sumLinear (d₀ := 2) (ν₀ := ν) (ν₁ := ν') cs hmem
            have hl0 := hsat.2.2.2
            omega
        exact ih n' (by omega) cs' hmob' hsat'

/-!
## Section 5: Sharpness at `d = 4, 5` & Concrete del Pezzo Picard Lattice `ℤ^{1, r}`
-/

private lemma foldl_add_shift {α : Type} (f : α → ℤ) :
    ∀ (l : List α) (a : ℤ),
      l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0
  | [], a => by simp
  | x :: xs, a => by
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift f xs (a + f x), foldl_add_shift f xs (f x)]
    ring

private lemma foldl_indicator_zero {α : Type} [DecidableEq α] (k : α) :
    ∀ (l : List α), k ∉ l →
      l.foldl (fun acc i => acc + (if i = k then (1 : ℤ) else 0)) 0 = 0
  | [], _ => rfl
  | x :: xs, h => by
    have hne : x ≠ k := fun h' => h (h' ▸ List.mem_cons_self ..)
    have hxs : k ∉ xs := fun h' => h (List.mem_cons_of_mem x h')
    simp only [List.foldl_cons, hne, ↓reduceIte, add_zero]
    exact foldl_indicator_zero k xs hxs

private lemma foldl_indicator_nodup {α : Type} [DecidableEq α] (k : α) :
    ∀ (l : List α), l.Nodup → k ∈ l →
      l.foldl (fun acc i => acc + (if i = k then (1 : ℤ) else 0)) 0 = 1
  | [], _, h => by cases h
  | x :: xs, hnd, hmem => by
    rcases List.nodup_cons.mp hnd with ⟨hxnot, hndxs⟩
    simp only [List.foldl_cons]
    if hxk : x = k then
      subst hxk
      simp only [↓reduceIte, zero_add]
      rw [foldl_add_shift (fun i => if i = x then (1 : ℤ) else 0) xs 1,
          foldl_indicator_zero x xs hxnot]
      ring
    else
      simp only [hxk, ↓reduceIte, add_zero]
      have hmemxs : k ∈ xs := (List.mem_cons.mp hmem).resolve_left (fun h => hxk h.symm)
      exact foldl_indicator_nodup k xs hndxs hmemxs

private lemma foldl_mul_indicator_eq {α : Type} [DecidableEq α] (k : α) (f : α → ℤ) :
    ∀ (l : List α), l.Nodup → k ∈ l →
      l.foldl (fun acc i => acc + f i * (if i = k then (1 : ℤ) else 0)) 0 = f k
  | [], _, h => by cases h
  | x :: xs, hnd, hmem => by
    rcases List.nodup_cons.mp hnd with ⟨hxnot, hndxs⟩
    simp only [List.foldl_cons]
    if hxk : x = k then
      subst hxk
      simp only [↓reduceIte, mul_one, zero_add]
      rw [foldl_add_shift (fun i => f i * (if i = x then (1 : ℤ) else 0)) xs (f x)]
      have hz : xs.foldl (fun acc i => acc + f i * (if i = x then (1 : ℤ) else 0)) 0 = 0 := by
        have hzero : ∀ (ys : List α), x ∉ ys →
            ys.foldl (fun acc i => acc + f i * (if i = x then (1 : ℤ) else 0)) 0 = 0 := by
          intro ys
          induction ys with
          | nil => intro _; rfl
          | cons y ys' ihy =>
            intro hy
            have hyne : y ≠ x := fun h => hy (h ▸ List.mem_cons_self ..)
            simp only [List.foldl_cons, hyne, ↓reduceIte, mul_zero, add_zero]
            exact ihy (fun h => hy (List.mem_cons_of_mem y h))
        exact hzero xs hxnot
      rw [hz]
      ring
    else
      simp only [hxk, ↓reduceIte, mul_zero, add_zero]
      have hmemxs : k ∈ xs := (List.mem_cons.mp hmem).resolve_left (fun h => hxk h.symm)
      exact foldl_mul_indicator_eq k f xs hndxs hmemxs

lemma sharpness_and_lattice_proof :
    satisfiesP2 5 1 [(1, 2)] ∧
    satisfiesP2 4 3 [(1, 5), (1, 3), (1, 1)] ∧
    dpPair (dpCanonical 6) (dpCanonical 6) = 3 ∧
    dpPair (dpCanonical 7) (dpCanonical 7) = 2 ∧
    dpPair (dpCanonical 8) (dpCanonical 8) = 1 ∧
    (∀ r : ℕ, ∀ k : Fin r,
      dpPair (dpExceptional k) (dpExceptional k) = -1 ∧
      dpPair (dpCanonical r) (dpExceptional k) = -1) ∧
    (∀ v w : ℤ × (Fin 6 → ℤ),
      dpPair (dpBlowUp67 v) (dpBlowUp67 w) = dpPair v w ∧
      dpPair (dpBlowUp67 v) (dpExceptional ⟨6, by omega⟩) = 0) ∧
    dpBlowUp67 (dpCanonical 6) =
      ((dpCanonical 7).1, fun i => (dpCanonical 7).2 i - (dpExceptional ⟨6, by omega⟩).2 i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by omega, ?_, by decide, by decide⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hp]
  · refine ⟨by omega, ?_, by decide, by decide⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h <;> rw [h]
  · decide
  · decide
  · decide
  · intro r k
    constructor
    · unfold dpPair dpExceptional
      have hsq : ∀ (i : Fin r), (if i = k then (1 : ℤ) else 0) * (if i = k then (1 : ℤ) else 0) =
          (if i = k then (1 : ℤ) else 0) := by
        intro i; split <;> ring
      simp only [hsq]
      rw [foldl_indicator_nodup k (List.finRange r) (List.nodup_finRange r) (List.mem_finRange k)]
      ring
    · unfold dpPair dpCanonical dpExceptional
      simp only [one_mul]
      rw [foldl_indicator_nodup k (List.finRange r) (List.nodup_finRange r) (List.mem_finRange k)]
      ring
  · intro v w
    constructor
    · unfold dpPair dpBlowUp67
      have h7 : List.finRange 7 =
          [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
           ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] := by decide
      have h6 : List.finRange 6 =
          [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
           ⟨4, by decide⟩, ⟨5, by decide⟩] := by decide
      rw [h7, h6]
      simp only [List.foldl_cons, List.foldl_nil, Nat.reduceLT, ↓reduceDIte]
      ring
    · unfold dpPair dpBlowUp67 dpExceptional
      rw [foldl_mul_indicator_eq ⟨6, by omega⟩ (fun i => if h : i.val < 6 then v.2 ⟨i.val, h⟩ else 0)
            (List.finRange 7) (List.nodup_finRange 7) (List.mem_finRange _)]
      simp
  · apply Prod.ext
    · rfl
    · funext i
      rcases i with ⟨k, hk⟩
      unfold dpBlowUp67 dpCanonical dpExceptional
      dsimp only
      if h : k < 6 then
        have hne : (⟨k, hk⟩ : Fin 7) ≠ ⟨6, by omega⟩ := fun heq => by
          have : k = 6 := congrArg Fin.val heq
          omega
        simp only [h, ↓reduceDIte, hne, ↓reduceIte, sub_zero]
      else
        have heq : (⟨k, hk⟩ : Fin 7) = ⟨6, by omega⟩ := Fin.ext (by dsimp only; omega)
        simp only [h, ↓reduceDIte, heq, ↓reduceIte, sub_self]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_249626.main :=
  ⟨⟨OMA.noether_fano_p2, OMA.noether_fano_conic⟩,
    ⟨OMA.deg1_no_p2, OMA.deg1_no_conic⟩,
    OMA.deg2_proof, OMA.deg3_proof, OMA.sharpness_and_lattice_proof⟩
