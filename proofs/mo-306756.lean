import OMAStatements.S_mo_306756

open OMA.S_mo_306756

private theorem foldl_range_succ (n : Nat) (f : Nat → Nat) :
    (List.range (n + 1)).foldl (fun acc d => acc + f d) 0 =
      (List.range n).foldl (fun acc d => acc + f d) 0 + f n := by
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem foldl_range_mono (n : Nat) (f g : Nat → Nat)
    (hfg : ∀ d, d < n → f d ≤ g d) :
    (List.range n).foldl (fun acc d => acc + f d) 0 ≤
      (List.range n).foldl (fun acc d => acc + g d) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [foldl_range_succ, foldl_range_succ]
    have h1 := ih (fun d hd => hfg d (Nat.lt_succ_of_lt hd))
    have h2 := hfg n (Nat.lt_succ_self n)
    omega

private theorem foldl_range_strict (n : Nat) (f g : Nat → Nat)
    (hfg : ∀ d, d < n → f d ≤ g d) (i : Nat) (hi : i < n) (hlt : f i < g i) :
    (List.range n).foldl (fun acc d => acc + f d) 0 <
      (List.range n).foldl (fun acc d => acc + g d) 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [foldl_range_succ, foldl_range_succ]
    by_cases hEq : i = n
    · subst hEq
      have h1 := foldl_range_mono i f g (fun d hd => hfg d (Nat.lt_succ_of_lt hd))
      omega
    · have hi' : i < n := by omega
      have h1 := ih (fun d hd => hfg d (Nat.lt_succ_of_lt hd)) hi'
      have h2 := hfg n (Nat.lt_succ_self n)
      omega

private theorem foldl_range_zero_tail (k n : Nat) (hkn : k ≤ n) (f : Nat → Nat)
    (hz : ∀ d, k ≤ d → f d = 0) :
    (List.range n).foldl (fun acc d => acc + f d) 0 =
      (List.range k).foldl (fun acc d => acc + f d) 0 := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    rw [hk0]
  | succ n ih =>
    by_cases hEq : k = n + 1
    · rw [hEq]
    · have hkn' : k ≤ n := by omega
      rw [foldl_range_succ, hz n hkn', Nat.add_zero]
      exact ih hkn'

private theorem delta_ge_m_sub_one (m : Nat) (h : Nat → Nat) (hm : 1 ≤ m) (h0 : h 0 = 1) :
    m - 1 ≤ deltaFromHilbert m h := by
  unfold deltaFromHilbert
  have h1 : (List.range m).foldl (fun acc d => acc + (if d = 0 then m - 1 else 0)) 0 = m - 1 := by
    rw [foldl_range_zero_tail 1 m hm]
    · simp [List.range_succ]
    · intro d hd
      have hne : d ≠ 0 := by omega
      simp [hne]
  rw [← h1]
  refine foldl_range_mono m _ _ (fun d _ => ?_)
  by_cases hd0 : d = 0
  · subst hd0
    simp [h0]
  · simp [hd0]

private theorem plane_delta_aux (m n : Nat) (hnm : n ≤ m) :
    2 * (List.range n).foldl (fun acc d => acc + (m - planeHilbert m d)) 0 + n * (n + 1) =
      2 * n * m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [foldl_range_succ]
    have hnm' : n ≤ m := by omega
    have ih' := ih hnm'
    have hmin : planeHilbert m n = n + 1 := by
      unfold planeHilbert planeDim
      exact Nat.min_eq_right hnm
    rw [hmin]
    have hsub : 2 * (m - (n + 1)) + 2 * (n + 1) = 2 * m := by omega
    have hlin : 2 * ((List.range n).foldl (fun acc d => acc + (m - planeHilbert m d)) 0 +
        (m - (n + 1))) + (n + 1) * (n + 1 + 1) =
        (2 * (List.range n).foldl (fun acc d => acc + (m - planeHilbert m d)) 0 + n * (n + 1)) +
        (2 * (m - (n + 1)) + 2 * (n + 1)) := by ring
    rw [hlin, ih', hsub]
    ring

private theorem plane_delta_formula (m : Nat) :
    2 * deltaFromHilbert m (planeHilbert m) = m * (m - 1) := by
  unfold deltaFromHilbert
  have h := plane_delta_aux m m (Nat.le_refl m)
  cases m with
  | zero => simp
  | succ m =>
    have h1 : 2 * (m + 1) * (m + 1) = (m + 1) * m + (m + 1) * (m + 1 + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

private theorem spaceGen_min_delta (m : Nat) (h : Nat → Nat)
    (hle : ∀ d, h d ≤ spaceDim d) :
    deltaFromHilbert m (spaceGenHilbert m) ≤ deltaFromHilbert m h := by
  unfold deltaFromHilbert
  refine foldl_range_mono m _ _ (fun d _ => ?_)
  have hd := hle d
  unfold spaceGenHilbert
  simp only [Nat.min_def]
  split <;> omega

private theorem two_mul_tri (k : Nat) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [h]
    omega

private theorem spaceDim_sum (k : Nat) :
    6 * (List.range k).foldl (fun acc d => acc + spaceDim d) 0 = k * (k + 1) * (k + 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [foldl_range_succ]
    have htri : 2 * spaceDim k = (k + 1) * (k + 2) := by
      unfold spaceDim
      exact two_mul_tri (k + 1)
    have hlin : 6 * ((List.range k).foldl (fun acc d => acc + spaceDim d) 0 + spaceDim k) =
        6 * (List.range k).foldl (fun acc d => acc + spaceDim d) 0 + 3 * (2 * spaceDim k) := by
      ring
    rw [hlin, ih, htri]
    ring

private theorem spaceDim_mono (a b : Nat) (hab : a ≤ b) : spaceDim a ≤ spaceDim b := by
  unfold spaceDim
  have ha := two_mul_tri (a + 1)
  have hb := two_mul_tri (b + 1)
  have hmul : (a + 1) * (a + 2) ≤ (b + 1) * (b + 2) :=
    Nat.mul_le_mul (Nat.add_le_add_right hab 1) (Nat.add_le_add_right hab 2)
  omega

private theorem foldl_sub_add_cancel (k m : Nat) (f : Nat → Nat)
    (hle : ∀ d, d < k → f d ≤ m) :
    (List.range k).foldl (fun acc d => acc + (m - f d)) 0 +
      (List.range k).foldl (fun acc d => acc + f d) 0 = k * m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [foldl_range_succ, foldl_range_succ]
    have h1 := ih (fun d hd => hle d (Nat.lt_succ_of_lt hd))
    have h2 := hle k (Nat.lt_succ_self k)
    have h3 : (m - f k) + f k = m := by omega
    have h4 : (k + 1) * m = k * m + m := by ring
    omega

private theorem spaceGen_delta_formula (k r : Nat) (hr : r ≤ k + 1) :
    let m := k * (k + 1) / 2 + r
    6 * deltaFromHilbert m (spaceGenHilbert m) = 6 * k * m - k * (k + 1) * (k + 2) := by
  intro m
  have htri_k := two_mul_tri k
  have hkm : k ≤ m := by
    have hk_le : 2 * k ≤ k * (k + 1) := by
      cases k with
      | zero => omega
      | succ k =>
        have hsq : 2 * (k + 1) ≤ (k + 1) * (k + 2) := by
          have h2 : 2 ≤ k + 2 := by omega
          calc 2 * (k + 1) = (k + 1) * 2 := by ring
            _ ≤ (k + 1) * (k + 2) := Nat.mul_le_mul_left (k + 1) h2
        omega
    omega
  have htail : ∀ d, k ≤ d → m - spaceGenHilbert m d = 0 := by
    intro d hd
    have hsd : spaceDim k ≤ spaceDim d := spaceDim_mono k d hd
    have hsk : spaceDim k = k * (k + 1) / 2 + (k + 1) := by
      unfold spaceDim
      have htri_k1 := two_mul_tri (k + 1)
      have halg : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      omega
    unfold spaceGenHilbert
    simp only [Nat.min_def]
    split <;> omega
  have hred : deltaFromHilbert m (spaceGenHilbert m) =
      (List.range k).foldl (fun acc d => acc + (m - spaceGenHilbert m d)) 0 :=
    foldl_range_zero_tail k m hkm _ htail
  have hhead : (List.range k).foldl (fun acc d => acc + (m - spaceGenHilbert m d)) 0 =
      (List.range k).foldl (fun acc d => acc + (m - spaceDim d)) 0 := by
    have hle_eq : ∀ n, n ≤ k →
        (List.range n).foldl (fun acc d => acc + (m - spaceGenHilbert m d)) 0 =
        (List.range n).foldl (fun acc d => acc + (m - spaceDim d)) 0 := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [foldl_range_succ, foldl_range_succ, ihn (by omega)]
        have hsd : spaceDim n ≤ k * (k + 1) / 2 := by
          have h1 : n + 1 ≤ k := by omega
          have htri_n1 := two_mul_tri (n + 1)
          have hmul : (n + 1) * (n + 2) ≤ k * (k + 1) := by
            have hn2 : n + 2 ≤ k + 1 := by omega
            exact Nat.mul_le_mul h1 hn2
          unfold spaceDim
          omega
        have hmin : spaceGenHilbert m n = spaceDim n := by
          unfold spaceGenHilbert
          exact Nat.min_eq_right (by omega)
        rw [hmin]
    exact hle_eq k (Nat.le_refl k)
  have hbound : ∀ d, d < k → spaceDim d ≤ m := by
    intro d hd
    have htri_d1 := two_mul_tri (d + 1)
    have hmul : (d + 1) * (d + 2) ≤ k * (k + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold spaceDim
    omega
  have hsum := foldl_sub_add_cancel k m spaceDim hbound
  have hsd_sum := spaceDim_sum k
  have h6km : 6 * (k * m) = 6 * k * m := by ring
  rw [hred, hhead]
  omega

private theorem spaceGen_lt_plane (m : Nat) (hm : 3 ≤ m) :
    deltaFromHilbert m (spaceGenHilbert m) < deltaFromHilbert m (planeHilbert m) := by
  unfold deltaFromHilbert
  refine foldl_range_strict m _ _ ?_ 1 (by omega) ?_
  · intro d _
    have hps : planeDim d ≤ spaceDim d := by
      unfold planeDim spaceDim
      have htri := two_mul_tri (d + 1)
      have hmul : 2 * (d + 1) ≤ (d + 1) * (d + 2) := by
        have h2 : 2 ≤ d + 2 := by omega
        calc 2 * (d + 1) = (d + 1) * 2 := by ring
          _ ≤ (d + 1) * (d + 2) := Nat.mul_le_mul_left (d + 1) h2
      omega
    unfold spaceGenHilbert planeHilbert
    simp only [Nat.min_def]
    split <;> split <;> omega
  · unfold spaceGenHilbert planeHilbert spaceDim planeDim
    simp only [Nat.min_def]
    split <;> split <;> omega

private theorem explicit_lines_part :
    (∀ u : Fin 3 → Int, ∃ L : Fin 3 → Int, evalLinear3 axes3 L = u) ∧
    (¬ ∃ L : Fin 3 → Int, evalLinear3 coplanar3 L = fun i => if i.val = 2 then 1 else 0) ∧
    (∀ u : Fin 3 → Int, ∃ q0 q1 q2 : Int, evalQuadXY3 coplanar3 q0 q1 q2 = u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    refine ⟨u, ?_⟩
    funext i
    match i with
    | ⟨0, _⟩ => change u 0 * 1 + u 1 * 0 + u 2 * 0 = u 0; ring
    | ⟨1, _⟩ => change u 0 * 0 + u 1 * 1 + u 2 * 0 = u 1; ring
    | ⟨2, _⟩ => change u 0 * 0 + u 1 * 0 + u 2 * 1 = u 2; ring
  · rintro ⟨L, hL⟩
    have h0 : L 0 * 1 + L 1 * 0 + L 2 * 0 = 0 := congrFun hL 0
    have h1 : L 0 * 0 + L 1 * 1 + L 2 * 0 = 0 := congrFun hL 1
    have h2 : L 0 * 1 + L 1 * 1 + L 2 * 0 = 1 := congrFun hL 2
    omega
  · intro u
    refine ⟨u 0, u 2 - u 0 - u 1, u 1, ?_⟩
    funext i
    match i with
    | ⟨0, _⟩ => change u 0 * 1 * 1 + (u 2 - u 0 - u 1) * 1 * 0 + u 1 * 0 * 0 = u 0; ring
    | ⟨1, _⟩ => change u 0 * 0 * 0 + (u 2 - u 0 - u 1) * 0 * 1 + u 1 * 1 * 1 = u 1; ring
    | ⟨2, _⟩ => change u 0 * 1 * 1 + (u 2 - u 0 - u 1) * 1 * 1 + u 1 * 1 * 1 = u 2; ring

private theorem semigroup3_iff (k n : Nat) :
    inSemigroup3 k n ↔ n % 3 = 0 ∨ 3 * k ≤ n := by
  constructor
  · rintro ⟨a, b, c, rfl⟩
    cases b with
    | zero =>
      cases c with
      | zero => left; omega
      | succ c =>
        right
        have h : 3 * k ≤ (3 * k + 2) * (c + 1) := by
          have : (3 * k + 2) * (c + 1) = (3 * k + 2) * c + 3 * k + 2 := by ring
          omega
        omega
    | succ b =>
      right
      have h : 3 * k ≤ (3 * k + 1) * (b + 1) := by
        have : (3 * k + 1) * (b + 1) = (3 * k + 1) * b + 3 * k + 1 := by ring
        omega
      omega
  · intro h
    rcases h with hmod | hge
    · exact ⟨n / 3, 0, 0, by omega⟩
    · have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hr with hr0 | hr1 | hr2
      · exact ⟨n / 3, 0, 0, by omega⟩
      · exact ⟨(n - (3 * k + 1)) / 3, 1, 0, by omega⟩
      · exact ⟨(n - (3 * k + 2)) / 3, 0, 1, by omega⟩

private theorem gapCount3_eq (k : Nat) : gapCount3 k = 2 * k := by
  unfold gapCount3
  induction k with
  | zero => rfl
  | succ k ih =>
    have h3 : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [h3, List.range_succ, List.range_succ, List.range_succ]
    simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    have hm0 : (3 * k) % 3 = 0 := by omega
    have hm1 : (3 * k + 1) % 3 = 1 := by omega
    have hm2 : (3 * k + 2) % 3 = 2 := by omega
    simp only [hm0, hm1, hm2]
    rw [ih]
    rfl

private theorem castelnuovo_formula (d : Nat) (hd : 2 ≤ d) :
    4 * castelnuovoP3 d = if d % 2 = 0 then (d - 2) ^ 2 else (d - 1) * (d - 3) := by
  unfold castelnuovoP3
  set q : Nat := d / 2
  have hcases : d = 2 * q ∨ d = 2 * q + 1 := by omega
  rcases hcases with heq | heq
  · have hmod : d % 2 = 0 := by omega
    have hd2 : (d + 1) / 2 = q := by omega
    rw [if_pos hmod, hd2]
    have hsub : d - 2 = 2 * (q - 1) := by omega
    rw [hsub]
    ring
  · have hmod : d % 2 ≠ 0 := by omega
    have hd2 : (d + 1) / 2 = q + 1 := by omega
    rw [if_neg hmod, hd2]
    have hsub1 : d - 1 = 2 * q := by omega
    have hsub3 : d - 3 = 2 * (q - 1) := by omega
    have hqadd : q + 1 - 1 = q := by omega
    rw [hsub1, hsub3, hqadd]
    ring

private theorem castelnuovo_quadric_opt (d a b : Nat) (hab : a + b = d)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a - 1) * (b - 1) ≤ castelnuovoP3 d := by
  unfold castelnuovoP3
  set q : Nat := d / 2
  have hcases : d = 2 * q ∨ d = 2 * q + 1 := by omega
  rcases hcases with heq | heq
  · have hd2 : (d + 1) / 2 = q := by omega
    rw [hd2]
    by_cases haq : a ≤ q
    · set t : Nat := q - a
      have hae : q - 1 = a - 1 + t := by omega
      have hbe : b - 1 = q - 1 + t := by omega
      have hident : (a - 1) * (b - 1) + t * t = (q - 1) * (q - 1) := by
        rw [hbe, hae]; ring
      omega
    · set t : Nat := a - q
      have hae : a - 1 = q - 1 + t := by omega
      have hbe : q - 1 = b - 1 + t := by omega
      have hident : (a - 1) * (b - 1) + t * t = (q - 1) * (q - 1) := by
        rw [hae, hbe]; ring
      omega
  · have hd2 : (d + 1) / 2 = q + 1 := by omega
    have hqadd : q + 1 - 1 = q := by omega
    rw [hd2, hqadd]
    by_cases haq : a ≤ q
    · set t : Nat := q - a
      have hq0 : q = a - 1 + t + 1 := by omega
      have hqm : q - 1 = a - 1 + t := by omega
      have hbe : b - 1 = q + t := by omega
      have hident : (a - 1) * (b - 1) + t * (t + 1) = (q - 1) * q := by
        rw [hbe, hqm, hq0]; ring
      omega
    · set t : Nat := a - (q + 1)
      have hq0 : q = b - 1 + t + 1 := by omega
      have hqm : q - 1 = b - 1 + t := by omega
      have hae : a - 1 = q + t := by omega
      have hident : (a - 1) * (b - 1) + t * (t + 1) = (q - 1) * q := by
        rw [hae, hqm, hq0]; ring
      omega

private theorem castelnuovo_lt_plane (d : Nat) (hd : 4 ≤ d) :
    castelnuovoP3 d < planeMaxGenus d := by
  have hcast := castelnuovo_formula d (by omega)
  have hplane : 2 * planeMaxGenus d = (d - 1) * (d - 2) := by
    unfold planeMaxGenus
    have h := two_mul_tri (d - 2)
    have h1 : d - 2 + 1 = d - 1 := by omega
    rw [h1] at h
    have hcomm : (d - 2) * (d - 1) = (d - 1) * (d - 2) := by ring
    rw [hcomm] at h
    exact h
  have h4p : 4 * planeMaxGenus d = 2 * ((d - 1) * (d - 2)) := by omega
  by_cases hmod : d % 2 = 0
  · rw [if_pos hmod] at hcast
    have hdiff : 2 * ((d - 1) * (d - 2)) = (d - 2) ^ 2 + (d - 2) * d := by
      set u := d - 2
      have h1 : d - 1 = u + 1 := by omega
      have hd_eq : d = u + 2 := by omega
      rw [h1, hd_eq]; ring
    have hpos : 0 < (d - 2) * d := Nat.mul_pos (by omega) (by omega)
    omega
  · rw [if_neg hmod] at hcast
    have hdiff : 2 * ((d - 1) * (d - 2)) = (d - 1) * (d - 3) + (d - 1) * (d - 1) := by
      set u := d - 3
      have h1 : d - 1 = u + 2 := by omega
      have h2 : d - 2 = u + 1 := by omega
      rw [h1, h2]; ring
    have hpos : 0 < (d - 1) * (d - 1) := Nat.mul_pos (by omega) (by omega)
    omega

theorem OMA.solution : type_of% @OMA.S_mo_306756.main := by
  refine ⟨delta_ge_m_sub_one, plane_delta_formula, spaceGen_min_delta,
    spaceGen_delta_formula, spaceGen_lt_plane, explicit_lines_part,
    ⟨semigroup3_iff, gapCount3_eq⟩,
    ⟨castelnuovo_formula, castelnuovo_quadric_opt, castelnuovo_lt_plane⟩⟩
