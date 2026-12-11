import OMAStatements.S_mo_326224

namespace OMA.S_mo_326224

private theorem project_middle_high {a b : ℕ} (h : b < a) :
    project (b + 1) (2 ^ a) = 2 ^ (b + 1) := by
  have hd : (2 : ℕ) ^ (b + 1) ∣ 2 ^ a := by
    refine ⟨2 ^ (a - (b + 1)), ?_⟩
    rw [← pow_add]
    congr 1
    omega
  simp [project, Nat.mod_eq_zero_of_dvd hd]

private theorem project_middle_same (a : ℕ) : project (a + 1) (2 ^ a) = 2 ^ a := by
  have hp : 0 < (2 : ℕ) ^ a := by positivity
  have hl : (2 : ℕ) ^ a < 2 ^ (a + 1) := by
    rw [pow_succ]
    omega
  rw [project, Nat.mod_eq_of_lt hl, if_neg (Nat.ne_of_gt hp)]

private theorem project_word {k : ℕ} {T : Table} {X : Threads k}
    (hT : IsFakeSystem T) (hX : AreThreads X)
    (w : List (Fin k)) {m n : ℕ} (hmn : m ≤ n) :
    project m (wordValue T X n w) = wordValue T X m w := by
  have fold_project : ∀ (l : List (Fin k)) (x : ℕ), entry n x →
      project m (l.foldl (fun y i => T n y (X i n)) x) =
        l.foldl (fun y i => T m y (X i m)) (project m x) := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro x hx
      simp only [List.foldl_cons]
      rw [ih _ (hT.closed n x (X i n) hx (hX.entries i n)),
        hT.compatible m n x (X i n) hmn hx (hX.entries i n), hX.compatible i m n hmn]
  unfold wordValue
  rw [fold_project _ _ ⟨Nat.succ_le_of_lt (by positivity), le_rfl⟩]
  have hd : (2 : ℕ) ^ m ∣ 2 ^ n := by
    refine ⟨2 ^ (n - m), ?_⟩
    rw [← pow_add]
    congr 1
    omega
  simp [project, Nat.mod_eq_zero_of_dvd hd]

private theorem strictly_later {k : ℕ} {T : Table} {X : Threads k}
    (hT : IsFakeSystem T) (hX : AreThreads X) (w : List (Fin k)) {a b : ℕ}
    (ha : wordValue T X (a + 1) w = 2 ^ a)
    (hb : wordValue T X (b + 1) w < 2 ^ b) : a < b := by
  by_contra h
  have hba : b ≤ a := by omega
  have he := project_word hT hX w (show b + 1 ≤ a + 1 by omega)
  rw [ha] at he
  rcases lt_or_eq_of_le hba with hlt | rfl
  · rw [project_middle_high hlt] at he
    have hp : 0 < (2 : ℕ) ^ b := by positivity
    rw [← he, pow_succ] at hb
    omega
  · rw [project_middle_same] at he
    omega

private theorem inadmissible {k : ℕ} (i : Fin k) {T : Table} {X : Threads k}
    (hT : IsFakeSystem T) (hX : AreThreads X) (hA : Admissible T X) : False := by
  obtain ⟨a, _, ha, _⟩ := hA [i] (by simp)
  obtain ⟨b, _, hb, hbp⟩ := hA [i, i] (by simp)
  obtain ⟨c, _, hc, hcp⟩ := hA [i, i, i] (by simp)
  have hb₁ : wordValue T X (b + 1) [i] < 2 ^ b := hbp 1 (by decide) (by simp)
  have hc₂ : wordValue T X (c + 1) [i, i] < 2 ^ c := hcp 2 (by decide) (by simp)
  have hab := strictly_later hT hX [i] ha hb₁
  have hbc := strictly_later hT hX [i, i] hb hc₂
  have he₂ := project_word hT hX [i, i] (show a + 1 ≤ b + 1 by omega)
  have he₃ := project_word hT hX [i, i, i] (show a + 1 ≤ c + 1 by omega)
  rw [hb, project_middle_high hab] at he₂
  rw [hc, project_middle_high (lt_trans hab hbc)] at he₃
  have hx := hX.entries i (a + 1)
  have hsingle : wordValue T X (a + 1) [i] = X i (a + 1) :=
    hT.leftIdentity _ _ hx
  have htrip :
      wordValue T X (a + 1) [i, i, i] =
        T (a + 1) (wordValue T X (a + 1) [i, i]) (X i (a + 1)) := rfl
  rw [htrip, ← he₂, hT.leftIdentity _ _ hx, ← hsingle, ha] at he₃
  have hp : 0 < (2 : ℕ) ^ a := by positivity
  rw [pow_succ] at he₃
  omega

end OMA.S_mo_326224

open OMA.S_mo_326224

theorem OMA.solution : type_of% @OMA.S_mo_326224.main := by
  intro k d ClosedForm PolynomialTime hk _ h
  obtain ⟨T, X, A, hT, hX, hA, _⟩ := h
  exact inadmissible ⟨0, hk⟩ hT hX hA
