import OMAStatements.S_mo_258482

open OMA.S_mo_258482

private lemma rightLin_zero {R : Type} [Ring R] {m k : Nat}
    {g : (Fin m → R) → (Fin k → R)} (hg : IsRightLin g) (j : Fin k) :
    g (fun _ => 0) j = 0 := by
  have h0 : (fun _ : Fin m => (0 : R) * 0) = (fun _ : Fin m => (0 : R)) := by
    funext _
    exact zero_mul 0
  have h := hg.2 (fun _ => 0) 0 j
  rw [h0, mul_zero] at h
  exact h

private lemma rightLin_fin0 {R : Type} [Ring R] {m k : Nat}
    {g : (Fin m → R) → (Fin k → R)} (hg : IsRightLin g) (hm : m = 0)
    (v : Fin m → R) (j : Fin k) : g v j = 0 := by
  have hv : v = (fun _ => 0) := by
    funext i
    exact False.elim (Nat.not_lt_zero i.1 (hm ▸ i.2))
  rw [hv]
  exact rightLin_zero hg j

private lemma rightLin_preserves_ideal {R : Type} [Ring R] {I : R → Prop}
    (hI : IsLeftIdeal I) :
    ∀ {m k : Nat} (g : (Fin m → R) → (Fin k → R)),
      IsRightLin g →
      ∀ v : Fin m → R, (∀ i : Fin m, I (v i)) →
      ∀ j : Fin k, I (g v j) := by
  intro m
  induction m with
  | zero =>
    intro k g hg v _ j
    rw [rightLin_fin0 hg rfl v j]
    exact hI.1
  | succ m ih =>
    intro k g hg v hv j
    let g' : (Fin m → R) → (Fin k → R) :=
      fun u => g (fun i => if h : i.1 < m then u ⟨i.1, h⟩ else 0)
    have hg' : IsRightLin g' := by
      refine ⟨?_, ?_⟩
      · intro u₁ u₂ j'
        have hfun :
            (fun i : Fin (m + 1) =>
              if h : i.1 < m then u₁ ⟨i.1, h⟩ + u₂ ⟨i.1, h⟩ else (0 : R)) =
            (fun i : Fin (m + 1) =>
              (if h : i.1 < m then u₁ ⟨i.1, h⟩ else 0) +
              (if h : i.1 < m then u₂ ⟨i.1, h⟩ else 0)) := by
          funext i
          by_cases h : i.1 < m
          · simp [h]
          · simp [h]
        dsimp only [g']
        rw [hfun]
        exact hg.1 _ _ j'
      · intro u r j'
        have hfun :
            (fun i : Fin (m + 1) =>
              if h : i.1 < m then u ⟨i.1, h⟩ * r else (0 : R)) =
            (fun i : Fin (m + 1) =>
              (if h : i.1 < m then u ⟨i.1, h⟩ else 0) * r) := by
          funext i
          by_cases h : i.1 < m
          · simp [h]
          · simp [h]
        dsimp only [g']
        rw [hfun]
        exact hg.2 _ r j'
    let v_head : Fin (m + 1) → R := fun i => if i.1 < m then v i else 0
    let e_last : Fin (m + 1) → R := fun i => if i.1 = m then 1 else 0
    let c_last : R := v ⟨m, Nat.lt_succ_self m⟩
    have hv_split : v = fun i => v_head i + e_last i * c_last := by
      funext i
      dsimp only [v_head, e_last, c_last]
      by_cases h : i.1 < m
      · have hne : i.1 ≠ m := Nat.ne_of_lt h
        simp [h, hne]
      · have heq : i.1 = m := by omega
        have hfi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
        simp [hfi]
    have h1 : I (g v_head j) := by
      have hhead : g v_head j = g' (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) j := by
        dsimp only [g', v_head]
        rfl
      rw [hhead]
      exact ih g' hg' (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i => hv ⟨i.1, Nat.lt_succ_of_lt i.2⟩) j
    have h2 : I (g (fun i => e_last i * c_last) j) := by
      rw [hg.2 e_last c_last j]
      exact hI.2.2.1 (g e_last j) c_last (hv ⟨m, Nat.lt_succ_self m⟩)
    rw [hv_split, hg.1 v_head (fun i => e_last i * c_last) j]
    exact hI.2.1 _ _ h1 h2

private lemma non_null_homotopic_shift {R : Type} [Ring R]
    {I : R → Prop} {n : Int → Nat}
    {d : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 1)) → R)}
    {a b : Int}
    (hI : IsLeftIdeal I) (hC : IsComplex n d) (hMin : IsMinimal I n d)
    (hBdd : IsBoundedIn n a b) (hna : 0 < n a) (hnb : 0 < n b) (_hab : a < b) :
    ∃ f : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + (b - a))) → R),
      IsChainMap n d (b - a) f ∧ ¬ IsNullHomotopic n d (b - a) f := by
  let f : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + (b - a))) → R) :=
    fun i v j =>
      if hi : i = a then
        if j.1 = 0 then v ⟨0, hi ▸ hna⟩ else 0
      else 0
  refine ⟨f, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i
      refine ⟨?_, ?_⟩
      · intro u v j
        dsimp only [f]
        by_cases hi : i = a
        · simp only [hi, dite_true]
          by_cases hj : j.1 = 0
          · simp [hj]
          · simp [hj]
        · simp [hi]
      · intro u r j
        dsimp only [f]
        by_cases hi : i = a
        · simp only [hi, dite_true]
          by_cases hj : j.1 = 0
          · simp [hj]
          · simp [hj]
        · simp [hi]
    · intro i v j
      by_cases hi : i = a
      · have hzero : n (i + 1 + (b - a)) = 0 := hBdd (i + 1 + (b - a)) (Or.inr (by omega))
        exact False.elim (Nat.not_lt_zero j.1 (hzero ▸ j.2))
      · have hfi : f i v = fun _ => 0 := by
          funext k
          dsimp only [f]
          simp [hi]
        dsimp only [castVec]
        rw [hfi, rightLin_zero (hC.1 (i + (b - a)))]
        by_cases hi1 : i + 1 = a
        · have hni : n i = 0 := hBdd i (Or.inl (by omega))
          have hdi : d i v = fun _ => 0 := by
            funext k
            exact rightLin_fin0 (hC.1 i) hni v k
          rw [hdi]
          dsimp only [f]
          simp [hi1]
        · dsimp only [f]
          simp [hi1]
  · rintro ⟨s, hs_lin, hs_eq⟩
    have hnab : 0 < n (a + (b - a)) := by
      have heq : a + (b - a) = b := by omega
      rw [heq]
      exact hnb
    let e0 : Fin (n a) → R := fun k => if k.1 = 0 then 1 else 0
    have heval := hs_eq a e0 ⟨0, hnab⟩
    have hlhs : f a e0 ⟨0, hnab⟩ = 1 := by
      dsimp only [f, e0]
      simp
    rw [hlhs] at heval
    have hterm1 : I (castVec (congrArg n (Int.sub_add_cancel (a + (b - a)) 1))
        (d (a + (b - a) - 1) (s a e0)) ⟨0, hnab⟩) := by
      dsimp only [castVec]
      exact hMin (a + (b - a) - 1) (s a e0) _
    have hterm2 : I (castVec (congrArg n (by omega)) (s (a + 1) (d a e0)) ⟨0, hnab⟩) := by
      dsimp only [castVec]
      exact rightLin_preserves_ideal hI (s (a + 1)) (hs_lin (a + 1)) (d a e0) (hMin a e0) _
    have h1 : I 1 := by
      rw [heval]
      exact hI.2.1 _ _ hterm1 hterm2
    exact hI.2.2.2 h1

theorem OMA.solution : type_of% @OMA.S_mo_258482.main := by
  intro R _ I n d a b hI hC hMin hBdd hna hnb
  have hconc : a ≤ b → IsTilting n d → a = b := by
    intro hle hTilt
    by_cases hlt : a < b
    · rcases non_null_homotopic_shift hI hC hMin hBdd hna hnb hlt with ⟨f, hf, hnot⟩
      have hne : b - a ≠ 0 := by omega
      exact False.elim (hnot (hTilt (b - a) hne f hf))
    · omega
  refine ⟨fun hlt => non_null_homotopic_shift hI hC hMin hBdd hna hnb hlt, hconc, ?_⟩
  intro hle hTilt hna1
  have hzero_ne : ∀ i : Int, i ≠ a → n i = 0 := by
    intro i hi
    have hab : a = b := hconc hle hTilt
    apply hBdd i
    rw [← hab]
    omega
  have hna0 : 0 < n (a + 0) := by
    rw [Int.add_zero]
    exact hna
  refine ⟨?_, ?_⟩
  -- (3a) Every null-homotopic chain endomorphism vanishes identically
  · rintro f ⟨s, hs_lin, hs_eq⟩ i v j
    by_cases hi : i = a
    · subst hi
      rw [hs_eq i v j]
      dsimp only [castVec]
      rw [rightLin_fin0 (hC.1 (i + 0 - 1)) (hzero_ne (i + 0 - 1) (by omega)),
        rightLin_fin0 (hs_lin (i + 1)) (hzero_ne (i + 1) (by omega)), add_zero]
    · have hni : n (i + 0) = 0 := hzero_ne (i + 0) (by omega)
      exact False.elim (Nat.not_lt_zero j.1 (hni ▸ j.2))
  -- (3b) Ring isomorphism `ev` and `sc` between `End(T)` and `R`
  · let ev : (∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R)) → R :=
      fun f => f a (fun _ => 1) ⟨0, hna0⟩
    let sc : R → (∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R)) :=
      fun r i v _ => if hi : i = a then r * v ⟨0, hi ▸ hna⟩ else 0
    refine ⟨ev, sc, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      refine ⟨?_, ?_⟩
      · intro i
        refine ⟨?_, ?_⟩
        · intro u v j
          dsimp only [sc]
          by_cases hi : i = a
          · simp only [hi, dite_true]
            exact mul_add r _ _
          · simp [hi]
        · intro u c j
          dsimp only [sc]
          by_cases hi : i = a
          · simp only [hi, dite_true]
            exact (mul_assoc r _ c).symm
          · simp [hi]
      · intro i v j
        by_cases hi : i + 1 = a
        · have hni : n i = 0 := hzero_ne i (by omega)
          have hdi : d i v = fun _ => 0 := by
            funext k
            exact rightLin_fin0 (hC.1 i) hni v k
          have hsci : sc r i v = fun _ => 0 := by
            funext k
            dsimp only [sc]
            have hne : i ≠ a := by omega
            simp [hne]
          dsimp only [castVec]
          rw [hsci, rightLin_zero (hC.1 (i + 0)), hdi]
          dsimp only [sc]
          simp [hi]
        · have h0 : n (i + 1 + 0) = 0 := hzero_ne (i + 1 + 0) (by omega)
          exact False.elim (Nat.not_lt_zero j.1 (h0 ▸ j.2))
    · intro r
      dsimp only [ev, sc]
      simp
    · intro f hf i v j
      by_cases hi : i = a
      · subst hi
        have hv : v = fun _ => (1 : R) * v ⟨0, hna⟩ := by
          funext k
          have hk : k = ⟨0, hna⟩ := Fin.ext (by omega)
          rw [hk, one_mul]
        have hj : j = ⟨0, hna0⟩ := Fin.ext (by
          have hna0_eq : n (i + 0) = 1 := by rw [Int.add_zero]; exact hna1
          omega)
        dsimp only [sc, ev]
        simp only [dite_true]
        rw [hj]
        have hlin := (hf.1 i).2 (fun _ => 1) (v ⟨0, hna⟩) ⟨0, hna0⟩
        rw [← hv] at hlin
        exact hlin
      · have hni : n (i + 0) = 0 := hzero_ne (i + 0) (by omega)
        exact False.elim (Nat.not_lt_zero j.1 (hni ▸ j.2))
    · rfl
    · intro f g
      rfl
    · intro f g hg
      dsimp only [ev]
      have hv : castVec (congrArg n (Int.add_zero a)) (f a (fun _ => 1)) =
          fun _ => (1 : R) * f a (fun _ => 1) ⟨0, hna0⟩ := by
        funext k
        dsimp only [castVec]
        have hk : k.1 = 0 := by omega
        rw [one_mul]
        exact congrArg (f a (fun _ => 1)) (Fin.ext hk)
      rw [hv]
      exact (hg.1 a).2 (fun _ => 1) (f a (fun _ => 1) ⟨0, hna0⟩) ⟨0, hna0⟩
