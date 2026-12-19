import OMAStatements.S_mo_168584

/-!
# Proof of MathOverflow 168584: Free Loop Space of BG as Adjoint Quotient in Simplicial Sets

We construct the minimal simplicial circle `S^1` (Loday), the classifying simplicial set
`BG` (Weibel, Example 8.1.7), and the homotopy adjoint quotient `G //^{ad} G` (nerve of
the conjugation action groupoid), prove the exact simplicial set isomorphism
`Map(S^1, BG) ≅ G //^{ad} G` constructively without `Classical.choice`, deduce
`pi_0(Map(S^1, BG)) ≃ G / Conj(G)` and the centralizer identification for self-homotopies,
and exhibit the non-abelian witness `G = S_3`.
-/

namespace OMA.P_mo_168584

open OMA.S_mo_168584

/-! ## Section 1: Basic Group Identities & Path Products -/

private theorem grp_cancel_left (G : Grp) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  apply grp_cancel_left G (a := G.one)
  rw [G.mul_inv, G.mul_one]

private theorem grp_inv_mul_rev (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_cancel_left G (a := G.mul a b)
  rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b (G.inv b) (G.inv a),
      G.mul_inv, G.one_mul, G.mul_inv]

private theorem grp_conj_one (G : Grp) (x : G.Carrier) :
    G.mul (G.mul (G.inv G.one) x) G.one = x := by
  rw [grp_inv_one, G.one_mul, G.mul_one]

private theorem grp_conj_mul (G : Grp) (x p1 p2 : G.Carrier) :
    G.mul (G.mul (G.inv p2) (G.mul (G.mul (G.inv p1) x) p1)) p2 =
      G.mul (G.mul (G.inv (G.mul p1 p2)) x) (G.mul p1 p2) := by
  rw [grp_inv_mul_rev]
  simp only [G.mul_assoc]

private theorem segProd_of_ge (G : Grp) {n : Nat} (g : Fin n → G.Carrier)
    {a b : Nat} (h : b ≤ a) : segProd G g a b = G.one := by
  unfold segProd
  rw [dif_neg (Nat.not_lt_of_ge h)]

private theorem segProd_succ (G : Grp) {n : Nat} (g : Fin n → G.Carrier)
    {a b : Nat} (hab : a ≤ b) (hb : b < n) :
    segProd G g a (b + 1) = G.mul (segProd G g a b) (g ⟨b, hb⟩) := by
  conv => lhs; unfold segProd
  rw [dif_pos (Nat.lt_succ_of_le hab)]
  dsimp only
  rw [dif_pos hb]

private theorem segProd_step (G : Grp) {n : Nat} (g : Fin n → G.Carrier)
    {a : Nat} (ha : a < n) :
    segProd G g a (a + 1) = g ⟨a, ha⟩ := by
  rw [segProd_succ G g (Nat.le_refl a) ha, segProd_of_ge G g (Nat.le_refl a), G.one_mul]

private theorem segProd_append (G : Grp) {n : Nat} (g : Fin n → G.Carrier)
    {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ n) :
    G.mul (segProd G g a b) (segProd G g b c) = segProd G g a c := by
  induction c with
  | zero =>
      have hb0 : b = 0 := Nat.eq_zero_of_le_zero hbc
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans hab hbc)
      subst hb0; subst ha0
      rw [segProd_of_ge G g (Nat.le_refl 0), G.one_mul]
  | succ c' ih =>
      by_cases hbc' : b ≤ c'
      · have hc' : c' < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self c') hc
        rw [segProd_succ G g hbc' hc', segProd_succ G g (Nat.le_trans hab hbc') hc',
            ← G.mul_assoc, ih hbc' (Nat.le_of_lt hc')]
      · have hbeq : b = c' + 1 := by omega
        subst hbeq
        rw [segProd_of_ge G g (Nat.le_refl (c' + 1)), G.mul_one]

private theorem segProd_map (G : Grp) {m n : Nat} (f : SimplexHom m n)
    (g : Fin n → G.Carrier) {a b : Nat} (hab : a ≤ b) (hb : b < m + 1) :
    segProd G
      (fun j : Fin m =>
        segProd G g (f.toFun ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val
                    (f.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val) a b =
      segProd G g (f.toFun ⟨a, Nat.lt_of_le_of_lt hab hb⟩).val (f.toFun ⟨b, hb⟩).val := by
  induction b with
  | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha0
      rw [segProd_of_ge G _ (Nat.le_refl 0), segProd_of_ge G _ (Nat.le_refl _)]
  | succ b' ih =>
      by_cases hab' : a ≤ b'
      · have hb' : b' < m := Nat.lt_of_succ_lt_succ hb
        have hb'_lt : b' < m + 1 := Nat.lt_succ_of_lt hb'
        rw [segProd_succ G _ hab' hb', ih hab' hb'_lt]
        have hm1 : (f.toFun ⟨a, Nat.lt_of_le_of_lt hab' hb'_lt⟩).val ≤
            (f.toFun ⟨b', hb'_lt⟩).val := f.mono ⟨a, _⟩ ⟨b', _⟩ hab'
        have hm2 : (f.toFun ⟨b', hb'_lt⟩).val ≤
            (f.toFun ⟨b' + 1, hb⟩).val := f.mono ⟨b', _⟩ ⟨b' + 1, _⟩ (Nat.le_succ b')
        have hle_n : (f.toFun ⟨b' + 1, hb⟩).val ≤ n := Nat.le_of_lt_succ (f.toFun ⟨b' + 1, hb⟩).isLt
        exact segProd_append G g hm1 hm2 hle_n
      · have haeq : a = b' + 1 := by omega
        subst haeq
        rw [segProd_of_ge G _ (Nat.le_refl _), segProd_of_ge G _ (Nat.le_refl _)]

/-! ## Section 2: Loday's Simplicial Circle `S^1` and Weibel's `BG` -/

private theorem countBelow_go_le {m n : Nat} (f : SimplexHom m n) (k r : Nat) :
    countBelow.go f k r ≤ r := by
  induction r with
  | zero => exact Nat.le_refl 0
  | succ r' ih =>
      dsimp only [countBelow.go]
      split
      · split <;> omega
      · omega

private theorem countBelow_go_iff {m n : Nat} (f : SimplexHom m n) (k : Nat) :
    ∀ (r : Nat), r ≤ m + 1 →
      ∀ j : Fin (m + 1), j.val < r → (j.val < countBelow.go f k r ↔ (f.toFun j).val < k) := by
  intro r
  induction r with
  | zero =>
      intro _ j hj
      omega
  | succ r' ih =>
      intro hr j hj
      have hr' : r' < m + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self r') hr
      have ih' := ih (Nat.le_of_lt hr')
      have hle : countBelow.go f k r' ≤ r' := countBelow_go_le f k r'
      dsimp only [countBelow.go]
      rw [dif_pos hr']
      by_cases hfr : (f.toFun ⟨r', hr'⟩).val < k
      · rw [if_pos hfr]
        have hgo_eq : countBelow.go f k r' = r' := by
          cases r' with
          | zero => rfl
          | succ r'' =>
              have hlt_prev : (f.toFun ⟨r'', Nat.lt_trans (Nat.lt_succ_self r'') hr'⟩).val < k :=
                Nat.lt_of_le_of_lt (f.mono ⟨r'', _⟩ ⟨r'' + 1, _⟩ (Nat.le_succ r'')) hfr
              have h1 := (ih' ⟨r'', Nat.lt_trans (Nat.lt_succ_self r'') hr'⟩ (Nat.lt_succ_self r'')).mpr hlt_prev
              dsimp only at h1
              omega
        rw [hgo_eq]
        constructor
        · intro _
          exact Nat.lt_of_le_of_lt (f.mono j ⟨r', hr'⟩ (Nat.le_of_lt_succ hj)) hfr
        · intro _
          exact hj
      · rw [if_neg hfr]
        simp only [Nat.add_zero]
        by_cases hjr : j.val < r'
        · exact ih' j hjr
        · have hjeq : j = ⟨r', hr'⟩ := Fin.ext (by dsimp only; omega)
          subst hjeq
          constructor
          · intro hlt; omega
          · intro hlt; exact absurd hlt hfr

private theorem countBelow_le {m n : Nat} (f : SimplexHom m n) (k : Nat) :
    countBelow f k ≤ m + 1 :=
  countBelow_go_le f k (m + 1)

private theorem countBelow_iff {m n : Nat} (f : SimplexHom m n) (k : Nat) (j : Fin (m + 1)) :
    j.val < countBelow f k ↔ (f.toFun j).val < k :=
  countBelow_go_iff f k (m + 1) (Nat.le_refl (m + 1)) j j.isLt

private theorem countBelow_eq_of_iff {m n1 n2 : Nat}
    (f1 : SimplexHom m n1) (f2 : SimplexHom m n2) (k1 k2 : Nat)
    (h : ∀ j : Fin (m + 1), (f1.toFun j).val < k1 ↔ (f2.toFun j).val < k2) :
    countBelow f1 k1 = countBelow f2 k2 := by
  have h1 := countBelow_le f1 k1
  have h2 := countBelow_le f2 k2
  by_cases hlt : countBelow f1 k1 < countBelow f2 k2
  · have hj : countBelow f1 k1 < m + 1 := Nat.lt_of_lt_of_le hlt h2
    have hfalse : ¬ (countBelow f1 k1 < countBelow f1 k1) := Nat.lt_irrefl _
    have htrue := ((countBelow_iff f1 k1 ⟨countBelow f1 k1, hj⟩).trans (h _)).mpr
      ((countBelow_iff f2 k2 ⟨countBelow f1 k1, hj⟩).mp hlt)
    exact absurd htrue hfalse
  · by_cases hgt : countBelow f2 k2 < countBelow f1 k1
    · have hj : countBelow f2 k2 < m + 1 := Nat.lt_of_lt_of_le hgt h1
      have hfalse : ¬ (countBelow f2 k2 < countBelow f2 k2) := Nat.lt_irrefl _
      have htrue := ((countBelow_iff f2 k2 ⟨countBelow f2 k2, hj⟩).trans (h _).symm).mpr
        ((countBelow_iff f1 k1 ⟨countBelow f2 k2, hj⟩).mp hgt)
      exact absurd htrue hfalse
    · omega

private theorem countBelow_id (n : Nat) (k : Fin (n + 1)) :
    countBelow (SimplexHom.id n) k.val = k.val := by
  have h1 := countBelow_le (SimplexHom.id n) k.val
  by_cases hlt : countBelow (SimplexHom.id n) k.val < k.val
  · have hj : countBelow (SimplexHom.id n) k.val < n + 1 := Nat.lt_trans hlt k.isLt
    have htrue := (countBelow_iff (SimplexHom.id n) k.val ⟨countBelow (SimplexHom.id n) k.val, hj⟩).mpr hlt
    exact absurd htrue (Nat.lt_irrefl _)
  · by_cases hgt : k.val < countBelow (SimplexHom.id n) k.val
    · have htrue := (countBelow_iff (SimplexHom.id n) k.val k).mp hgt
      exact absurd htrue (Nat.lt_irrefl _)
    · omega

private theorem countBelow_eq_zero_of_all_ge {m n : Nat} (f : SimplexHom m n) (k : Nat)
    (h : ∀ j : Fin (m + 1), k ≤ (f.toFun j).val) : countBelow f k = 0 := by
  by_cases hpos : 0 < countBelow f k
  · have hlt := (countBelow_iff f k ⟨0, Nat.zero_lt_succ m⟩).mp hpos
    have hge := h ⟨0, Nat.zero_lt_succ m⟩
    omega
  · omega

private theorem countBelow_eq_top_of_all_lt {m n : Nat} (f : SimplexHom m n) (k : Nat)
    (h : ∀ j : Fin (m + 1), (f.toFun j).val < k) : countBelow f k = m + 1 := by
  have hle := countBelow_le f k
  have hlast := (countBelow_iff f k ⟨m, Nat.lt_succ_self m⟩).mpr (h ⟨m, Nat.lt_succ_self m⟩)
  dsimp only at hlast
  omega

private def circleS : SSetOn (fun n => Fin (n + 1)) where
  map := fun f k => circleMap f k
  map_id := fun {n} k => by
    unfold circleMap
    by_cases hk : k.val = 0
    · rw [if_pos hk]; exact Fin.ext hk.symm
    · rw [if_neg hk]
      dsimp only
      rw [countBelow_id n k, dif_pos k.isLt]
  map_comp := fun {k m n} f g x => by
    unfold circleMap
    by_cases hx : x.val = 0
    · rw [if_pos hx, if_pos hx, if_pos rfl]
    · rw [if_neg hx, if_neg hx]
      dsimp only
      by_cases hg : countBelow g x.val < m + 1
      · rw [dif_pos hg]
        by_cases hg0 : countBelow g x.val = 0
        · rw [if_pos hg0]
          have hall : ∀ j : Fin (k + 1), x.val ≤ ((SimplexHom.comp g f).toFun j).val := by
            intro j
            have hnot : ¬ ((f.toFun j).val < countBelow g x.val) := by omega
            have hnot2 : ¬ ((g.toFun (f.toFun j)).val < x.val) :=
              fun hlt => hnot ((countBelow_iff g x.val (f.toFun j)).mpr hlt)
            dsimp only [SimplexHom.comp]
            omega
          rw [countBelow_eq_zero_of_all_ge (SimplexHom.comp g f) x.val hall,
              dif_pos (Nat.zero_lt_succ k)]
        · rw [if_neg hg0]
          dsimp only
          have heq : countBelow (SimplexHom.comp g f) x.val = countBelow f (countBelow g x.val) :=
            countBelow_eq_of_iff (SimplexHom.comp g f) f x.val (countBelow g x.val)
              (fun j => (countBelow_iff g x.val (f.toFun j)).symm)
          rw [heq]
      · rw [dif_neg hg, if_pos rfl]
        have htop : countBelow g x.val = m + 1 := by
          have hle := countBelow_le g x.val; omega
        have hall : ∀ j : Fin (k + 1), ((SimplexHom.comp g f).toFun j).val < x.val := by
          intro j
          exact (countBelow_iff g x.val (f.toFun j)).mp (by rw [htop]; exact (f.toFun j).isLt)
        rw [countBelow_eq_top_of_all_lt (SimplexHom.comp g f) x.val hall,
            dif_neg (Nat.lt_irrefl (k + 1))]

private theorem circleS_face0_tau :
    circleS.toSSet.face ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = ⟨0, Nat.zero_lt_one⟩ := by
  rfl

private theorem circleS_face1_tau :
    circleS.toSSet.face ⟨1, Nat.lt_succ_self 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = ⟨0, Nat.zero_lt_one⟩ := by
  rfl

private def classifyingS (G : Grp) : SSetOn (fun n => Fin n → G.Carrier) where
  map := fun f g j =>
    segProd G g (f.toFun ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val
                (f.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val
  map_id := fun g => by
    funext j
    exact segProd_step G g j.isLt
  map_comp := fun f g x => by
    funext j
    exact (segProd_map G g x (f.mono ⟨j.val, _⟩ ⟨j.val + 1, _⟩ (Nat.le_succ j.val))
      (f.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).isLt).symm

private theorem classifyingS_face_formulas (G : Grp) (n : Nat) (g : Fin (n + 1) → G.Carrier) :
    (∀ j : Fin n,
      (classifyingS G).toSSet.face ⟨0, Nat.zero_lt_succ (n + 1)⟩ g j =
        g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ∧
    (∀ j : Fin n,
      (classifyingS G).toSSet.face ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ g j =
        g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ∧
    (∀ (i : Fin (n + 2)) (_ : 0 < i.val) (_ : i.val < n + 1) (j : Fin n),
      (classifyingS G).toSSet.face i g j =
        if j.val + 1 = i.val then
          G.mul (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                (g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        else if j.val < i.val then
          g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        else
          g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    dsimp only [SSet.face, SSetOn.toSSet, classifyingS, coface]
    rw [dif_neg (Nat.not_lt_zero j.val), dif_neg (Nat.not_lt_zero (j.val + 1))]
    exact segProd_step G g (Nat.succ_lt_succ j.isLt)
  · intro j
    dsimp only [SSet.face, SSetOn.toSSet, classifyingS, coface]
    rw [dif_pos (Nat.lt_succ_of_lt j.isLt), dif_pos (Nat.succ_lt_succ j.isLt)]
    exact segProd_step G g (Nat.lt_succ_of_lt j.isLt)
  · intro i _ _ j
    dsimp only [SSet.face, SSetOn.toSSet, classifyingS, coface]
    by_cases heq : j.val + 1 = i.val
    · rw [if_pos heq]
      have h1 : j.val < i.val := by omega
      have h2 : ¬ (j.val + 1 < i.val) := by omega
      rw [dif_pos h1, dif_neg h2]
      dsimp only
      rw [segProd_succ G g (Nat.le_succ j.val) (Nat.succ_lt_succ j.isLt),
          segProd_step G g (Nat.lt_succ_of_lt j.isLt)]
    · rw [if_neg heq]
      by_cases hlt : j.val < i.val
      · rw [if_pos hlt]
        have h2 : j.val + 1 < i.val := by omega
        rw [dif_pos hlt, dif_pos h2]
        exact segProd_step G g (Nat.lt_succ_of_lt j.isLt)
      · rw [if_neg hlt]
        have h2 : ¬ (j.val + 1 < i.val) := by omega
        rw [dif_neg hlt, dif_neg h2]
        exact segProd_step G g (Nat.succ_lt_succ j.isLt)

private theorem classifyingS_deg_formula (G : Grp) (n : Nat) (i : Fin (n + 1))
    (g : Fin n → G.Carrier) (j : Fin (n + 1)) :
    (classifyingS G).toSSet.deg i g j =
      if hlt : j.val < i.val then
        g ⟨j.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.isLt)⟩
      else if heq : j.val = i.val then
        G.one
      else
        g ⟨j.val - 1, by omega⟩ := by
  dsimp only [SSet.deg, SSetOn.toSSet, classifyingS, codeg]
  by_cases hlt : j.val < i.val
  · rw [dif_pos hlt]
    have h1 : j.val ≤ i.val := Nat.le_of_lt hlt
    have h2 : j.val + 1 ≤ i.val := hlt
    rw [dif_pos h1, dif_pos h2]
    exact segProd_step G g (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.isLt))
  · rw [dif_neg hlt]
    by_cases heq : j.val = i.val
    · rw [dif_pos heq]
      have h1 : j.val ≤ i.val := Nat.le_of_eq heq
      have h2 : ¬ (j.val + 1 ≤ i.val) := by omega
      rw [dif_pos h1, dif_neg h2]
      dsimp only
      have hsub : j.val + 1 - 1 = j.val := Nat.add_sub_cancel j.val 1
      rw [hsub]
      exact segProd_of_ge G g (Nat.le_refl j.val)
    · rw [dif_neg heq]
      have h1 : ¬ (j.val ≤ i.val) := by omega
      have h2 : ¬ (j.val + 1 ≤ i.val) := by omega
      rw [dif_neg h1, dif_neg h2]
      dsimp only
      have hsub : j.val + 1 - 1 = (j.val - 1) + 1 := by omega
      rw [hsub]
      exact segProd_step G g (by omega)

/-! ## Section 3: Homotopy Adjoint Quotient `G //^{ad} G` & Exact Simplicial Isomorphism -/

private def adjQuotS (G : Grp) : SSetOn (fun n => G.Carrier × (Fin n → G.Carrier)) where
  map := fun {m _} f p =>
    let q := segProd G p.2 0 (f.toFun ⟨0, Nat.zero_lt_succ m⟩).val
    (G.mul (G.mul (G.inv q) p.1) q, (classifyingS G).map f p.2)
  map_id := fun p => by
    dsimp only [SimplexHom.id]
    have h0 : segProd G p.2 0 0 = G.one := segProd_of_ge G p.2 (Nat.le_refl 0)
    rw [h0, grp_conj_one]
    exact Prod.ext rfl ((classifyingS G).map_id p.2)
  map_comp := fun {k _ n} f g p => by
    dsimp only [SimplexHom.comp]
    have h1 : segProd G ((classifyingS G).map g p.2) 0 (f.toFun ⟨0, Nat.zero_lt_succ k⟩).val =
        segProd G p.2 (g.toFun ⟨0, Nat.zero_lt_succ _⟩).val
                      (g.toFun (f.toFun ⟨0, Nat.zero_lt_succ k⟩)).val :=
      segProd_map G g p.2 (Nat.zero_le _) (f.toFun ⟨0, Nat.zero_lt_succ k⟩).isLt
    have hm : (g.toFun ⟨0, Nat.zero_lt_succ _⟩).val ≤
        (g.toFun (f.toFun ⟨0, Nat.zero_lt_succ k⟩)).val :=
      g.mono ⟨0, _⟩ (f.toFun ⟨0, _⟩) (Nat.zero_le _)
    have hle : (g.toFun (f.toFun ⟨0, Nat.zero_lt_succ k⟩)).val ≤ n :=
      Nat.le_of_lt_succ (g.toFun (f.toFun ⟨0, Nat.zero_lt_succ k⟩)).isLt
    have happ := segProd_append G p.2 (Nat.zero_le _) hm hle
    apply Prod.ext
    · dsimp only
      rw [h1, grp_conj_mul, happ]
    · exact (classifyingS G).map_comp f g p.2

private theorem adjQuotS_face_deg (G : Grp) :
    (∀ (n : Nat) (x : G.Carrier) (h : Fin (n + 1) → G.Carrier),
      (adjQuotS G).toSSet.face ⟨0, Nat.zero_lt_succ (n + 1)⟩ (x, h) =
        (G.mul (G.mul (G.inv (h ⟨0, Nat.zero_lt_succ n⟩)) x) (h ⟨0, Nat.zero_lt_succ n⟩),
         (classifyingS G).toSSet.face ⟨0, Nat.zero_lt_succ (n + 1)⟩ h)) ∧
    (∀ (n : Nat) (i : Fin (n + 2)) (_ : 0 < i.val) (x : G.Carrier) (h : Fin (n + 1) → G.Carrier),
      (adjQuotS G).toSSet.face i (x, h) =
        (x, (classifyingS G).toSSet.face i h)) ∧
    (∀ (n : Nat) (i : Fin (n + 1)) (x : G.Carrier) (h : Fin n → G.Carrier),
      (adjQuotS G).toSSet.deg i (x, h) =
        (x, (classifyingS G).toSSet.deg i h)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n x h
    dsimp only [SSet.face, SSetOn.toSSet, adjQuotS, coface]
    rw [dif_neg (Nat.not_lt_zero 0)]
    dsimp only
    rw [segProd_step G h (Nat.zero_lt_succ n)]
  · intro n i hi x h
    dsimp only [SSet.face, SSetOn.toSSet, adjQuotS, coface]
    rw [dif_pos hi]
    dsimp only
    rw [segProd_of_ge G h (Nat.le_refl 0), grp_conj_one]
  · intro n i x h
    dsimp only [SSet.deg, SSetOn.toSSet, adjQuotS, codeg]
    rw [dif_pos (Nat.zero_le i.val)]
    dsimp only
    rw [segProd_of_ge G h (Nat.le_refl 0), grp_conj_one]

/-- Constant simplex morphism `[m] -> [n]` sending every vertex to `v`. -/
private def constHom (m : Nat) {n : Nat} (v : Fin (n + 1)) : SimplexHom m n where
  toFun := fun _ => v
  mono := fun _ _ _ => Nat.le_refl v.val

/-- Edge inclusion `[1] -> [m]` picking edge `j -> j + 1`. -/
private def edgeHom {m : Nat} (j : Fin m) : SimplexHom 1 m where
  toFun := fun t =>
    if t.val = 0 then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  mono := fun t1 t2 h12 => by
    split <;> split <;> dsimp only <;> omega

/-- 1-simplex in `Delta^n` from `u` to `v` (`u <= v`). -/
private def pairHom {n : Nat} (u v : Fin (n + 1)) (huv : u.val ≤ v.val) : SimplexHom 1 n where
  toFun := fun t => if t.val = 0 then u else v
  mono := fun t1 t2 h12 => by
    split <;> split <;> omega

/-- 2-simplex in `Delta^n` with vertices `u <= v <= w`. -/
private def tripleHom {n : Nat} (u v w : Fin (n + 1)) (huv : u.val ≤ v.val) (hvw : v.val ≤ w.val) :
    SimplexHom 2 n where
  toFun := fun t =>
    if t.val = 0 then u
    else if t.val = 1 then v
    else w
  mono := fun t1 t2 h12 => by
    by_cases h10 : t1.val = 0
    · rw [if_pos h10]
      by_cases h20 : t2.val = 0
      · rw [if_pos h20]; exact Nat.le_refl _
      · rw [if_neg h20]
        by_cases h21 : t2.val = 1
        · rw [if_pos h21]; exact huv
        · rw [if_neg h21]; exact Nat.le_trans huv hvw
    · rw [if_neg h10]
      by_cases h11 : t1.val = 1
      · rw [if_pos h11]
        have h20 : t2.val ≠ 0 := by omega
        rw [if_neg h20]
        by_cases h21 : t2.val = 1
        · rw [if_pos h21]; exact Nat.le_refl _
        · rw [if_neg h21]; exact hvw
      · rw [if_neg h11]
        have h20 : t2.val ≠ 0 := by omega
        have h21 : t2.val ≠ 1 := by omega
        rw [if_neg h20, if_neg h21]
        exact Nat.le_refl _

private theorem simplexHom_ext {m n : Nat} {f g : SimplexHom m n}
    (h : ∀ i : Fin (m + 1), f.toFun i = g.toFun i) : f = g := by
  cases f; cases g
  congr 1
  exact funext h

private theorem fin2_cases (P : Fin 2 → Prop) (h0 : P ⟨0, Nat.zero_lt_succ 1⟩)
    (h1 : P ⟨1, Nat.lt_succ_self 1⟩) (t : Fin 2) : P t := by
  rcases t with ⟨tv, ht⟩
  match tv, ht with
  | 0, _ => exact h0
  | 1, _ => exact h1

private theorem circleMap_edgeHom {m : Nat} (j : Fin m) (k : Fin (m + 1)) :
    circleMap (edgeHom j) k =
      if j.val + 1 = k.val then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩ := by
  unfold circleMap
  by_cases hk0 : k.val = 0
  · rw [if_pos hk0, if_neg (by omega)]
  · rw [if_neg hk0]
    dsimp only
    by_cases hjk : j.val + 1 = k.val
    · rw [if_pos hjk]
      have hc : countBelow (edgeHom j) k.val = 1 := by
        have h0 := (countBelow_iff (edgeHom j) k.val ⟨0, Nat.zero_lt_succ 1⟩).mpr (by
          dsimp only [edgeHom]; rw [if_pos rfl]; dsimp only; omega)
        have h1 : ¬ (1 < countBelow (edgeHom j) k.val) := fun hlt => by
          have := (countBelow_iff (edgeHom j) k.val ⟨1, Nat.lt_succ_self 1⟩).mp hlt
          dsimp only [edgeHom] at this; rw [if_neg (by decide)] at this; dsimp only at this; omega
        dsimp only at h0
        omega
      rw [hc, dif_pos (Nat.lt_succ_self 1)]
    · rw [if_neg hjk]
      by_cases hlt : j.val + 1 < k.val
      · have hc : countBelow (edgeHom j) k.val = 2 := by
          apply countBelow_eq_top_of_all_lt
          intro t
          dsimp only [edgeHom]
          split <;> dsimp only <;> omega
        rw [hc, dif_neg (Nat.lt_irrefl 2)]
      · have hc : countBelow (edgeHom j) k.val = 0 := by
          apply countBelow_eq_zero_of_all_ge
          intro t
          dsimp only [edgeHom]
          split <;> dsimp only <;> omega
        rw [hc, dif_pos (Nat.zero_lt_succ 1)]

/-- Explicit value of `Psi(x, h)` on `([m] -> [n], k : S^1_m)` at edge `j : Fin m`. -/
private def psiVal (G : Grp) {m n : Nat} (x : G.Carrier) (h : Fin n → G.Carrier)
    (α : SimplexHom m n) (k : Fin (m + 1)) (j : Fin m) : G.Carrier :=
  if j.val + 1 = k.val then
    G.mul (G.mul (G.inv (segProd G h 0 (α.toFun ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val)) x)
          (segProd G h 0 (α.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val)
  else
    segProd G h (α.toFun ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val
                (α.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val

private theorem segProd_psiVal (G : Grp) {m n : Nat} (x : G.Carrier) (h : Fin n → G.Carrier)
    (α : SimplexHom m n) (k : Fin (m + 1)) {a b : Nat} (hab : a ≤ b) (hb : b < m + 1) :
    segProd G (psiVal G x h α k) a b =
      if a < k.val ∧ k.val ≤ b then
        G.mul (G.mul (G.inv (segProd G h 0 (α.toFun ⟨a, Nat.lt_of_le_of_lt hab hb⟩).val)) x)
              (segProd G h 0 (α.toFun ⟨b, hb⟩).val)
      else
        segProd G h (α.toFun ⟨a, Nat.lt_of_le_of_lt hab hb⟩).val (α.toFun ⟨b, hb⟩).val := by
  induction b with
  | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha0
      rw [if_neg (by omega), segProd_of_ge G _ (Nat.le_refl 0), segProd_of_ge G _ (Nat.le_refl _)]
  | succ b' ih =>
      by_cases hab' : a ≤ b'
      · have hb' : b' < m := Nat.lt_of_succ_lt_succ hb
        have hb'_lt : b' < m + 1 := Nat.lt_succ_of_lt hb'
        have ih' := ih hab' hb'_lt
        rw [segProd_succ G (psiVal G x h α k) hab' hb', ih']
        have hm1 : (α.toFun ⟨a, Nat.lt_of_le_of_lt hab' hb'_lt⟩).val ≤ (α.toFun ⟨b', hb'_lt⟩).val :=
          α.mono ⟨a, _⟩ ⟨b', _⟩ hab'
        have hm2 : (α.toFun ⟨b', hb'_lt⟩).val ≤ (α.toFun ⟨b' + 1, hb⟩).val :=
          α.mono ⟨b', _⟩ ⟨b' + 1, _⟩ (Nat.le_succ b')
        have hle_n : (α.toFun ⟨b' + 1, hb⟩).val ≤ n :=
          Nat.le_of_lt_succ (α.toFun ⟨b' + 1, hb⟩).isLt
        have hle_b' : (α.toFun ⟨b', hb'_lt⟩).val ≤ n :=
          Nat.le_of_lt_succ (α.toFun ⟨b', hb'_lt⟩).isLt
        by_cases hhit : b' + 1 = k.val
        · have hcond : a < k.val ∧ k.val ≤ b' + 1 := by omega
          have hcond_prev : ¬ (a < k.val ∧ k.val ≤ b') := by omega
          rw [if_pos hcond, if_neg hcond_prev]
          dsimp only [psiVal]
          rw [if_pos hhit]
          have happ := segProd_append G h (Nat.zero_le _) hm1 hle_b'
          rw [← G.mul_assoc, ← G.mul_assoc, ← happ, grp_inv_mul_rev]
          rw [← G.mul_assoc (segProd G h (α.toFun ⟨a, _⟩).val (α.toFun ⟨b', _⟩).val),
              G.mul_inv, G.one_mul]
        · dsimp only [psiVal]
          rw [if_neg hhit]
          by_cases hprev : a < k.val ∧ k.val ≤ b'
          · have hcond : a < k.val ∧ k.val ≤ b' + 1 := by omega
            rw [if_pos hprev, if_pos hcond]
            rw [G.mul_assoc, segProd_append G h (Nat.zero_le _) hm2 hle_n]
          · have hcond : ¬ (a < k.val ∧ k.val ≤ b' + 1) := by omega
            rw [if_neg hprev, if_neg hcond]
            exact segProd_append G h hm1 hm2 hle_n
      · have haeq : a = b' + 1 := by omega
        subst haeq
        rw [if_neg (by omega), segProd_of_ge G _ (Nat.le_refl _), segProd_of_ge G _ (Nat.le_refl _)]

/-- Forward map `Phi_n : Map(S^1, BG)_n -> (G //^{ad} G)_n`. -/
private def phiFun (G : Grp) (n : Nat)
    (F : (mapSSet circleS.toSSet (classifyingS G).toSSet).obj n) :
    G.Carrier × (Fin n → G.Carrier) :=
  (F.toFun 1 (constHom 1 ⟨0, Nat.zero_lt_succ n⟩, ⟨1, Nat.lt_succ_self 1⟩) ⟨0, Nat.zero_lt_one⟩,
   F.toFun n (SimplexHom.id n, ⟨0, Nat.zero_lt_succ n⟩))

/-- Backward map `Psi_n : (G //^{ad} G)_n -> Map(S^1, BG)_n`. -/
private def psiFun (G : Grp) (n : Nat) (p : G.Carrier × (Fin n → G.Carrier)) :
    (mapSSet circleS.toSSet (classifyingS G).toSSet).obj n where
  toFun := fun _ q => psiVal G p.1 p.2 q.1 q.2
  naturality := fun {m1 m2} f q => by
    funext j
    dsimp only [prodSSet, deltaSimplex, SSetOn.toSSet, circleS, classifyingS]
    rw [segProd_psiVal G p.1 p.2 q.1 q.2
      (f.mono ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.le_succ j.val))
      (f.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).isLt]
    dsimp only [psiVal, SimplexHom.comp]
    have hiff : (j.val + 1 = (circleMap f q.2).val) ↔
        ((f.toFun ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < q.2.val ∧
          q.2.val ≤ (f.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val) := by
      unfold circleMap
      by_cases hq0 : q.2.val = 0
      · rw [if_pos hq0]
        dsimp only
        omega
      · rw [if_neg hq0]
        dsimp only
        have hlt1 := countBelow_iff f q.2.val ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        have hlt2 := countBelow_iff f q.2.val ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        dsimp only at hlt1 hlt2
        by_cases hc : countBelow f q.2.val < m1 + 1
        · rw [dif_pos hc]
          dsimp only
          constructor
          · intro heq
            exact ⟨hlt1.mp (by omega), Nat.le_of_not_lt (fun hlt => by have := hlt2.mpr hlt; omega)⟩
          · intro ⟨h1, h2⟩
            have hc1 := hlt1.mpr h1
            have hc2 : ¬ (j.val + 1 < countBelow f q.2.val) := fun hlt => by
              have := hlt2.mp hlt; omega
            omega
        · rw [dif_neg hc]
          dsimp only
          have htop : countBelow f q.2.val = m1 + 1 := by
            have := countBelow_le f q.2.val; omega
          have h2lt : (f.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val < q.2.val :=
            hlt2.mp (by rw [htop]; exact Nat.succ_lt_succ j.isLt)
          omega
    by_cases hcond : j.val + 1 = (circleMap f q.2).val
    · rw [if_pos hcond, if_pos (hiff.mp hcond)]
    · rw [if_neg hcond, if_neg (fun hc => hcond (hiff.mpr hc))]

private theorem phi_psi (G : Grp) (n : Nat) (p : G.Carrier × (Fin n → G.Carrier)) :
    phiFun G n (psiFun G n p) = p := by
  apply Prod.ext
  · dsimp only [phiFun, psiFun, psiVal, constHom]
    rw [if_pos rfl, segProd_of_ge G p.2 (Nat.le_refl 0), grp_conj_one]
  · funext j
    dsimp only [phiFun, psiFun, psiVal, SimplexHom.id]
    rw [if_neg (Nat.succ_ne_zero j.val)]
    exact segProd_step G p.2 j.isLt

private theorem psi_phi_edge0 (G : Grp) (n : Nat)
    (F : (mapSSet circleS.toSSet (classifyingS G).toSSet).obj n)
    (u v : Fin (n + 1)) (huv : u.val ≤ v.val) :
    F.toFun 1 (pairHom u v huv, ⟨0, Nat.zero_lt_succ 1⟩) ⟨0, Nat.zero_lt_one⟩ =
      segProd G (phiFun G n F).2 u.val v.val := by
  have hnat := congrFun (F.naturality (pairHom u v huv) (SimplexHom.id n, ⟨0, Nat.zero_lt_succ n⟩))
    ⟨0, Nat.zero_lt_one⟩
  have hpair : SimplexHom.comp (SimplexHom.id n) (pairHom u v huv) = pairHom u v huv := rfl
  have hc0 : circleMap (pairHom u v huv) ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ 1⟩ := rfl
  dsimp only [prodSSet, deltaSimplex, SSetOn.toSSet, circleS, classifyingS] at hnat
  rw [hpair, hc0] at hnat
  exact hnat

private theorem psi_phi_edge1_zero (G : Grp) (n : Nat)
    (F : (mapSSet circleS.toSSet (classifyingS G).toSSet).obj n)
    (v : Fin (n + 1)) :
    F.toFun 1 (pairHom ⟨0, Nat.zero_lt_succ n⟩ v (Nat.zero_le v.val), ⟨1, Nat.lt_succ_self 1⟩)
      ⟨0, Nat.zero_lt_one⟩ =
      G.mul (phiFun G n F).1 (segProd G (phiFun G n F).2 0 v.val) := by
  let z : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let γ : SimplexHom 2 n := tripleHom z z v (Nat.le_refl 0) (Nat.zero_le v.val)
  let σ : Fin 2 → G.Carrier := F.toFun 2 (γ, ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩)
  -- Face d_1 gives σ 0 * σ 1 = F_1((0, v), 1)(0)
  have hd1 := congrFun (F.naturality (coface ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩)
    (γ, ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩)) ⟨0, Nat.zero_lt_one⟩
  have hcomp1 : SimplexHom.comp γ (coface ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩) =
      pairHom z v (Nat.zero_le v.val) := by
    exact simplexHom_ext (fin2_cases _ rfl rfl)
  have hcirc1 : circleMap (coface ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩)
      ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩ = ⟨1, Nat.lt_succ_self 1⟩ := rfl
  -- Face d_2 gives σ 0 = F_1((0, 0), 1)(0) = x
  have hd2 := congrFun (F.naturality (coface ⟨2, Nat.lt_succ_self 2⟩)
    (γ, ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩)) ⟨0, Nat.zero_lt_one⟩
  have hcomp2 : SimplexHom.comp γ (coface ⟨2, Nat.lt_succ_self 2⟩) = constHom 1 z := by
    exact simplexHom_ext (fin2_cases _ rfl rfl)
  have hcirc2 : circleMap (coface ⟨2, Nat.lt_succ_self 2⟩)
      ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩ = ⟨1, Nat.lt_succ_self 1⟩ := rfl
  -- Face d_0 gives σ 1 = F_1((0, v), 0)(0) = segProd h 0 v
  have hd0 := congrFun (F.naturality (coface ⟨0, Nat.zero_lt_succ 2⟩)
    (γ, ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩)) ⟨0, Nat.zero_lt_one⟩
  have hcomp0 : SimplexHom.comp γ (coface ⟨0, Nat.zero_lt_succ 2⟩) =
      pairHom z v (Nat.zero_le v.val) := by
    exact simplexHom_ext (fin2_cases _ rfl rfl)
  have hcirc0 : circleMap (coface ⟨0, Nat.zero_lt_succ 2⟩)
      ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩ = ⟨0, Nat.zero_lt_succ 1⟩ := rfl
  dsimp only [prodSSet, deltaSimplex, SSetOn.toSSet, circleS, classifyingS] at hd1 hd2 hd0
  rw [hcomp1, hcirc1] at hd1
  rw [hcomp2, hcirc2] at hd2
  rw [hcomp0, hcirc0] at hd0
  have hσ0 : σ ⟨0, Nat.zero_lt_succ 1⟩ = (phiFun G n F).1 := by
    have hstep := segProd_step G σ (Nat.zero_lt_succ 1)
    exact hstep.symm.trans hd2.symm
  have hσ1 : σ ⟨1, Nat.lt_succ_self 1⟩ = segProd G (phiFun G n F).2 0 v.val := by
    have hstep := segProd_step G σ (Nat.lt_succ_self 1)
    exact hstep.symm.trans (hd0.symm.trans (psi_phi_edge0 G n F z v (Nat.zero_le v.val)))
  have hmul : segProd G σ 0 2 = G.mul (σ ⟨0, Nat.zero_lt_succ 1⟩) (σ ⟨1, Nat.lt_succ_self 1⟩) := by
    rw [segProd_succ G σ (Nat.zero_le 1) (Nat.lt_succ_self 1),
        segProd_step G σ (Nat.zero_lt_succ 1)]
  exact hd1.trans (hmul.trans (by rw [hσ0, hσ1]))

private theorem psi_phi_edge1 (G : Grp) (n : Nat)
    (F : (mapSSet circleS.toSSet (classifyingS G).toSSet).obj n)
    (u v : Fin (n + 1)) (huv : u.val ≤ v.val) :
    F.toFun 1 (pairHom u v huv, ⟨1, Nat.lt_succ_self 1⟩) ⟨0, Nat.zero_lt_one⟩ =
      G.mul (G.mul (G.inv (segProd G (phiFun G n F).2 0 u.val)) (phiFun G n F).1)
            (segProd G (phiFun G n F).2 0 v.val) := by
  let z : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let γ : SimplexHom 2 n := tripleHom z u v (Nat.zero_le u.val) huv
  let σ : Fin 2 → G.Carrier := F.toFun 2 (γ, ⟨2, Nat.lt_succ_self 2⟩)
  -- Face d_1 gives σ 0 * σ 1 = F_1((0, v), 1)(0)
  have hd1 := congrFun (F.naturality (coface ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩)
    (γ, ⟨2, Nat.lt_succ_self 2⟩)) ⟨0, Nat.zero_lt_one⟩
  have hcomp1 : SimplexHom.comp γ (coface ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩) =
      pairHom z v (Nat.zero_le v.val) := by
    exact simplexHom_ext (fin2_cases _ rfl rfl)
  have hcirc1 : circleMap (coface ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩)
      ⟨2, Nat.lt_succ_self 2⟩ = ⟨1, Nat.lt_succ_self 1⟩ := rfl
  -- Face d_2 gives σ 0 = F_1((0, u), 0)(0) = segProd h 0 u
  have hd2 := congrFun (F.naturality (coface ⟨2, Nat.lt_succ_self 2⟩)
    (γ, ⟨2, Nat.lt_succ_self 2⟩)) ⟨0, Nat.zero_lt_one⟩
  have hcomp2 : SimplexHom.comp γ (coface ⟨2, Nat.lt_succ_self 2⟩) =
      pairHom z u (Nat.zero_le u.val) := by
    exact simplexHom_ext (fin2_cases _ rfl rfl)
  have hcirc2 : circleMap (coface ⟨2, Nat.lt_succ_self 2⟩)
      ⟨2, Nat.lt_succ_self 2⟩ = ⟨0, Nat.zero_lt_succ 1⟩ := rfl
  -- Face d_0 gives σ 1 = F_1((u, v), 1)(0)
  have hd0 := congrFun (F.naturality (coface ⟨0, Nat.zero_lt_succ 2⟩)
    (γ, ⟨2, Nat.lt_succ_self 2⟩)) ⟨0, Nat.zero_lt_one⟩
  have hcomp0 : SimplexHom.comp γ (coface ⟨0, Nat.zero_lt_succ 2⟩) =
      pairHom u v huv := by
    exact simplexHom_ext (fin2_cases _ rfl rfl)
  have hcirc0 : circleMap (coface ⟨0, Nat.zero_lt_succ 2⟩)
      ⟨2, Nat.lt_succ_self 2⟩ = ⟨1, Nat.lt_succ_self 1⟩ := rfl
  dsimp only [prodSSet, deltaSimplex, SSetOn.toSSet, circleS, classifyingS] at hd1 hd2 hd0
  rw [hcomp1, hcirc1] at hd1
  rw [hcomp2, hcirc2] at hd2
  rw [hcomp0, hcirc0] at hd0
  have hσ0 : σ ⟨0, Nat.zero_lt_succ 1⟩ = segProd G (phiFun G n F).2 0 u.val := by
    have hstep := segProd_step G σ (Nat.zero_lt_succ 1)
    exact hstep.symm.trans (hd2.symm.trans (psi_phi_edge0 G n F z u (Nat.zero_le u.val)))
  have hσ1 : σ ⟨1, Nat.lt_succ_self 1⟩ =
      F.toFun 1 (pairHom u v huv, ⟨1, Nat.lt_succ_self 1⟩) ⟨0, Nat.zero_lt_one⟩ := by
    have hstep := segProd_step G σ (Nat.lt_succ_self 1)
    exact hstep.symm.trans hd0.symm
  have hmul : segProd G σ 0 2 = G.mul (σ ⟨0, Nat.zero_lt_succ 1⟩) (σ ⟨1, Nat.lt_succ_self 1⟩) := by
    rw [segProd_succ G σ (Nat.zero_le 1) (Nat.lt_succ_self 1),
        segProd_step G σ (Nat.zero_lt_succ 1)]
  have hd1' : F.toFun 1 (pairHom z v (Nat.zero_le v.val), ⟨1, Nat.lt_succ_self 1⟩) ⟨0, Nat.zero_lt_one⟩ =
      segProd G σ 0 2 := hd1
  have heq : G.mul (segProd G (phiFun G n F).2 0 u.val)
      (F.toFun 1 (pairHom u v huv, ⟨1, Nat.lt_succ_self 1⟩) ⟨0, Nat.zero_lt_one⟩) =
      G.mul (phiFun G n F).1 (segProd G (phiFun G n F).2 0 v.val) := by
    rw [← hσ0, ← hσ1, ← hmul, ← hd1', psi_phi_edge1_zero G n F v]
  apply grp_cancel_left G (a := segProd G (phiFun G n F).2 0 u.val)
  rw [heq, ← G.mul_assoc, ← G.mul_assoc, G.mul_inv, G.one_mul]

private theorem psi_phi (G : Grp) (n : Nat)
    (F : (mapSSet circleS.toSSet (classifyingS G).toSSet).obj n) :
    psiFun G n (phiFun G n F) = F := by
  cases F with
  | mk fFun fNat =>
    dsimp only [psiFun]
    congr 1
    funext m q j
    rcases q with ⟨α, k⟩
    let u := α.toFun ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let v := α.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have huv : u.val ≤ v.val := α.mono ⟨j.val, _⟩ ⟨j.val + 1, _⟩ (Nat.le_succ j.val)
    have hnat := congrFun (fNat (edgeHom j) (α, k)) ⟨0, Nat.zero_lt_one⟩
    have hcomp : SimplexHom.comp α (edgeHom j) = pairHom u v huv := by
      exact simplexHom_ext (fin2_cases _ rfl rfl)
    dsimp only [prodSSet, deltaSimplex, SSetOn.toSSet, circleS, classifyingS] at hnat
    rw [hcomp, circleMap_edgeHom j k] at hnat
    have hstep : segProd G (fFun m (α, k)) j.val (j.val + 1) = fFun m (α, k) j :=
      segProd_step G (fFun m (α, k)) j.isLt
    have hnat' : fFun 1 (pairHom u v huv,
        if j.val + 1 = k.val then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩)
        ⟨0, Nat.zero_lt_one⟩ = fFun m (α, k) j :=
      hnat.trans hstep
    dsimp only [psiFun, psiVal]
    by_cases hjk : j.val + 1 = k.val
    · rw [if_pos hjk]
      have harg : ((pairHom u v huv, ⟨1, Nat.lt_succ_self 1⟩) : (prodSSet (deltaSimplex n) circleS.toSSet).obj 1) =
          (pairHom u v huv, if j.val + 1 = k.val then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩) :=
        Prod.ext rfl (if_pos hjk).symm
      exact (psi_phi_edge1 G n ⟨fFun, fNat⟩ u v huv).symm.trans
        ((congrFun (congrArg (fFun 1) harg) ⟨0, Nat.zero_lt_one⟩).trans hnat')
    · rw [if_neg hjk]
      have harg : ((pairHom u v huv, ⟨0, Nat.zero_lt_succ 1⟩) : (prodSSet (deltaSimplex n) circleS.toSSet).obj 1) =
          (pairHom u v huv, if j.val + 1 = k.val then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩) :=
        Prod.ext rfl (if_neg hjk).symm
      exact (psi_phi_edge0 G n ⟨fFun, fNat⟩ u v huv).symm.trans
        ((congrFun (congrArg (fFun 1) harg) ⟨0, Nat.zero_lt_one⟩).trans hnat')

/-- Exact simplicial set isomorphism `Map(S^1, BG) ≅ G //^{ad} G`. -/
private def freeLoopIso (G : Grp) :
    SSetIso (mapSSet circleS.toSSet (classifyingS G).toSSet) (adjQuotS G).toSSet where
  toHom :=
    { toFun := fun n F => phiFun G n F
      naturality := fun {m n} f F => by
        apply Prod.ext
        · dsimp only [phiFun, mapSSet, SSetOn.toSSet, adjQuotS]
          have hconst : SimplexHom.comp f (constHom 1 ⟨0, Nat.zero_lt_succ m⟩) =
              pairHom (f.toFun ⟨0, Nat.zero_lt_succ m⟩) (f.toFun ⟨0, Nat.zero_lt_succ m⟩)
                (Nat.le_refl _) := by
            exact simplexHom_ext (fin2_cases _ rfl rfl)
          rw [hconst]
          exact psi_phi_edge1 G n F _ _ (Nat.le_refl _)
        · dsimp only [phiFun, mapSSet, SSetOn.toSSet, adjQuotS]
          have hnat := F.naturality f (SimplexHom.id n, ⟨0, Nat.zero_lt_succ n⟩)
          have hcomp : SimplexHom.comp (SimplexHom.id n) f = f := rfl
          have hcomp2 : SimplexHom.comp f (SimplexHom.id m) = f := rfl
          have hc0 : circleMap f ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ m⟩ := rfl
          dsimp only [prodSSet, deltaSimplex, SSetOn.toSSet, circleS] at hnat
          rw [hcomp, hc0] at hnat
          rw [hcomp2]; exact hnat }
  invHom :=
    { toFun := fun n p => psiFun G n p
      naturality := fun {m n} f p => by
        have hnat_phi : phiFun G m ((mapSSet circleS.toSSet (classifyingS G).toSSet).map f (psiFun G n p)) =
            (adjQuotS G).map f (phiFun G n (psiFun G n p)) := by
          apply Prod.ext
          · dsimp only [phiFun, mapSSet, SSetOn.toSSet, adjQuotS]
            have hconst : SimplexHom.comp f (constHom 1 ⟨0, Nat.zero_lt_succ m⟩) =
                pairHom (f.toFun ⟨0, Nat.zero_lt_succ m⟩) (f.toFun ⟨0, Nat.zero_lt_succ m⟩)
                  (Nat.le_refl _) :=
              simplexHom_ext (fin2_cases _ rfl rfl)
            rw [hconst]
            exact psi_phi_edge1 G n (psiFun G n p) _ _ (Nat.le_refl _)
          · dsimp only [phiFun, mapSSet, SSetOn.toSSet, adjQuotS]
            have hnat := (psiFun G n p).naturality f (SimplexHom.id n, ⟨0, Nat.zero_lt_succ n⟩)
            have hcomp : SimplexHom.comp (SimplexHom.id n) f = f := rfl
            have hcomp2 : SimplexHom.comp f (SimplexHom.id m) = f := rfl
            have hc0 : circleMap f ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ m⟩ := rfl
            dsimp only [prodSSet, deltaSimplex, SSetOn.toSSet, circleS] at hnat
            rw [hcomp, hc0] at hnat
            rw [hcomp2]; exact hnat
        have h1 : (adjQuotS G).map f p =
            phiFun G m ((mapSSet circleS.toSSet (classifyingS G).toSSet).map f (psiFun G n p)) :=
          (congrArg ((adjQuotS G).map f) (phi_psi G n p).symm).trans hnat_phi.symm
        exact (congrArg (psiFun G m) h1).trans (psi_phi G m _) }
  left_inv := fun n F => psi_phi G n F
  right_inv := fun n p => phi_psi G n p

/-! ## Section 4: 0-Simplex Bijection `Hom(S^1, BG) ≃ G`, `pi_0`, and Centralizers -/

private def homCircleBGBij (G : Grp) :
    Bij (SSetHom circleS.toSSet (classifyingS G).toSSet) G.Carrier where
  toFun := fun F => F.toFun 1 ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_one⟩
  invFun := fun x =>
    { toFun := fun m k => (psiFun G 0 (x, fun i => i.elim0)).toFun m (constHom m ⟨0, Nat.zero_lt_one⟩, k)
      naturality := fun {m1 m2} f k =>
        (psiFun G 0 (x, fun i => i.elim0)).naturality f (constHom m2 ⟨0, Nat.zero_lt_one⟩, k) }
  left_inv := fun F => by
    let F0 : (mapSSet circleS.toSSet (classifyingS G).toSSet).obj 0 :=
      { toFun := fun m p => F.toFun m p.2
        naturality := fun f p => F.naturality f p.2 }
    have hpsi : psiFun G 0 (phiFun G 0 F0) = F0 := psi_phi G 0 F0
    have hphi : phiFun G 0 F0 = (F.toFun 1 ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_one⟩, fun i => i.elim0) := by
      apply Prod.ext
      · rfl
      · funext i; exact i.elim0
    rw [hphi] at hpsi
    cases F with
    | mk fFun fNat =>
      congr 1
      funext m k
      exact congrFun (congrFun (congrArg SSetHom.toFun hpsi) m) (constHom m ⟨0, Nat.zero_lt_one⟩, k)
  right_inv := fun x => by
    dsimp only [psiFun, psiVal, constHom]
    rw [if_pos rfl, segProd_of_ge G _ (Nat.le_refl 0), grp_conj_one]

private theorem adjQuot_homotopic_iff (G : Grp)
    (p1 p2 : (adjQuotS G).toSSet.obj 0) :
    SimplicialHomotopic (adjQuotS G).toSSet p1 p2 ↔ ConjRel G p1.1 p2.1 := by
  constructor
  · rintro ⟨⟨x, h⟩, h1, h0⟩
    have hface1 := (adjQuotS_face_deg G).2.1 0 ⟨1, Nat.lt_succ_self 1⟩ (Nat.zero_lt_one) x h
    have hface0 := (adjQuotS_face_deg G).1 0 x h
    rw [hface1] at h1
    rw [hface0] at h0
    have hx1 : x = p1.1 := congrArg Prod.fst h1
    have hx2 : G.mul (G.mul (G.inv (h ⟨0, Nat.zero_lt_one⟩)) x) (h ⟨0, Nat.zero_lt_one⟩) = p2.1 :=
      congrArg Prod.fst h0
    rw [hx1] at hx2
    exact ⟨h ⟨0, Nat.zero_lt_one⟩, hx2⟩
  · rintro ⟨h, hh⟩
    refine ⟨(p1.1, fun _ => h), ?_, ?_⟩
    · rw [(adjQuotS_face_deg G).2.1 0 ⟨1, Nat.lt_succ_self 1⟩ (Nat.zero_lt_one) p1.1 (fun _ => h)]
      exact Prod.ext rfl (funext fun i => i.elim0)
    · rw [(adjQuotS_face_deg G).1 0 p1.1 (fun _ => h)]
      exact Prod.ext hh (funext fun i => i.elim0)

private theorem iso_homotopic_iff {X Y : SSet} (iso : SSetIso X Y) (u v : X.obj 0) :
    SimplicialHomotopic X u v ↔ SimplicialHomotopic Y (iso.toHom.toFun 0 u) (iso.toHom.toFun 0 v) := by
  constructor
  · rintro ⟨e, h1, h0⟩
    refine ⟨iso.toHom.toFun 1 e, ?_, ?_⟩
    · dsimp only [SSet.face] at h1 ⊢; rw [← iso.toHom.naturality, h1]
    · dsimp only [SSet.face] at h0 ⊢; rw [← iso.toHom.naturality, h0]
  · rintro ⟨e, h1, h0⟩
    refine ⟨iso.invHom.toFun 1 e, ?_, ?_⟩
    · dsimp only [SSet.face] at h1 ⊢; rw [← iso.invHom.naturality, h1, iso.left_inv]
    · dsimp only [SSet.face] at h0 ⊢; rw [← iso.invHom.naturality, h0, iso.left_inv]

private theorem part3_forgetting_basepoint (G : Grp) :
    let LBG := mapSSet circleS.toSSet (classifyingS G).toSSet
    let ev0 : LBG.obj 0 → G.Carrier := fun F =>
      F.toFun 1 (SimplexHom.id 0 |> fun _ =>
        { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
          mono := fun _ _ _ => Nat.le_refl 0 },
        ⟨1, Nat.lt_succ_self 1⟩) ⟨0, Nat.zero_lt_one⟩
    (∀ F1 F2 : LBG.obj 0,
      SimplicialHomotopic LBG F1 F2 ↔ ConjRel G (ev0 F1) (ev0 F2)) ∧
    Nonempty (Bij (Quot (SimplicialHomotopic LBG)) (Quot (ConjRel G))) ∧
    (∀ F : LBG.obj 0,
      Nonempty (Bij
        { H : LBG.obj 1 //
          LBG.face ⟨1, Nat.lt_succ_self 1⟩ H = F ∧
          LBG.face ⟨0, Nat.zero_lt_succ 1⟩ H = F }
        { h : G.Carrier // G.mul (G.mul (G.inv h) (ev0 F)) h = ev0 F })) := by
  intro LBG ev0
  have hiff : ∀ F1 F2 : LBG.obj 0,
      SimplicialHomotopic LBG F1 F2 ↔ ConjRel G (ev0 F1) (ev0 F2) := fun F1 F2 =>
    (iso_homotopic_iff (freeLoopIso G) F1 F2).trans
      (adjQuot_homotopic_iff G (phiFun G 0 F1) (phiFun G 0 F2))
  refine ⟨hiff, ?_, ?_⟩
  · refine ⟨{
      toFun := Quot.lift (fun F => Quot.mk (ConjRel G) (ev0 F))
        (fun F1 F2 h => Quot.sound ((hiff F1 F2).mp h))
      invFun := Quot.lift (fun x => Quot.mk (SimplicialHomotopic LBG) (psiFun G 0 (x, fun i => i.elim0)))
        (fun x1 x2 h => Quot.sound ((hiff _ _).mpr (by
          have h1 : ev0 (psiFun G 0 (x1, fun i => i.elim0)) = x1 :=
            congrArg Prod.fst (phi_psi G 0 (x1, fun i => i.elim0))
          have h2 : ev0 (psiFun G 0 (x2, fun i => i.elim0)) = x2 :=
            congrArg Prod.fst (phi_psi G 0 (x2, fun i => i.elim0))
          rw [h1, h2]; exact h)))
      left_inv := fun q => by
        induction q using Quot.ind with | _ F =>
        have hp : (ev0 F, fun i : Fin 0 => i.elim0) = phiFun G 0 F :=
          Prod.ext rfl (funext fun i => i.elim0)
        dsimp only
        rw [hp, psi_phi]
      right_inv := fun q => by
        induction q using Quot.ind with | _ x =>
        dsimp only
        have h1 : ev0 (psiFun G 0 (x, fun i => i.elim0)) = x :=
          congrArg Prod.fst (phi_psi G 0 (x, fun i => i.elim0))
        rw [h1] }⟩
  · intro F
    let iso := freeLoopIso G
    refine ⟨{
      toFun := fun ⟨H, h1, h0⟩ =>
        ⟨(phiFun G 1 H).2 ⟨0, Nat.zero_lt_one⟩, by
          have hf1 := iso.toHom.naturality (coface ⟨1, Nat.lt_succ_self 1⟩) H
          have hf0 := iso.toHom.naturality (coface ⟨0, Nat.zero_lt_succ 1⟩) H
          dsimp only [SSet.face, LBG] at h1 h0
          rw [h1] at hf1
          rw [h0] at hf0
          have hface1 := (adjQuotS_face_deg G).2.1 0 ⟨1, Nat.lt_succ_self 1⟩ Nat.zero_lt_one
            (phiFun G 1 H).1 (phiFun G 1 H).2
          have hface0 := (adjQuotS_face_deg G).1 0 (phiFun G 1 H).1 (phiFun G 1 H).2
          dsimp only [SSet.face] at hface1 hface0
          dsimp only [iso, freeLoopIso] at hf1 hf0
          rw [hface1] at hf1
          rw [hface0] at hf0
          have hx1 : (phiFun G 1 H).1 = ev0 F := (congrArg Prod.fst hf1).symm
          have hx0 : G.mul (G.mul (G.inv ((phiFun G 1 H).2 ⟨0, Nat.zero_lt_one⟩)) (phiFun G 1 H).1)
              ((phiFun G 1 H).2 ⟨0, Nat.zero_lt_one⟩) = ev0 F := (congrArg Prod.fst hf0).symm
          rw [hx1] at hx0
          exact hx0⟩
      invFun := fun ⟨h, hh⟩ =>
        ⟨psiFun G 1 (ev0 F, fun _ => h), by
          have hnat1 := iso.invHom.naturality (coface ⟨1, Nat.lt_succ_self 1⟩) (ev0 F, fun _ => h)
          have hface1 := (adjQuotS_face_deg G).2.1 0 ⟨1, Nat.lt_succ_self 1⟩ Nat.zero_lt_one
            (ev0 F) (fun _ => h)
          dsimp only [SSet.face, LBG, iso, freeLoopIso] at hnat1 hface1 ⊢
          rw [← hnat1, hface1]
          have hp : (ev0 F, (classifyingS G).toSSet.map (coface ⟨1, Nat.lt_succ_self 1⟩) (fun _ => h)) =
              phiFun G 0 F := Prod.ext rfl (funext fun i => i.elim0)
          rw [hp]
          exact psi_phi G 0 F, by
          have hnat0 := iso.invHom.naturality (coface ⟨0, Nat.zero_lt_succ 1⟩) (ev0 F, fun _ => h)
          have hface0 := (adjQuotS_face_deg G).1 0 (ev0 F) (fun _ => h)
          dsimp only [SSet.face, LBG, iso, freeLoopIso] at hnat0 hface0 ⊢
          rw [← hnat0, hface0]
          have hp : (G.mul (G.mul (G.inv h) (ev0 F)) h,
              (classifyingS G).toSSet.map (coface ⟨0, Nat.zero_lt_succ 1⟩) (fun _ => h)) =
              phiFun G 0 F := Prod.ext hh (funext fun i => i.elim0)
          rw [hp]
          exact psi_phi G 0 F⟩
      left_inv := fun ⟨H, h1, _⟩ => by
        apply Subtype.ext
        dsimp only
        have hf1 := iso.toHom.naturality (coface ⟨1, Nat.lt_succ_self 1⟩) H
        dsimp only [SSet.face, LBG] at h1
        rw [h1] at hf1
        have hface1 := (adjQuotS_face_deg G).2.1 0 ⟨1, Nat.lt_succ_self 1⟩ Nat.zero_lt_one
          (phiFun G 1 H).1 (phiFun G 1 H).2
        dsimp only [SSet.face] at hface1
        dsimp only [iso, freeLoopIso] at hf1
        rw [hface1] at hf1
        have hx1 : ev0 F = (phiFun G 1 H).1 := congrArg Prod.fst hf1
        have hp : (ev0 F, fun _ : Fin 1 => (phiFun G 1 H).2 ⟨0, Nat.zero_lt_one⟩) = phiFun G 1 H := by
          apply Prod.ext
          · exact hx1
          · funext i
            have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
            rw [hi]
        rw [hp]
        exact psi_phi G 1 H
      right_inv := fun ⟨h, hh⟩ => by
        apply Subtype.ext
        dsimp only
        have hp := phi_psi G 1 (ev0 F, fun _ => h)
        exact congrFun (congrArg Prod.snd hp) ⟨0, Nat.zero_lt_one⟩ }⟩

/-! ## Section 5: Concrete Non-Abelian Witness `G = S_3` -/

/-- Multiplication table of `S_3` on `Fin 6`:
`0 = e`, `1 = (01)`, `2 = (12)`, `3 = (02)`, `4 = (012)`, `5 = (021)`. -/
private def s3Mul (a b : Fin 6) : Fin 6 :=
  match a.val, b.val with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => ⟨0, by omega⟩
  | 1, 2 => ⟨4, by omega⟩
  | 1, 3 => ⟨5, by omega⟩
  | 1, 4 => ⟨2, by omega⟩
  | 1, 5 => ⟨3, by omega⟩
  | 2, 1 => ⟨5, by omega⟩
  | 2, 2 => ⟨0, by omega⟩
  | 2, 3 => ⟨4, by omega⟩
  | 2, 4 => ⟨3, by omega⟩
  | 2, 5 => ⟨1, by omega⟩
  | 3, 1 => ⟨4, by omega⟩
  | 3, 2 => ⟨5, by omega⟩
  | 3, 3 => ⟨0, by omega⟩
  | 3, 4 => ⟨1, by omega⟩
  | 3, 5 => ⟨2, by omega⟩
  | 4, 1 => ⟨3, by omega⟩
  | 4, 2 => ⟨1, by omega⟩
  | 4, 3 => ⟨2, by omega⟩
  | 4, 4 => ⟨5, by omega⟩
  | 4, 5 => ⟨0, by omega⟩
  | 5, 1 => ⟨2, by omega⟩
  | 5, 2 => ⟨3, by omega⟩
  | 5, 3 => ⟨1, by omega⟩
  | 5, 4 => ⟨0, by omega⟩
  | 5, 5 => ⟨4, by omega⟩
  | _, _ => ⟨0, by omega⟩

private def s3Inv (a : Fin 6) : Fin 6 :=
  match a.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨2, by omega⟩
  | 3 => ⟨3, by omega⟩
  | 4 => ⟨5, by omega⟩
  | 5 => ⟨4, by omega⟩
  | _ => ⟨0, by omega⟩

private def s3Grp : Grp where
  Carrier := Fin 6
  one := ⟨0, by omega⟩
  mul := s3Mul
  inv := s3Inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

private def s3Class (a : Fin 6) : Fin 3 :=
  match a.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨1, by omega⟩
  | 3 => ⟨1, by omega⟩
  | 4 => ⟨2, by omega⟩
  | 5 => ⟨2, by omega⟩
  | _ => ⟨0, by omega⟩

private def s3Rep (c : Fin 3) : Fin 6 :=
  match c.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨4, by omega⟩
  | _ => ⟨0, by omega⟩

private theorem s3_conj_iff (a b : Fin 6) :
    ConjRel s3Grp a b ↔ s3Class a = s3Class b := by
  constructor
  · rintro ⟨h, hh⟩
    change s3Mul (s3Mul (s3Inv h) a) h = b at hh
    have hdec : ∀ x y z : Fin 6, s3Mul (s3Mul (s3Inv z) x) z = y → s3Class x = s3Class y := by decide
    exact hdec a b h hh
  · intro heq
    have hdec : ∀ x y : Fin 6, s3Class x = s3Class y →
        ∃ h : Fin 6, s3Mul (s3Mul (s3Inv h) x) h = y := by decide
    exact hdec a b heq

private theorem part4_s3_witness :
    ∃ S3 : Grp,
      let LBS3 := mapSSet circleS.toSSet (classifyingS S3).toSSet
      Nonempty (Bij S3.Carrier (Fin 6)) ∧
      Nonempty (Bij (LBS3.obj 0) (Fin 6)) ∧
      (∃ F1 F2 : LBS3.obj 0, F1 ≠ F2 ∧ SimplicialHomotopic LBS3 F1 F2) ∧
      Nonempty (Bij (Quot (SimplicialHomotopic LBS3)) (Fin 3)) := by
  refine ⟨s3Grp, ?_, ?_, ?_, ?_⟩
  · exact ⟨{ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }⟩
  · refine ⟨{
      toFun := fun F => (phiFun s3Grp 0 F).1
      invFun := fun x => psiFun s3Grp 0 (x, fun i => i.elim0)
      left_inv := fun F => by
        have hp : ((phiFun s3Grp 0 F).1, fun i : Fin 0 => i.elim0) = phiFun s3Grp 0 F :=
          Prod.ext rfl (funext fun i => i.elim0)
        rw [hp, psi_phi]
      right_inv := fun x => congrArg Prod.fst (phi_psi s3Grp 0 (x, fun i => i.elim0)) }⟩
  · let F1 := psiFun s3Grp 0 (⟨1, by omega⟩, fun i => i.elim0)
    let F2 := psiFun s3Grp 0 (⟨2, by omega⟩, fun i => i.elim0)
    refine ⟨F1, F2, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun F => (phiFun s3Grp 0 F).1) h
      rw [congrArg Prod.fst (phi_psi s3Grp 0 (⟨1, by omega⟩, fun i => i.elim0)),
          congrArg Prod.fst (phi_psi s3Grp 0 (⟨2, by omega⟩, fun i => i.elim0))] at h1
      exact nomatch h1
    · rw [(part3_forgetting_basepoint s3Grp).1 F1 F2]
      have he1 : (phiFun s3Grp 0 F1).1 = ⟨1, by omega⟩ :=
        congrArg Prod.fst (phi_psi s3Grp 0 (⟨1, by omega⟩, fun i => i.elim0))
      have he2 : (phiFun s3Grp 0 F2).1 = ⟨2, by omega⟩ :=
        congrArg Prod.fst (phi_psi s3Grp 0 (⟨2, by omega⟩, fun i => i.elim0))
      change ConjRel s3Grp (phiFun s3Grp 0 F1).1 (phiFun s3Grp 0 F2).1
      rw [he1, he2, s3_conj_iff]
      rfl
  · rcases (part3_forgetting_basepoint s3Grp).2.1 with ⟨b1⟩
    let b2 : Bij (Quot (ConjRel s3Grp)) (Fin 3) :=
      { toFun := Quot.lift s3Class (fun a b h => (s3_conj_iff a b).mp h)
        invFun := fun c => Quot.mk (ConjRel s3Grp) (s3Rep c)
        left_inv := fun q => by
          induction q using Quot.ind with | _ a =>
          have hdec : ∀ x : Fin 6, s3Class (s3Rep (s3Class x)) = s3Class x := by decide
          exact Quot.sound ((s3_conj_iff (s3Rep (s3Class a)) a).mpr (hdec a))
        right_inv := fun c => by revert c; decide }
    exact ⟨{
      toFun := fun q => b2.toFun (b1.toFun q)
      invFun := fun c => b1.invFun (b2.invFun c)
      left_inv := fun q => by rw [b2.left_inv, b1.left_inv]
      right_inv := fun c => by rw [b1.right_inv, b2.right_inv] }⟩

end OMA.P_mo_168584

theorem OMA.solution : type_of% @OMA.S_mo_168584.main :=
  ⟨OMA.P_mo_168584.circleS,
   OMA.P_mo_168584.classifyingS,
   OMA.P_mo_168584.adjQuotS,
   ⟨fun _ _ => rfl,
    OMA.P_mo_168584.circleS_face0_tau,
    OMA.P_mo_168584.circleS_face1_tau,
    fun _ _ _ _ _ _ => rfl,
    OMA.P_mo_168584.classifyingS_face_formulas,
    OMA.P_mo_168584.classifyingS_deg_formula,
    fun G => ⟨OMA.P_mo_168584.homCircleBGBij G, fun _ => rfl⟩⟩,
   fun G =>
     ⟨(OMA.P_mo_168584.adjQuotS_face_deg G).1,
      (OMA.P_mo_168584.adjQuotS_face_deg G).2.1,
      (OMA.P_mo_168584.adjQuotS_face_deg G).2.2,
      ⟨OMA.P_mo_168584.freeLoopIso G⟩⟩,
   OMA.P_mo_168584.part3_forgetting_basepoint,
   OMA.P_mo_168584.part4_s3_witness⟩
