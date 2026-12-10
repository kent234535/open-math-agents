import OMAStatements.S_mo_463592

namespace OMA.P_mo_463592

open OMA.S_mo_463592

private lemma pair2_zero_left (u : Vec2) : pair2 (0, 0) u = 0 := by
  unfold pair2; dsimp only; omega

private lemma pair2_add_left (x y u : Vec2) :
    pair2 (add2 x y) u = pair2 x u + pair2 y u := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  rcases u with ⟨u1, u2⟩
  unfold pair2 add2
  dsimp only
  rw [Int.add_mul, Int.add_mul]
  omega

private lemma pair2_neg_left (x u : Vec2) :
    pair2 (-x.1, -x.2) u = -pair2 x u := by
  rcases x with ⟨x1, x2⟩
  rcases u with ⟨u1, u2⟩
  unfold pair2
  dsimp only
  rw [Int.neg_mul, Int.neg_mul]
  omega

private lemma sub2_eq_add_neg (x y : Vec2) :
    sub2 x y = add2 x (-y.1, -y.2) := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  unfold sub2 add2
  dsimp only
  apply Prod.ext <;> omega

private lemma pair2_ray0 (v : Vec2) : pair2 v (p2Ray (0 : Fin 3)) = v.1 := by
  unfold pair2 p2Ray; dsimp only; omega

private lemma pair2_ray1 (v : Vec2) : pair2 v (p2Ray (1 : Fin 3)) = v.2 := by
  unfold pair2 p2Ray; dsimp only; omega

private lemma pair2_ray2 (v : Vec2) : pair2 v (p2Ray (2 : Fin 3)) = -v.1 - v.2 := by
  unfold pair2 p2Ray; dsimp only; omega

private lemma omegaFilt_valid :
    IsDecreasingSubgroupFilt (0, 0) add2 (fun x => (-x.1, -x.2)) omegaFilt := by
  intro r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold omegaFilt
    split
    · trivial
    · split
      · exact pair2_zero_left (p2Ray r)
      · rfl
  · intro i x y hx hy
    unfold omegaFilt at hx hy ⊢
    split at hx
    · rename_i h1; simp [h1]
    · rename_i h1
      split at hx
      · rename_i h2
        simp [h2] at hy ⊢
        rw [pair2_add_left, hx, hy]
        omega
      · rename_i h2
        simp [h1, h2] at hy ⊢
        rw [hx, hy]
        rfl
  · intro i x hx
    unfold omegaFilt at hx ⊢
    split at hx
    · rename_i h1; simp [h1]
    · rename_i h1
      split at hx
      · rename_i h2
        simp [h2]
        rw [pair2_neg_left, hx]
        omega
      · rename_i h2
        simp [h1, h2]
        rw [hx]
        simp
  · intro i j hij x hx
    unfold omegaFilt at hx ⊢
    by_cases hi1 : i ≤ -1
    · simp [hi1]
    · by_cases hi0 : i = 0
      · simp [hi0]
        by_cases hj1 : j ≤ -1
        · omega
        · by_cases hj0 : j = 0
          · simp [hj0] at hx; exact hx
          · simp [hj1, hj0] at hx; rw [hx]; exact pair2_zero_left (p2Ray r)
      · have hj1 : ¬ j ≤ -1 := by omega
        have hj0 : ¬ j = 0 := by omega
        simp [hi1, hi0]
        simp [hj1, hj0] at hx
        exact hx

private lemma omega_ray_zero_mem (r : Fin 3) (chi : Vec2) :
    raySpace omegaFilt r chi (0, 0) :=
  (omegaFilt_valid r).1 (pair2 chi (p2Ray r))

private lemma omega_cone_zero_mem (k : Fin 3) (chi : Vec2) :
    coneSpace omegaFilt k chi (0, 0) := by
  match k with
  | ⟨0, _⟩ => exact ⟨omega_ray_zero_mem 0 chi, omega_ray_zero_mem 1 chi⟩
  | ⟨1, _⟩ => exact ⟨omega_ray_zero_mem 1 chi, omega_ray_zero_mem 2 chi⟩
  | ⟨2, _⟩ => exact ⟨omega_ray_zero_mem 2 chi, omega_ray_zero_mem 0 chi⟩

private lemma omega_ray_neg {r : Fin 3} {chi v : Vec2}
    (hv : raySpace omegaFilt r chi v) : raySpace omegaFilt r chi (-v.1, -v.2) :=
  (omegaFilt_valid r).2.2.1 (pair2 chi (p2Ray r)) v hv

private lemma omega_ray_pos_eq_zero {r : Fin 3} {chi v : Vec2}
    (hp : pair2 chi (p2Ray r) ≥ 1) (hv : raySpace omegaFilt r chi v) : v = (0, 0) := by
  unfold raySpace omegaFilt at hv
  have h1 : ¬ pair2 chi (p2Ray r) ≤ -1 := by omega
  have h2 : ¬ pair2 chi (p2Ray r) = 0 := by omega
  simp [h1, h2] at hv
  exact hv

private lemma omega_ray_neg_any {r : Fin 3} {chi v : Vec2}
    (hp : pair2 chi (p2Ray r) ≤ -1) : raySpace omegaFilt r chi v := by
  unfold raySpace omegaFilt
  simp [hp]

private lemma structFilt_valid :
    IsDecreasingSubgroupFilt (0 : Int) (· + ·) (- ·) structFilt := by
  intro r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold structFilt
    split
    · trivial
    · rfl
  · intro i x y hx hy
    unfold structFilt at hx hy ⊢
    split at hx
    · rename_i h1; simp [h1]
    · rename_i h1; simp [h1] at hy ⊢; omega
  · intro i x hx
    unfold structFilt at hx ⊢
    split at hx
    · rename_i h1; simp [h1]
    · rename_i h1; simp [h1]; omega
  · intro i j hij x hx
    unfold structFilt at hx ⊢
    by_cases hi : i ≤ 0
    · simp [hi]
    · have hj : ¬ j ≤ 0 := by omega
      simp [hi]; simp [hj] at hx; exact hx

private lemma canonFilt_valid :
    IsDecreasingSubgroupFilt (0 : Int) (· + ·) (- ·) canonFilt := by
  intro r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold canonFilt
    split
    · trivial
    · rfl
  · intro i x y hx hy
    unfold canonFilt at hx hy ⊢
    split at hx
    · rename_i h1; simp [h1]
    · rename_i h1; simp [h1] at hy ⊢; omega
  · intro i x hx
    unfold canonFilt at hx ⊢
    split at hx
    · rename_i h1; simp [h1]
    · rename_i h1; simp [h1]; omega
  · intro i j hij x hx
    unfold canonFilt at hx ⊢
    by_cases hi : i ≤ -1
    · simp [hi]
    · have hj : ¬ j ≤ -1 := by omega
      simp [hi]; simp [hj] at hx; exact hx

end OMA.P_mo_463592

open OMA.S_mo_463592 OMA.P_mo_463592 in
theorem OMA.solution : type_of% @OMA.S_mo_463592.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: general Klyachko Cech cochain complex on P^2
    intro F hF chi c hc
    rcases c with ⟨x0, x1, x2⟩
    rcases hc with ⟨⟨h00, h01⟩, ⟨h11, h12⟩, ⟨h22, h20⟩⟩
    constructor
    · refine ⟨?_, ?_, ?_⟩
      · unfold d0; dsimp only; rw [sub2_eq_add_neg]
        exact (hF (1 : Fin 3)).2.1 _ _ _ h11 ((hF (1 : Fin 3)).2.2.1 _ _ h01)
      · unfold d0; dsimp only; rw [sub2_eq_add_neg]
        exact (hF (2 : Fin 3)).2.1 _ _ _ h22 ((hF (2 : Fin 3)).2.2.1 _ _ h12)
      · unfold d0; dsimp only; rw [sub2_eq_add_neg]
        exact (hF (0 : Fin 3)).2.1 _ _ _ h00 ((hF (0 : Fin 3)).2.2.1 _ _ h20)
    · rcases x0 with ⟨a0, b0⟩
      rcases x1 with ⟨a1, b1⟩
      rcases x2 with ⟨a2, b2⟩
      unfold d1 d0 add2 sub2
      dsimp only
      apply Prod.ext <;> omega
  · -- Part 2: complete cohomology of Omega_{P^2}
    have hcone0 : ∀ (k : Fin 3) (v : Vec2), coneSpace omegaFilt k (0, 0) v → v = (0, 0) := by
      intro k v hv
      rcases v with ⟨vx, vy⟩
      match k with
      | ⟨0, _⟩ =>
        rcases hv with ⟨h0, h1⟩
        unfold raySpace omegaFilt at h0 h1
        rw [pair2_zero_left] at h0 h1
        simp [pair2_ray0, pair2_ray1] at h0 h1
        apply Prod.ext <;> omega
      | ⟨1, _⟩ =>
        rcases hv with ⟨h1, h2⟩
        unfold raySpace omegaFilt at h1 h2
        rw [pair2_zero_left] at h1 h2
        simp [pair2_ray1, pair2_ray2] at h1 h2
        apply Prod.ext <;> omega
      | ⟨2, _⟩ =>
        rcases hv with ⟨h2, h0⟩
        unfold raySpace omegaFilt at h2 h0
        rw [pair2_zero_left] at h2 h0
        simp [pair2_ray2, pair2_ray0] at h2 h0
        apply Prod.ext <;> omega
    refine ⟨omegaFilt_valid, hcone0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- H^2(Omega, (0, 0)) = 0
      intro w
      rcases w with ⟨wx, wy⟩
      refine ⟨((wx, 0), (0, 0), (0, wy)), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · unfold raySpace omegaFilt; rw [pair2_zero_left]; simp [pair2_ray1]
        · unfold raySpace omegaFilt; rw [pair2_zero_left]; simp
        · unfold raySpace omegaFilt; rw [pair2_zero_left]; simp [pair2_ray0]
      · unfold d1 add2; apply Prod.ext <;> (dsimp only; omega)
    · -- omegaH1Gen t in ker(d^1) cap C^1(Omega, (0, 0))
      intro t
      constructor
      · refine ⟨?_, ?_, ?_⟩
        · unfold raySpace omegaFilt omegaH1Gen; rw [pair2_zero_left]; simp [pair2_ray1]
        · unfold raySpace omegaFilt omegaH1Gen; rw [pair2_zero_left]; simp; rw [pair2_ray2]; dsimp only; omega
        · unfold raySpace omegaFilt omegaH1Gen; rw [pair2_zero_left]; simp [pair2_ray0]
      · unfold d1 add2 omegaH1Gen; dsimp only; apply Prod.ext <;> omega
    · -- Every element of ker(d^1) cap C^1(Omega, (0, 0)) is omegaH1Gen t
      intro y hy hd1
      rcases y with ⟨⟨y1x, y1y⟩, ⟨y2x, y2y⟩, ⟨y0x, y0y⟩⟩
      rcases hy with ⟨h1, h2, h0⟩
      unfold raySpace omegaFilt at h1 h2 h0
      rw [pair2_zero_left] at h1 h2 h0
      simp [pair2_ray1, pair2_ray2, pair2_ray0] at h1 h2 h0
      unfold d1 add2 at hd1
      dsimp only at hd1
      have hx : y1x + y2x + y0x = 0 := congrArg Prod.fst hd1
      have hy' : y1y + y2y + y0y = 0 := congrArg Prod.snd hd1
      refine ⟨y2x, ?_⟩
      unfold omegaH1Gen
      apply Prod.ext
      · apply Prod.ext <;> (dsimp only; omega)
      · apply Prod.ext
        · apply Prod.ext
          · rfl
          · dsimp only; omega
        · apply Prod.ext <;> (dsimp only; omega)
    · -- Injectivity of omegaH1Gen
      intro t1 t2 h
      have h1 : (omegaH1Gen t1).2.1.1 = (omegaH1Gen t2).2.1.1 :=
        congrArg (fun z => z.2.1.1) h
      unfold omegaH1Gen at h1
      exact h1
    · -- omegaH1Gen 1 not in im d^0 (so H^1(Omega, (0, 0)) != 0)
      rintro ⟨⟨x0, x1, x2⟩, ⟨hx0, hx1, hx2⟩, hd⟩
      have h0 := hcone0 (0 : Fin 3) x0 hx0
      have h1 := hcone0 (1 : Fin 3) x1 hx1
      have h2 := hcone0 (2 : Fin 3) x2 hx2
      rw [h0, h1, h2] at hd
      have hfst : (d0 sub2 ((0, 0), (0, 0), (0, 0))).2.1.1 = (omegaH1Gen 1).2.1.1 :=
        congrArg (fun z => z.2.1.1) hd
      unfold d0 sub2 omegaH1Gen at hfst
      dsimp only at hfst
      omega
    · -- Exactness at all nonzero characters chi != (0, 0)
      intro chi hchi
      rcases chi with ⟨a, b⟩
      have hne : a ≠ 0 ∨ b ≠ 0 := by
        by_cases ha : a = 0
        · right; intro hb; apply hchi; rw [ha, hb]
        · left; exact ha
      have hpos : pair2 (a, b) (p2Ray (0 : Fin 3)) ≥ 1 ∨
                  pair2 (a, b) (p2Ray (1 : Fin 3)) ≥ 1 ∨
                  pair2 (a, b) (p2Ray (2 : Fin 3)) ≥ 1 := by
        rw [pair2_ray0, pair2_ray1, pair2_ray2]
        dsimp only
        omega
      have hneg : pair2 (a, b) (p2Ray (0 : Fin 3)) ≤ -1 ∨
                  pair2 (a, b) (p2Ray (1 : Fin 3)) ≤ -1 ∨
                  pair2 (a, b) (p2Ray (2 : Fin 3)) ≤ -1 := by
        rw [pair2_ray0, pair2_ray1, pair2_ray2]
        dsimp only
        omega
      refine ⟨?_, ?_, ?_⟩
      · -- H^0 = 0 (d^0 injective on C^0)
        intro c hc hd
        rcases c with ⟨x0, x1, x2⟩
        rcases hc with ⟨⟨h00, h01⟩, ⟨h11, h12⟩, ⟨h22, h20⟩⟩
        unfold d0 sub2 at hd
        dsimp only at hd
        have heq1 : x1 = x0 := by
          have h := congrArg Prod.fst hd
          apply Prod.ext
          · have := congrArg Prod.fst h; dsimp only at this; omega
          · have := congrArg Prod.snd h; dsimp only at this; omega
        have heq2 : x2 = x1 := by
          have h := congrArg (fun z => z.2.1) hd
          apply Prod.ext
          · have := congrArg Prod.fst h; dsimp only at this; omega
          · have := congrArg Prod.snd h; dsimp only at this; omega
        have hx0z : x0 = (0, 0) := by
          rcases hpos with hp0 | hp1 | hp2
          · exact omega_ray_pos_eq_zero hp0 h00
          · exact omega_ray_pos_eq_zero hp1 h01
          · rw [heq1] at h12
            exact omega_ray_pos_eq_zero hp2 h12
        rw [heq2, heq1, hx0z]
      · -- H^1 = 0 (ker d^1 cap C^1 subset im d^0)
        intro y hy hd1
        rcases y with ⟨y1, y2, y0⟩
        rcases hy with ⟨hy1, hy2, hy0⟩
        rcases hpos with hp0 | hp1 | hp2
        · have hy0z : y0 = (0, 0) := omega_ray_pos_eq_zero hp0 hy0
          have hy2eq : y2 = (-y1.1, -y1.2) := by
            rw [hy0z] at hd1
            unfold d1 add2 at hd1
            dsimp only at hd1
            apply Prod.ext
            · have := congrArg Prod.fst hd1; dsimp only at this; omega
            · have := congrArg Prod.snd hd1; dsimp only at this; omega
          have hy1_r2 : raySpace omegaFilt (2 : Fin 3) (a, b) y1 := by
            have h := omega_ray_neg hy2
            rw [hy2eq] at h
            dsimp only at h
            have hinv : (- -y1.1, - -y1.2) = y1 := by apply Prod.ext <;> (dsimp only; omega)
            rw [hinv] at h
            exact h
          refine ⟨((0, 0), y1, (0, 0)), ?_, ?_⟩
          · exact ⟨omega_cone_zero_mem 0 (a, b), ⟨hy1, hy1_r2⟩, omega_cone_zero_mem 2 (a, b)⟩
          · unfold d0 sub2
            dsimp only
            rw [hy2eq, hy0z]
            apply Prod.ext
            · apply Prod.ext <;> (dsimp only; omega)
            · apply Prod.ext
              · apply Prod.ext <;> (dsimp only; omega)
              · apply Prod.ext <;> (dsimp only; omega)
        · have hy1z : y1 = (0, 0) := omega_ray_pos_eq_zero hp1 hy1
          have hy0eq : y0 = (-y2.1, -y2.2) := by
            rw [hy1z] at hd1
            unfold d1 add2 at hd1
            dsimp only at hd1
            apply Prod.ext
            · have := congrArg Prod.fst hd1; dsimp only at this; omega
            · have := congrArg Prod.snd hd1; dsimp only at this; omega
          have hy2_r0 : raySpace omegaFilt (0 : Fin 3) (a, b) y2 := by
            have h := omega_ray_neg hy0
            rw [hy0eq] at h
            dsimp only at h
            have hinv : (- -y2.1, - -y2.2) = y2 := by apply Prod.ext <;> (dsimp only; omega)
            rw [hinv] at h
            exact h
          refine ⟨((0, 0), (0, 0), y2), ?_, ?_⟩
          · exact ⟨omega_cone_zero_mem 0 (a, b), omega_cone_zero_mem 1 (a, b), ⟨hy2, hy2_r0⟩⟩
          · unfold d0 sub2
            dsimp only
            rw [hy1z, hy0eq]
            apply Prod.ext
            · apply Prod.ext <;> (dsimp only; omega)
            · apply Prod.ext
              · apply Prod.ext <;> (dsimp only; omega)
              · apply Prod.ext <;> (dsimp only; omega)
        · have hy2z : y2 = (0, 0) := omega_ray_pos_eq_zero hp2 hy2
          have hy1eq : y1 = (-y0.1, -y0.2) := by
            rw [hy2z] at hd1
            unfold d1 add2 at hd1
            dsimp only at hd1
            apply Prod.ext
            · have := congrArg Prod.fst hd1; dsimp only at this; omega
            · have := congrArg Prod.snd hd1; dsimp only at this; omega
          have hy0_r1 : raySpace omegaFilt (1 : Fin 3) (a, b) y0 := by
            have h := omega_ray_neg hy1
            rw [hy1eq] at h
            dsimp only at h
            have hinv : (- -y0.1, - -y0.2) = y0 := by apply Prod.ext <;> (dsimp only; omega)
            rw [hinv] at h
            exact h
          refine ⟨(y0, (0, 0), (0, 0)), ?_, ?_⟩
          · exact ⟨⟨hy0, hy0_r1⟩, omega_cone_zero_mem 1 (a, b), omega_cone_zero_mem 2 (a, b)⟩
          · unfold d0 sub2
            dsimp only
            rw [hy1eq, hy2z]
            apply Prod.ext
            · apply Prod.ext <;> (dsimp only; omega)
            · apply Prod.ext
              · apply Prod.ext <;> (dsimp only; omega)
              · apply Prod.ext <;> (dsimp only; omega)
      · -- H^2 = 0 (d^1 surjective onto Z^2)
        intro w
        rcases hneg with hn0 | hn1 | hn2
        · refine ⟨((0, 0), (0, 0), w), ?_, ?_⟩
          · exact ⟨omega_ray_zero_mem 1 (a, b), omega_ray_zero_mem 2 (a, b),
                   omega_ray_neg_any hn0⟩
          · unfold d1 add2; apply Prod.ext <;> (dsimp only; omega)
        · refine ⟨(w, (0, 0), (0, 0)), ?_, ?_⟩
          · exact ⟨omega_ray_neg_any hn1, omega_ray_zero_mem 2 (a, b),
                   omega_ray_zero_mem 0 (a, b)⟩
          · unfold d1 add2; apply Prod.ext <;> (dsimp only; omega)
        · refine ⟨((0, 0), w, (0, 0)), ?_, ?_⟩
          · exact ⟨omega_ray_zero_mem 1 (a, b), omega_ray_neg_any hn2,
                   omega_ray_zero_mem 0 (a, b)⟩
          · unfold d1 add2; apply Prod.ext <;> (dsimp only; omega)
  · -- Part 3: non-degeneracy witnesses O_{P^2} (H^0 != 0) and O_{P^2}(-3) (H^2 != 0)
    have hstruct_c0 : ∀ c : Int × Int × Int, inC0 structFilt (0, 0) c := by
      intro c
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        (unfold raySpace structFilt; rw [pair2_zero_left]; simp)
    have hstruct_c1 : ∀ y : Int × Int × Int, inC1 structFilt (0, 0) y := by
      intro y
      refine ⟨?_, ?_, ?_⟩ <;>
        (unfold raySpace structFilt; rw [pair2_zero_left]; simp)
    have hcanon_c1 : ∀ y : Int × Int × Int, inC1 canonFilt (0, 0) y → y = (0, 0, 0) := by
      intro y hy
      rcases y with ⟨y1, y2, y0⟩
      rcases hy with ⟨h1, h2, h0⟩
      unfold raySpace canonFilt at h1 h2 h0
      rw [pair2_zero_left] at h1 h2 h0
      simp at h1 h2 h0
      rw [h1, h2, h0]
    refine ⟨structFilt_valid, hstruct_c0 (1, 1, 1), ?_, ?_, ?_, canonFilt_valid, ?_, hcanon_c1, ?_⟩
    · unfold d0; decide
    · intro y _ hd1
      rcases y with ⟨y1, y2, y0⟩
      unfold d1 at hd1; dsimp only at hd1
      refine ⟨(0, y1, -y0), hstruct_c0 (0, y1, -y0), ?_⟩
      unfold d0; dsimp only
      apply Prod.ext
      · dsimp only; omega
      · apply Prod.ext <;> (dsimp only; omega)
    · intro w
      refine ⟨(w, 0, 0), hstruct_c1 (w, 0, 0), ?_⟩
      unfold d1; dsimp only; omega
    · intro c hc
      rcases c with ⟨x0, x1, x2⟩
      rcases hc with ⟨⟨h0, _⟩, ⟨h1, _⟩, ⟨h2, _⟩⟩
      unfold raySpace canonFilt at h0 h1 h2
      rw [pair2_zero_left] at h0 h1 h2
      simp at h0 h1 h2
      rw [h0, h1, h2]
    · rintro ⟨y, hy, hd1⟩
      rw [hcanon_c1 y hy] at hd1
      unfold d1 at hd1
      dsimp only at hd1
      omega
