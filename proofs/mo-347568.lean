import OMAStatements.S_mo_347568

namespace OMA.P_mo_347568

open OMA.S_mo_347568

/-! ## 1. Vector Algebra, Linear Combinations, and Universal Refinement -/

private theorem vecAdd_zero_right {d : Nat} (v : Vec d) : vecAdd v (vecZero d) = v := by
  funext i; exact Int.add_zero (v i)

private theorem vecAdd_zero_left {d : Nat} (v : Vec d) : vecAdd (vecZero d) v = v := by
  funext i; exact Int.zero_add (v i)

private theorem vecSmul_zero_scalar {d : Nat} (v : Vec d) : vecSmul 0 v = vecZero d := by
  funext i; exact Int.zero_mul (v i)

private theorem vecSmul_one {d : Nat} (v : Vec d) : vecSmul 1 v = v := by
  funext i; exact Int.one_mul (v i)

private theorem vecSmul_mul {d : Nat} (a b : Int) (v : Vec d) :
    vecSmul a (vecSmul b v) = vecSmul (a * b) v := by
  funext i; exact (Int.mul_assoc a b (v i)).symm

private theorem map_linComb {d₁ d₂ : Nat} (f : LinMap d₁ d₂) :
    ∀ (cs : List Nat) (gs : List (Vec d₁)),
      f.toFun (linComb cs gs) = linComb cs (gs.map f.toFun)
  | [], [] => f.map_zero
  | [], _ :: _ => f.map_zero
  | _ :: _, [] => f.map_zero
  | c :: cs, g :: gs => by
    simp only [linComb, List.map_cons]
    rw [f.map_add, f.map_smul, map_linComb f cs gs]

private theorem projCone_inCone_iff {d₁ d₂ : Nat} (f : LinMap d₁ d₂)
    (gens : List (Vec d₁)) (y : Vec d₂) :
    projCone f (InCone gens) y ↔ InCone (gens.map f.toFun) y := by
  constructor
  · rintro ⟨m, x, hm, ⟨m', cs, hm', hlen, hcomb⟩, hfx⟩
    refine ⟨m' * m, cs, Nat.mul_pos hm' hm, ?_, ?_⟩
    · rw [List.length_map]; exact hlen
    · have h1 : f.toFun (vecSmul (m' : Int) x) = f.toFun (linComb cs gens) :=
        congrArg f.toFun hcomb
      rw [f.map_smul, hfx, vecSmul_mul, map_linComb] at h1
      rw [← h1]
      funext i; simp only [vecSmul, Int.natCast_mul]
  · rintro ⟨m, cs, hm, hlen, hcomb⟩
    refine ⟨m, linComb cs gens, hm, ?_, ?_⟩
    · refine ⟨1, cs, Nat.one_pos, ?_, ?_⟩
      · rw [List.length_map] at hlen; exact hlen
      · exact vecSmul_one _
    · rw [map_linComb, ← hcomb]

private theorem chowCone_refines {d d₁ d₂ : Nat}
    (F : ConeFamily d) (f : LinMap d d₁) (g : LinMap d₁ d₂)
    (y z : Vec d₂) (h : chowCone (chowQuotient F f) g y z) :
    chowCone F (g.comp f) y z := by
  intro C hC hCy
  rcases hCy with ⟨m, x, hm, hCx, hgfx⟩
  let u : Vec d₁ := f.toFun x
  have hCu : projCone f C u := ⟨1, x, Nat.one_pos, hCx, (vecSmul_one u).symm⟩
  have hDu : projCone g (chowCone F f u) y :=
    ⟨m, u, hm, fun _ _ h => h, hgfx⟩
  have hDz : projCone g (chowCone F f u) z :=
    h (chowCone F f u) ⟨u, rfl⟩ hDu
  rcases hDz with ⟨m₂, u', hm₂, hDu', hgu'⟩
  have hCu' : projCone f C u' := hDu' C hC hCu
  rcases hCu' with ⟨m₁, x', hm₁, hCx', hfx'⟩
  refine ⟨m₁ * m₂, x', Nat.mul_pos hm₁ hm₂, hCx', ?_⟩
  change g.toFun (f.toFun x') = vecSmul ((m₁ * m₂ : Nat) : Int) z
  rw [hfx', g.map_smul, hgu', vecSmul_mul]
  funext i; simp only [vecSmul, Int.natCast_mul]

private theorem universal_refinement {d d₁ d₂ : Nat}
    (F : ConeFamily d) (f : LinMap d d₁) (g : LinMap d₁ d₂) :
    (∀ y₁ y₂ : Vec d₂,
      ChowEquiv (chowQuotient F f) g y₁ y₂ → ChowEquiv F (g.comp f) y₁ y₂) ∧
    (∀ y z : Vec d₂,
      chowCone (chowQuotient F f) g y z → chowCone F (g.comp f) y z) := by
  refine ⟨fun y₁ y₂ heq => ?_, fun y z h => chowCone_refines F f g y z h⟩
  intro C hC
  constructor
  · intro h1
    exact chowCone_refines F f g y₁ y₂ (fun D hD hDy₁ => (heq D hD).1 hDy₁) C hC h1
  · intro h2
    exact chowCone_refines F f g y₂ y₁ (fun D hD hDy₂ => (heq D hD).2 hDy₂) C hC h2

/-! ## 2. Cone Construction Helpers -/

private theorem inCone_zero {d : Nat} : ∀ (gens : List (Vec d)),
    ∃ cs : List Nat, cs.length = gens.length ∧ linComb cs gens = vecZero d
  | [] => ⟨[], rfl, rfl⟩
  | g :: gs => by
    obtain ⟨cs, hlen, hcomb⟩ := inCone_zero gs
    refine ⟨0 :: cs, by simp only [List.length_cons, hlen], ?_⟩
    simp only [linComb, Int.natCast_zero, vecSmul_zero_scalar, hcomb, vecAdd_zero_left]

private theorem linComb_add {d : Nat} :
    ∀ (cs₁ cs₂ : List Nat) (gs : List (Vec d)),
      cs₁.length = gs.length → cs₂.length = gs.length →
      ∃ cs : List Nat, cs.length = gs.length ∧
        linComb cs gs = vecAdd (linComb cs₁ gs) (linComb cs₂ gs)
  | [], [], [], _, _ => ⟨[], rfl, (vecAdd_zero_left _).symm⟩
  | c₁ :: cs₁, c₂ :: cs₂, g :: gs, h1, h2 => by
    have h1' : cs₁.length = gs.length := Nat.succ.inj h1
    have h2' : cs₂.length = gs.length := Nat.succ.inj h2
    obtain ⟨cs, hlen, hcomb⟩ := linComb_add cs₁ cs₂ gs h1' h2'
    refine ⟨(c₁ + c₂) :: cs, by simp only [List.length_cons, hlen], ?_⟩
    simp only [linComb, hcomb]
    funext i
    simp only [vecAdd, vecSmul, Int.natCast_add]
    have hd : ((c₁ : Int) + (c₂ : Int)) * g i = (c₁ : Int) * g i + (c₂ : Int) * g i :=
      Int.add_mul _ _ _
    omega
  | [], _ :: _, [], _, h2 => by cases h2
  | _ :: _, [], [], h1, _ => by cases h1
  | _ :: _, _ :: _, [], h1, _ => by cases h1
  | [], _, _ :: _, h1, _ => by cases h1
  | _ :: _, [], _ :: _, _, h2 => by cases h2

private theorem linComb_single {d : Nat} (c : Nat) (v : Vec d) :
    ∀ (gs : List (Vec d)), v ∈ gs →
      ∃ cs : List Nat, cs.length = gs.length ∧ linComb cs gs = vecSmul (c : Int) v
  | [], h => False.elim (List.not_mem_nil h)
  | g :: gs, h => by
    rcases List.mem_cons.1 h with rfl | hmem
    · obtain ⟨cs0, hlen0, hcomb0⟩ := inCone_zero gs
      refine ⟨c :: cs0, by simp only [List.length_cons, hlen0], ?_⟩
      simp only [linComb, hcomb0, vecAdd_zero_right]
    · obtain ⟨cs, hlen, hcomb⟩ := linComb_single c v gs hmem
      refine ⟨0 :: cs, by simp only [List.length_cons, hlen], ?_⟩
      simp only [linComb, Int.natCast_zero, vecSmul_zero_scalar, hcomb, vecAdd_zero_left]

/-! ## 3. Surjectivity & Non-Associativity on Smooth `P^4` -/

private theorem pi1_surj : IsSurjective pi1 := by
  intro y
  refine ⟨vec4 (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) 0 (- y ⟨2, by omega⟩), ?_⟩
  funext i
  match i with
  | ⟨0, _⟩ => simp only [pi1, vec3, vec4]; omega
  | ⟨1, _⟩ => simp only [pi1, vec3, vec4]; omega
  | ⟨2, _⟩ => simp only [pi1, vec3, vec4]; omega

private theorem pi2_surj : IsSurjective pi2 := by
  intro y
  refine ⟨vec3 (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) 0, ?_⟩
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => simp only [pi2, vec2, vec3]; omega

private theorem sim_ray_val (k : Fin 5) :
    (pi2.comp pi1).toFun (p4Ray k) =
      match k.val with
      | 0 => vec2 (-2) (-2)
      | 1 => vec2 1 0
      | 2 => vec2 0 1
      | 3 => vec2 1 0
      | _ => vec2 0 1 := by
  match k with
  | ⟨0, _⟩ => funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  | ⟨1, _⟩ => funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  | ⟨3, _⟩ => funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  | ⟨4, _⟩ => funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private theorem sim_linComb_decomp :
    ∀ (cs : List Nat) (idxs : List (Fin 5)), cs.length = idxs.length →
      ∃ (c0 c1 c2 : Nat),
        linComb cs ((idxs.map p4Ray).map (pi2.comp pi1).toFun) =
          vec2 ((c1 : Int) - 2 * (c0 : Int)) ((c2 : Int) - 2 * (c0 : Int)) ∧
        (0 < c1 → vec2 1 0 ∈ (idxs.map p4Ray).map (pi2.comp pi1).toFun) ∧
        (0 < c2 → vec2 0 1 ∈ (idxs.map p4Ray).map (pi2.comp pi1).toFun)
  | [], [], _ => ⟨0, 0, 0, by funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl,
      fun h => by omega, fun h => by omega⟩
  | c :: cs, k :: ks, hlen => by
    have hlen' : cs.length = ks.length := Nat.succ.inj hlen
    obtain ⟨c0, c1, c2, hcomb, h1, h2⟩ := sim_linComb_decomp cs ks hlen'
    have hray := sim_ray_val k
    simp only [List.map_cons, linComb, hcomb, hray]
    match k with
    | ⟨0, _⟩ =>
      refine ⟨c + c0, c1, c2, ?_,
        fun hc => List.mem_cons_of_mem _ (h1 hc),
        fun hc => List.mem_cons_of_mem _ (h2 hc)⟩
      funext i; match i with
      | ⟨0, _⟩ => simp only [vecAdd, vecSmul, vec2]; omega
      | ⟨1, _⟩ => simp only [vecAdd, vecSmul, vec2]; omega
    | ⟨1, _⟩ =>
      refine ⟨c0, c + c1, c2, ?_,
        fun _ => List.mem_cons_self ..,
        fun hc => List.mem_cons_of_mem _ (h2 hc)⟩
      funext i; match i with
      | ⟨0, _⟩ => simp only [vecAdd, vecSmul, vec2]; omega
      | ⟨1, _⟩ => simp only [vecAdd, vecSmul, vec2]; omega
    | ⟨2, _⟩ =>
      refine ⟨c0, c1, c + c2, ?_,
        fun hc => List.mem_cons_of_mem _ (h1 hc),
        fun _ => List.mem_cons_self ..⟩
      funext i; match i with
      | ⟨0, _⟩ => simp only [vecAdd, vecSmul, vec2]; omega
      | ⟨1, _⟩ => simp only [vecAdd, vecSmul, vec2]; omega
    | ⟨3, _⟩ =>
      refine ⟨c0, c + c1, c2, ?_,
        fun _ => List.mem_cons_self ..,
        fun hc => List.mem_cons_of_mem _ (h2 hc)⟩
      funext i; match i with
      | ⟨0, _⟩ => simp only [vecAdd, vecSmul, vec2]; omega
      | ⟨1, _⟩ => simp only [vecAdd, vecSmul, vec2]; omega
    | ⟨4, _⟩ =>
      refine ⟨c0, c1, c + c2, ?_,
        fun hc => List.mem_cons_of_mem _ (h1 hc),
        fun _ => List.mem_cons_self ..⟩
      funext i; match i with
      | ⟨0, _⟩ => simp only [vecAdd, vecSmul, vec2]; omega
      | ⟨1, _⟩ => simp only [vecAdd, vecSmul, vec2]; omega
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem sim_inCone_pos_iff (idxs : List (Fin 5)) (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    InCone ((idxs.map p4Ray).map (pi2.comp pi1).toFun) (vec2 (a : Int) (b : Int)) ↔
      (vec2 1 0 ∈ (idxs.map p4Ray).map (pi2.comp pi1).toFun ∧
       vec2 0 1 ∈ (idxs.map p4Ray).map (pi2.comp pi1).toFun) := by
  let gs := (idxs.map p4Ray).map (pi2.comp pi1).toFun
  constructor
  · rintro ⟨m, cs, hm, hlen, hcomb⟩
    have hlen' : cs.length = idxs.length := by
      simp only [List.length_map] at hlen; exact hlen
    obtain ⟨c0, c1, c2, hd, h1, h2⟩ := sim_linComb_decomp cs idxs hlen'
    rw [hd] at hcomb
    have he0 : (vecSmul (m : Int) (vec2 (a : Int) (b : Int))) ⟨0, by omega⟩ =
        (vec2 ((c1 : Int) - 2 * (c0 : Int)) ((c2 : Int) - 2 * (c0 : Int))) ⟨0, by omega⟩ :=
      congrFun hcomb ⟨0, by omega⟩
    have he1 : (vecSmul (m : Int) (vec2 (a : Int) (b : Int))) ⟨1, by omega⟩ =
        (vec2 ((c1 : Int) - 2 * (c0 : Int)) ((c2 : Int) - 2 * (c0 : Int))) ⟨1, by omega⟩ :=
      congrFun hcomb ⟨1, by omega⟩
    simp only [vecSmul, vec2] at he0 he1
    have hma : (0 : Int) < (m : Int) * (a : Int) := Int.mul_pos (by omega) (by omega)
    have hmb : (0 : Int) < (m : Int) * (b : Int) := Int.mul_pos (by omega) (by omega)
    exact ⟨h1 (by omega), h2 (by omega)⟩
  · rintro ⟨hm1, hm2⟩
    obtain ⟨cs1, hl1, hc1⟩ := linComb_single a (vec2 1 0) gs hm1
    obtain ⟨cs2, hl2, hc2⟩ := linComb_single b (vec2 0 1) gs hm2
    obtain ⟨cs, hl, hc⟩ := linComb_add cs1 cs2 gs hl1 hl2
    refine ⟨1, cs, Nat.one_pos, hl, ?_⟩
    rw [hc, hc1, hc2]
    funext i; match i with
    | ⟨0, _⟩ => simp only [vecSmul, vecAdd, vec2]; omega
    | ⟨1, _⟩ => simp only [vecSmul, vecAdd, vec2]; omega

private theorem sim_equiv_11_21 :
    ChowEquiv fanP4 (pi2.comp pi1) (vec2 1 1) (vec2 2 1) := by
  intro C hC
  rcases hC with ⟨idxs, _, rfl⟩
  rw [projCone_inCone_iff, projCone_inCone_iff]
  change InCone ((idxs.map p4Ray).map (pi2.comp pi1).toFun) (vec2 ((1 : Nat) : Int) ((1 : Nat) : Int)) ↔
    InCone ((idxs.map p4Ray).map (pi2.comp pi1).toFun) (vec2 ((2 : Nat) : Int) ((1 : Nat) : Int))
  rw [sim_inCone_pos_iff idxs 1 1 (by omega) (by omega),
      sim_inCone_pos_iff idxs 2 1 (by omega) (by omega)]

private theorem not_iter_chowCone_11_21 :
    ¬ chowCone (chowQuotient fanP4 pi1) pi2 (vec2 1 1) (vec2 2 1) := by
  intro hchow
  let w : Vec 3 := vec3 1 1 0
  let D : Vec 3 → Prop := chowCone fanP4 pi1 w
  have hD11 : projCone pi2 D (vec2 1 1) :=
    ⟨1, w, Nat.one_pos, fun _ _ h => h, by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl⟩
  have hD21 : projCone pi2 D (vec2 2 1) := hchow D ⟨w, rfl⟩ hD11
  rcases hD21 with ⟨m, u, hm, hDu, hpi2u⟩
  -- Apply D u to C12 = cone(e1, e2) ∈ fanP4
  let idxs12 : List (Fin 5) := [⟨1, by omega⟩, ⟨2, by omega⟩]
  have hC12_mem : fanP4 (InCone (idxs12.map p4Ray)) :=
    ⟨idxs12, ⟨⟨0, by omega⟩, fun h => by simp only [idxs12, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> cases h⟩, rfl⟩
  have hC12_w : projCone pi1 (InCone (idxs12.map p4Ray)) w := by
    rw [projCone_inCone_iff]
    refine ⟨1, [1, 1], Nat.one_pos, rfl, ?_⟩
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  have hC12_u : projCone pi1 (InCone (idxs12.map p4Ray)) u := hDu _ hC12_mem hC12_w
  rw [projCone_inCone_iff] at hC12_u
  rcases hC12_u with ⟨m₁, cs₁, hm₁, hl₁, hcomb₁⟩
  rcases cs₁ with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp only [idxs12, List.length_map, List.length_cons, List.length_nil] at hl₁; omega)
  have hu2_eq : (vecSmul (m₁ : Int) u) ⟨2, by omega⟩ =
      (linComb [a, b] ((idxs12.map p4Ray).map pi1.toFun)) ⟨2, by omega⟩ :=
    congrFun hcomb₁ ⟨2, by omega⟩
  simp only [vecSmul, linComb, idxs12, List.map_cons, List.map_nil, p4Ray, pi1, vecAdd, vecZero, vec3, vec4] at hu2_eq
  have hu2 : u ⟨2, by omega⟩ = 0 := by
    have hmul : (m₁ : Int) * u ⟨2, by omega⟩ = 0 := by omega
    rcases Int.mul_eq_zero.1 hmul with hm1z | huz
    · omega
    · exact huz
  -- Apply D u to C34 = cone(e3, e4) ∈ fanP4
  let idxs34 : List (Fin 5) := [⟨3, by omega⟩, ⟨4, by omega⟩]
  have hC34_mem : fanP4 (InCone (idxs34.map p4Ray)) :=
    ⟨idxs34, ⟨⟨0, by omega⟩, fun h => by simp only [idxs34, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> cases h⟩, rfl⟩
  have hC34_w : projCone pi1 (InCone (idxs34.map p4Ray)) w := by
    rw [projCone_inCone_iff]
    refine ⟨1, [1, 1], Nat.one_pos, rfl, ?_⟩
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  have hC34_u : projCone pi1 (InCone (idxs34.map p4Ray)) u := hDu _ hC34_mem hC34_w
  rw [projCone_inCone_iff] at hC34_u
  rcases hC34_u with ⟨m₂, cs₂, hm₂, hl₂, hcomb₂⟩
  rcases cs₂ with _ | ⟨c, _ | ⟨d, _ | _⟩⟩ <;> try (simp only [idxs34, List.length_map, List.length_cons, List.length_nil] at hl₂; omega)
  have hu0_eq : (vecSmul (m₂ : Int) u) ⟨0, by omega⟩ =
      (linComb [c, d] ((idxs34.map p4Ray).map pi1.toFun)) ⟨0, by omega⟩ :=
    congrFun hcomb₂ ⟨0, by omega⟩
  have hu1_eq : (vecSmul (m₂ : Int) u) ⟨1, by omega⟩ =
      (linComb [c, d] ((idxs34.map p4Ray).map pi1.toFun)) ⟨1, by omega⟩ :=
    congrFun hcomb₂ ⟨1, by omega⟩
  simp only [vecSmul, linComb, idxs34, List.map_cons, List.map_nil, p4Ray, pi1, vecAdd, vecZero, vec3, vec4] at hu0_eq hu1_eq
  have hu01 : u ⟨0, by omega⟩ = u ⟨1, by omega⟩ := by
    have hmul : (m₂ : Int) * (u ⟨0, by omega⟩ - u ⟨1, by omega⟩) = 0 := by
      rw [Int.mul_sub]; omega
    rcases Int.mul_eq_zero.1 hmul with hm2z | hdiff
    · omega
    · omega
  -- Contradict pi2 u = m • (2, 1)
  have hp0 : (pi2.toFun u) ⟨0, by omega⟩ = (vecSmul (m : Int) (vec2 2 1)) ⟨0, by omega⟩ :=
    congrFun hpi2u ⟨0, by omega⟩
  have hp1 : (pi2.toFun u) ⟨1, by omega⟩ = (vecSmul (m : Int) (vec2 2 1)) ⟨1, by omega⟩ :=
    congrFun hpi2u ⟨1, by omega⟩
  simp only [pi2, vecSmul, vec2] at hp0 hp1
  omega

private theorem not_iter_equiv_11_21 :
    ¬ ChowEquiv (chowQuotient fanP4 pi1) pi2 (vec2 1 1) (vec2 2 1) := by
  intro heq
  exact not_iter_chowCone_11_21 (fun D hD h1 => (heq D hD).1 h1)

private theorem iter_ne_sim :
    chowQuotient (chowQuotient fanP4 pi1) pi2 ≠ chowQuotient fanP4 (pi2.comp pi1) := by
  intro heq
  have hmem : chowQuotient (chowQuotient fanP4 pi1) pi2
      (chowCone (chowQuotient fanP4 pi1) pi2 (vec2 1 1)) := ⟨vec2 1 1, rfl⟩
  rw [heq] at hmem
  rcases hmem with ⟨y, hy⟩
  have h11 : chowCone fanP4 (pi2.comp pi1) y (vec2 1 1) := by
    rw [← hy]; exact fun _ _ h => h
  have h21 : chowCone fanP4 (pi2.comp pi1) y (vec2 2 1) :=
    fun C hC hCy => (sim_equiv_11_21 C hC).1 (h11 C hC hCy)
  rw [← hy] at h21
  exact not_iter_chowCone_11_21 h21

/-! ## 4. Smoothness of `P^4 // T₁`, `P^2`, and `Bl_p(P^2)` & Picard Ranks -/

private theorem smoothness_and_picard :
    (∀ c ∈ conesMid3Fold, det3 c.1 c.2.1 c.2.2 = 1 ∨ det3 c.1 c.2.1 c.2.2 = -1) ∧
    (∀ c ∈ conesP2, det2 c.1 c.2 = 1) ∧
    (∀ c ∈ conesBlP2, det2 c.1 c.2 = 1) ∧
    conesBlP2.length - 2 ≠ conesP2.length - 2 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro c hc
    simp only [conesMid3Fold, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  · intro c hc
    simp only [conesP2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> rfl
  · intro c hc
    simp only [conesBlP2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> rfl

/-! ## 5. Order-Dependence: Reversed Factorization `ψ₂ ∘ ψ₁ = π₂ ∘ π₁` -/

private theorem psi1_surj : IsSurjective psi1 := by
  intro y
  refine ⟨vec4 (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) 0 (y ⟨2, by omega⟩), ?_⟩
  funext i
  match i with
  | ⟨0, _⟩ => simp only [psi1, vec3, vec4]; omega
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

private theorem psi2_surj : IsSurjective psi2 := by
  intro y
  refine ⟨vec3 (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) 0, ?_⟩
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => simp only [psi2, vec2, vec3]; omega

private theorem psi2_comp_psi1_eq :
    ∀ x : Vec 4, (psi2.comp psi1).toFun x = (pi2.comp pi1).toFun x := by
  intro x
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => simp only [LinMap.comp, psi1, psi2, pi1, pi2, vec2, vec3]; omega

private theorem psi1_ray_val (k : Fin 5) :
    psi1.toFun (p4Ray k) =
      match k.val with
      | 0 => vec3 (-2) (-1) (-1)
      | 1 => vec3 1 0 0
      | 2 => vec3 0 1 0
      | 3 => vec3 1 0 0
      | _ => vec3 0 0 1 := by
  match k with
  | ⟨0, _⟩ => funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  | ⟨1, _⟩ => funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  | ⟨2, _⟩ => funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  | ⟨4, _⟩ => funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem psi1_linComb_decomp :
    ∀ (cs : List Nat) (idxs : List (Fin 5)), cs.length = idxs.length →
      ∃ (c0 c1 c2 c4 : Nat),
        linComb cs ((idxs.map p4Ray).map psi1.toFun) =
          vec3 ((c1 : Int) - 2 * (c0 : Int)) ((c2 : Int) - (c0 : Int)) ((c4 : Int) - (c0 : Int)) ∧
        (0 < c0 → vec3 (-2) (-1) (-1) ∈ (idxs.map p4Ray).map psi1.toFun) ∧
        (0 < c1 → vec3 1 0 0 ∈ (idxs.map p4Ray).map psi1.toFun) ∧
        (0 < c2 → vec3 0 1 0 ∈ (idxs.map p4Ray).map psi1.toFun) ∧
        (0 < c4 → vec3 0 0 1 ∈ (idxs.map p4Ray).map psi1.toFun)
  | [], [], _ => ⟨0, 0, 0, 0,
      by funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl,
      fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  | c :: cs, k :: ks, hlen => by
    have hlen' : cs.length = ks.length := Nat.succ.inj hlen
    obtain ⟨c0, c1, c2, c4, hcomb, h0, h1, h2, h4⟩ := psi1_linComb_decomp cs ks hlen'
    have hray := psi1_ray_val k
    simp only [List.map_cons, linComb, hcomb, hray]
    match k with
    | ⟨0, _⟩ =>
      refine ⟨c + c0, c1, c2, c4, ?_,
        fun _ => List.mem_cons_self ..,
        fun hc => List.mem_cons_of_mem _ (h1 hc),
        fun hc => List.mem_cons_of_mem _ (h2 hc),
        fun hc => List.mem_cons_of_mem _ (h4 hc)⟩
      funext i; match i with
      | ⟨0, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
      | ⟨1, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
      | ⟨2, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
    | ⟨1, _⟩ =>
      refine ⟨c0, c + c1, c2, c4, ?_,
        fun hc => List.mem_cons_of_mem _ (h0 hc),
        fun _ => List.mem_cons_self ..,
        fun hc => List.mem_cons_of_mem _ (h2 hc),
        fun hc => List.mem_cons_of_mem _ (h4 hc)⟩
      funext i; match i with
      | ⟨0, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
      | ⟨1, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
      | ⟨2, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
    | ⟨2, _⟩ =>
      refine ⟨c0, c1, c + c2, c4, ?_,
        fun hc => List.mem_cons_of_mem _ (h0 hc),
        fun hc => List.mem_cons_of_mem _ (h1 hc),
        fun _ => List.mem_cons_self ..,
        fun hc => List.mem_cons_of_mem _ (h4 hc)⟩
      funext i; match i with
      | ⟨0, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
      | ⟨1, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
      | ⟨2, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
    | ⟨3, _⟩ =>
      refine ⟨c0, c + c1, c2, c4, ?_,
        fun hc => List.mem_cons_of_mem _ (h0 hc),
        fun _ => List.mem_cons_self ..,
        fun hc => List.mem_cons_of_mem _ (h2 hc),
        fun hc => List.mem_cons_of_mem _ (h4 hc)⟩
      funext i; match i with
      | ⟨0, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
      | ⟨1, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
      | ⟨2, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
    | ⟨4, _⟩ =>
      refine ⟨c0, c1, c2, c + c4, ?_,
        fun hc => List.mem_cons_of_mem _ (h0 hc),
        fun hc => List.mem_cons_of_mem _ (h1 hc),
        fun hc => List.mem_cons_of_mem _ (h2 hc),
        fun _ => List.mem_cons_self ..⟩
      funext i; match i with
      | ⟨0, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
      | ⟨1, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
      | ⟨2, _⟩ => simp only [vecAdd, vecSmul, vec3]; omega
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem linComb_opt_single {d : Nat} (c : Nat) (v : Vec d) (gs : List (Vec d))
    (h : 0 < c → v ∈ gs) :
    ∃ cs : List Nat, cs.length = gs.length ∧ linComb cs gs = vecSmul (c : Int) v := by
  cases c with
  | zero =>
    obtain ⟨cs0, hl0, hc0⟩ := inCone_zero gs
    exact ⟨cs0, hl0, by rw [hc0, Int.natCast_zero, vecSmul_zero_scalar]⟩
  | succ c' =>
    exact linComb_single (c' + 1) v gs (h (Nat.succ_pos c'))

private theorem psi1_inCone_shift_x (idxs : List (Fin 5)) (a₁ a₂ y z : Int)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h : InCone ((idxs.map p4Ray).map psi1.toFun) (vec3 a₁ y z)) :
    InCone ((idxs.map p4Ray).map psi1.toFun) (vec3 a₂ y z) := by
  let gs := (idxs.map p4Ray).map psi1.toFun
  rcases h with ⟨m, cs, hm, hlen, hcomb⟩
  have hlen' : cs.length = idxs.length := by
    simp only [List.length_map] at hlen; exact hlen
  obtain ⟨c0, c1, c2, c4, hd, h0, h1, h2, h4⟩ := psi1_linComb_decomp cs idxs hlen'
  rw [hd] at hcomb
  have he0 : (vecSmul (m : Int) (vec3 a₁ y z)) ⟨0, by omega⟩ =
      (vec3 ((c1 : Int) - 2 * (c0 : Int)) ((c2 : Int) - (c0 : Int)) ((c4 : Int) - (c0 : Int))) ⟨0, by omega⟩ :=
    congrFun hcomb ⟨0, by omega⟩
  have he1 : (vecSmul (m : Int) (vec3 a₁ y z)) ⟨1, by omega⟩ =
      (vec3 ((c1 : Int) - 2 * (c0 : Int)) ((c2 : Int) - (c0 : Int)) ((c4 : Int) - (c0 : Int))) ⟨1, by omega⟩ :=
    congrFun hcomb ⟨1, by omega⟩
  have he2 : (vecSmul (m : Int) (vec3 a₁ y z)) ⟨2, by omega⟩ =
      (vec3 ((c1 : Int) - 2 * (c0 : Int)) ((c2 : Int) - (c0 : Int)) ((c4 : Int) - (c0 : Int))) ⟨2, by omega⟩ :=
    congrFun hcomb ⟨2, by omega⟩
  simp only [vecSmul, vec3] at he0 he1 he2
  have hma1 : (0 : Int) < (m : Int) * a₁ := Int.mul_pos (by omega) ha₁
  have hma2 : (0 : Int) < (m : Int) * a₂ := Int.mul_pos (by omega) ha₂
  have hc1_pos : 0 < c1 := by omega
  let c1' : Nat := ((m : Int) * a₂ + 2 * (c0 : Int)).toNat
  have hc1'_eq : (c1' : Int) = (m : Int) * a₂ + 2 * (c0 : Int) := by
    dsimp only [c1']; omega
  obtain ⟨cs0, hl0, hk0⟩ := linComb_opt_single c0 (vec3 (-2) (-1) (-1)) gs h0
  obtain ⟨cs1, hl1, hk1⟩ := linComb_single c1' (vec3 1 0 0) gs (h1 hc1_pos)
  obtain ⟨cs2, hl2, hk2⟩ := linComb_opt_single c2 (vec3 0 1 0) gs h2
  obtain ⟨cs4, hl4, hk4⟩ := linComb_opt_single c4 (vec3 0 0 1) gs h4
  obtain ⟨cs01, hl01, hk01⟩ := linComb_add cs0 cs1 gs hl0 hl1
  obtain ⟨cs24, hl24, hk24⟩ := linComb_add cs2 cs4 gs hl2 hl4
  obtain ⟨csAll, hlAll, hkAll⟩ := linComb_add cs01 cs24 gs hl01 hl24
  refine ⟨m, csAll, hm, hlAll, ?_⟩
  rw [hkAll, hk01, hk24, hk0, hk1, hk2, hk4]
  funext i
  match i with
  | ⟨0, _⟩ => simp only [vecSmul, vecAdd, vec3]; omega
  | ⟨1, _⟩ => simp only [vecSmul, vecAdd, vec3]; omega
  | ⟨2, _⟩ => simp only [vecSmul, vecAdd, vec3]; omega

private theorem rev_equiv_11_21 :
    ChowEquiv (chowQuotient fanP4 psi1) psi2 (vec2 1 1) (vec2 2 1) := by
  intro D hD
  rcases hD with ⟨y0, rfl⟩
  constructor
  · rintro ⟨m, u, hm, hDu, hpsi2u⟩
    have hp0 : (psi2.toFun u) ⟨0, by omega⟩ = (vecSmul (m : Int) (vec2 1 1)) ⟨0, by omega⟩ :=
      congrFun hpsi2u ⟨0, by omega⟩
    have hp1 : (psi2.toFun u) ⟨1, by omega⟩ = (vecSmul (m : Int) (vec2 1 1)) ⟨1, by omega⟩ :=
      congrFun hpsi2u ⟨1, by omega⟩
    simp only [psi2, vecSmul, vec2] at hp0 hp1
    let u' : Vec 3 := vec3 (2 * (m : Int)) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)
    have hu_eq : u = vec3 (m : Int) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) := by
      funext i; match i with
      | ⟨0, _⟩ => simp only [vec3]; omega
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    refine ⟨m, u', hm, ?_, ?_⟩
    · intro C hC hCy0
      have hCu : projCone psi1 C u := hDu C hC hCy0
      rcases hC with ⟨idxs, _, rfl⟩
      rw [projCone_inCone_iff] at hCu ⊢
      rw [hu_eq] at hCu
      exact psi1_inCone_shift_x idxs (m : Int) (2 * (m : Int))
        (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) (by omega) (by omega) hCu
    · funext i; match i with
      | ⟨0, _⟩ => simp only [psi2, vecSmul, vec2, vec3, u']; omega
      | ⟨1, _⟩ => simp only [psi2, vecSmul, vec2, vec3, u']; omega
  · rintro ⟨m, u, hm, hDu, hpsi2u⟩
    have hp0 : (psi2.toFun u) ⟨0, by omega⟩ = (vecSmul (m : Int) (vec2 2 1)) ⟨0, by omega⟩ :=
      congrFun hpsi2u ⟨0, by omega⟩
    have hp1 : (psi2.toFun u) ⟨1, by omega⟩ = (vecSmul (m : Int) (vec2 2 1)) ⟨1, by omega⟩ :=
      congrFun hpsi2u ⟨1, by omega⟩
    simp only [psi2, vecSmul, vec2] at hp0 hp1
    let u' : Vec 3 := vec3 (m : Int) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)
    have hu_eq : u = vec3 (2 * (m : Int)) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) := by
      funext i; match i with
      | ⟨0, _⟩ => simp only [vec3]; omega
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    refine ⟨m, u', hm, ?_, ?_⟩
    · intro C hC hCy0
      have hCu : projCone psi1 C u := hDu C hC hCy0
      rcases hC with ⟨idxs, _, rfl⟩
      rw [projCone_inCone_iff] at hCu ⊢
      rw [hu_eq] at hCu
      exact psi1_inCone_shift_x idxs (2 * (m : Int)) (m : Int)
        (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) (by omega) (by omega) hCu
    · funext i; match i with
      | ⟨0, _⟩ => simp only [psi2, vecSmul, vec2, vec3, u']; omega
      | ⟨1, _⟩ => simp only [psi2, vecSmul, vec2, vec3, u']; omega

private theorem iter_ne_rev :
    chowQuotient (chowQuotient fanP4 pi1) pi2 ≠ chowQuotient (chowQuotient fanP4 psi1) psi2 := by
  intro heq
  have hmem : chowQuotient (chowQuotient fanP4 pi1) pi2
      (chowCone (chowQuotient fanP4 pi1) pi2 (vec2 1 1)) := ⟨vec2 1 1, rfl⟩
  rw [heq] at hmem
  rcases hmem with ⟨y, hy⟩
  have h11 : chowCone (chowQuotient fanP4 psi1) psi2 y (vec2 1 1) := by
    rw [← hy]; exact fun _ _ h => h
  have h21 : chowCone (chowQuotient fanP4 psi1) psi2 y (vec2 2 1) :=
    fun D hD hDy => (rev_equiv_11_21 D hD).1 (h11 D hD hDy)
  rw [← hy] at h21
  exact not_iter_chowCone_11_21 h21

end OMA.P_mo_347568

theorem OMA.solution : type_of% @OMA.S_mo_347568.main :=
  ⟨fun F f g => OMA.P_mo_347568.universal_refinement F f g,
   ⟨OMA.P_mo_347568.pi1_surj,
    OMA.P_mo_347568.pi2_surj,
    OMA.P_mo_347568.sim_equiv_11_21,
    OMA.P_mo_347568.not_iter_equiv_11_21,
    OMA.P_mo_347568.iter_ne_sim⟩,
   OMA.P_mo_347568.smoothness_and_picard,
   ⟨OMA.P_mo_347568.psi1_surj,
    OMA.P_mo_347568.psi2_surj,
    OMA.P_mo_347568.psi2_comp_psi1_eq,
    OMA.P_mo_347568.rev_equiv_11_21,
    OMA.P_mo_347568.iter_ne_rev⟩⟩
