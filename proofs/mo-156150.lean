import OMAStatements.S_mo_156150

namespace OMA.P_mo_156150

open OMA.S_mo_156150

-- Group and word evaluation lemmas
private lemma grp_eq_inv_of_mul_eq_one (G : Grp) {a b : G.Carrier}
    (h : G.mul a b = G.one) : b = G.inv a := by
  calc
    b = G.mul G.one b := (G.one_mul b).symm
    _ = G.mul (G.mul (G.inv a) a) b := by rw [G.mul_left_inv]
    _ = G.mul (G.inv a) (G.mul a b) := G.mul_assoc _ _ _
    _ = G.mul (G.inv a) G.one := by rw [h]
    _ = G.inv a := G.mul_one _

private lemma grp_inv_one (G : Grp) : G.inv G.one = G.one :=
  (grp_eq_inv_of_mul_eq_one G (G.one_mul G.one)).symm

private lemma grp_inv_inv (G : Grp) (a : G.Carrier) : G.inv (G.inv a) = a :=
  (grp_eq_inv_of_mul_eq_one G (G.mul_left_inv a)).symm

private lemma grp_inv_mul (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  symm
  apply grp_eq_inv_of_mul_eq_one
  calc
    G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))
        = G.mul a (G.mul b (G.mul (G.inv b) (G.inv a))) := G.mul_assoc _ _ _
    _ = G.mul a (G.mul (G.mul b (G.inv b)) (G.inv a)) := by rw [G.mul_assoc b]
    _ = G.mul a (G.mul G.one (G.inv a)) := by rw [G.mul_right_inv]
    _ = G.mul a (G.inv a) := by rw [G.one_mul]
    _ = G.one := G.mul_right_inv a

private lemma evalWord_append (G : Grp) {m : Nat} (ρ : Fin m → G.Carrier)
    (u v : Word m) :
    evalWord G ρ (u ++ v) = G.mul (evalWord G ρ u) (evalWord G ρ v) := by
  induction u with
  | nil => exact (G.one_mul _).symm
  | cons hd tl ih =>
    rcases hd with ⟨i, b⟩
    cases b with
    | true =>
      change G.mul (ρ i) (evalWord G ρ (tl ++ v)) =
        G.mul (G.mul (ρ i) (evalWord G ρ tl)) (evalWord G ρ v)
      rw [ih, G.mul_assoc]
    | false =>
      change G.mul (G.inv (ρ i)) (evalWord G ρ (tl ++ v)) =
        G.mul (G.mul (G.inv (ρ i)) (evalWord G ρ tl)) (evalWord G ρ v)
      rw [ih, G.mul_assoc]

private lemma evalWord_invertWord (G : Grp) {m : Nat} (ρ : Fin m → G.Carrier)
    (w : Word m) :
    evalWord G ρ (invertWord w) = G.inv (evalWord G ρ w) := by
  induction w with
  | nil => exact (grp_inv_one G).symm
  | cons hd tl ih =>
    rcases hd with ⟨i, b⟩
    cases b with
    | true =>
      change evalWord G ρ (invertWord tl ++ [(i, false)]) =
        G.inv (G.mul (ρ i) (evalWord G ρ tl))
      rw [evalWord_append, ih, grp_inv_mul]
      change G.mul (G.inv (evalWord G ρ tl)) (G.mul (G.inv (ρ i)) G.one) =
        G.mul (G.inv (evalWord G ρ tl)) (G.inv (ρ i))
      rw [G.mul_one]
    | false =>
      change evalWord G ρ (invertWord tl ++ [(i, true)]) =
        G.inv (G.mul (G.inv (ρ i)) (evalWord G ρ tl))
      rw [evalWord_append, ih, grp_inv_mul, grp_inv_inv]
      change G.mul (G.inv (evalWord G ρ tl)) (G.mul (ρ i) G.one) =
        G.mul (G.inv (evalWord G ρ tl)) (ρ i)
      rw [G.mul_one]

private lemma evalWord_map_castSucc (G : Grp) {m : Nat} (ρ' : Fin (m + 1) → G.Carrier)
    (w : Word m) :
    evalWord G ρ' (w.map (fun p => (p.1.castSucc, p.2))) =
      evalWord G (fun i => ρ' i.castSucc) w := by
  induction w with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, b⟩
    cases b with
    | true =>
      change G.mul (ρ' i.castSucc) (evalWord G ρ' (tl.map (fun p => (p.1.castSucc, p.2)))) =
        G.mul (ρ' i.castSucc) (evalWord G (fun j => ρ' j.castSucc) tl)
      rw [ih]
    | false =>
      change G.mul (G.inv (ρ' i.castSucc)) (evalWord G ρ' (tl.map (fun p => (p.1.castSucc, p.2)))) =
        G.mul (G.inv (ρ' i.castSucc)) (evalWord G (fun j => ρ' j.castSucc) tl)
      rw [ih]

private lemma conj_iff_inv (G : Grp) (u x y : G.Carrier) :
    G.mul (G.mul u x) (G.inv u) = y ↔
    G.mul (G.mul (G.inv u) y) (G.inv (G.inv u)) = x := by
  constructor
  · intro h
    rw [← h, grp_inv_inv]
    calc
      G.mul (G.mul (G.inv u) (G.mul (G.mul u x) (G.inv u))) u
          = G.mul (G.mul (G.mul (G.inv u) (G.mul u x)) (G.inv u)) u := by rw [← G.mul_assoc (G.inv u)]
      _ = G.mul (G.mul (G.inv u) (G.mul u x)) (G.mul (G.inv u) u) := G.mul_assoc _ _ _
      _ = G.mul (G.mul (G.inv u) (G.mul u x)) G.one := by rw [G.mul_left_inv]
      _ = G.mul (G.inv u) (G.mul u x) := G.mul_one _
      _ = G.mul (G.mul (G.inv u) u) x := (G.mul_assoc _ _ _).symm
      _ = G.mul G.one x := by rw [G.mul_left_inv]
      _ = x := G.one_mul _
  · intro h
    rw [← h, grp_inv_inv]
    calc
      G.mul (G.mul u (G.mul (G.mul (G.inv u) y) u)) (G.inv u)
          = G.mul (G.mul (G.mul u (G.mul (G.inv u) y)) u) (G.inv u) := by rw [← G.mul_assoc u]
      _ = G.mul (G.mul u (G.mul (G.inv u) y)) (G.mul u (G.inv u)) := G.mul_assoc _ _ _
      _ = G.mul (G.mul u (G.mul (G.inv u) y)) G.one := by rw [G.mul_right_inv]
      _ = G.mul u (G.mul (G.inv u) y) := G.mul_one _
      _ = G.mul (G.mul u (G.inv u)) y := (G.mul_assoc _ _ _).symm
      _ = G.mul G.one y := by rw [G.mul_right_inv]
      _ = y := G.one_mul _

private lemma conj_self_slide (G : Grp) (u x : G.Carrier) :
    G.mul (G.mul (G.mul u x) x) (G.inv (G.mul u x)) = G.mul (G.mul u x) (G.inv u) := by
  rw [grp_inv_mul]
  calc
    G.mul (G.mul (G.mul u x) x) (G.mul (G.inv x) (G.inv u))
        = G.mul (G.mul u x) (G.mul x (G.mul (G.inv x) (G.inv u))) := G.mul_assoc _ _ _
    _ = G.mul (G.mul u x) (G.mul (G.mul x (G.inv x)) (G.inv u)) := by rw [G.mul_assoc x]
    _ = G.mul (G.mul u x) (G.mul G.one (G.inv u)) := by rw [G.mul_right_inv]
    _ = G.mul (G.mul u x) (G.inv u) := by rw [G.one_mul]

private def extendRep {m : Nat} {α : Type} (ρ : Fin m → α) (v : α) (i : Fin (m + 1)) : α :=
  if h : i.val < m then ρ ⟨i.val, h⟩ else v

private lemma extendRep_castSucc {m : Nat} {α : Type} (ρ : Fin m → α) (v : α) (i : Fin m) :
    extendRep ρ v i.castSucc = ρ i := by
  unfold extendRep
  exact dif_pos i.isLt

private lemma extendRep_last {m : Nat} {α : Type} (ρ : Fin m → α) (v : α) :
    extendRep ρ v (Fin.last m) = v := by
  unfold extendRep
  exact dif_neg (Nat.lt_irrefl m)

private lemma repBijection_same_numDisks (P : RibbonPres) (bs' : List (BandRel (P.numDisks + 1)))
    (G : Grp) (hiff : ∀ ρ, IsRibbonRep P G ρ ↔ IsRibbonRep ⟨P.numDisks, bs'⟩ G ρ) :
    RepBijection P ⟨P.numDisks, bs'⟩ G :=
  ⟨fun x => ⟨x.val, (hiff x.val).mp x.property⟩,
   fun y => ⟨y.val, (hiff y.val).mpr y.property⟩,
   fun _ => rfl,
   fun _ => rfl⟩

-- Part 1: Stable equivalence preserves representation spaces bijectively in every group
private lemma stableEquiv_repBijection (P Q : RibbonPres) (h : StableEquiv P Q) (G : Grp) :
    RepBijection P Q G := by
  induction h with
  | refl P =>
    exact ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  | symm _ ih =>
    rcases ih with ⟨fwd, bwd, h1, h2⟩
    exact ⟨bwd, fwd, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨f1, b1, hl1, hr1⟩
    rcases ih2 with ⟨f2, b2, hl2, hr2⟩
    refine ⟨fun x => f2 (f1 x), fun z => b1 (b2 z), ?_, ?_⟩
    · intro x; dsimp only; rw [hl2, hl1]
    · intro z; dsimp only; rw [hr1, hr2]
  | stab P a w =>
    let fwd : {ρ // IsRibbonRep P G ρ} → {ρ' // IsRibbonRep (stabilize P a w) G ρ'} :=
      fun ⟨ρ, hρ⟩ =>
        let v := G.mul (G.mul (evalWord G ρ w) (ρ a)) (G.inv (evalWord G ρ w))
        ⟨extendRep ρ v, by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · change G.mul (G.mul (evalWord G (extendRep ρ v) (w.map (fun p => (p.1.castSucc, p.2))))
                (extendRep ρ v a.castSucc))
                (G.inv (evalWord G (extendRep ρ v) (w.map (fun p => (p.1.castSucc, p.2))))) =
              extendRep ρ v (Fin.last (P.numDisks + 1))
            rw [evalWord_map_castSucc, extendRep_castSucc, extendRep_last]
            have hfn : (fun i => extendRep ρ v i.castSucc) = ρ :=
              funext (fun i => extendRep_castSucc ρ v i)
            rw [hfn]
          · rcases List.mem_map.mp hb' with ⟨b0, hb0, rfl⟩
            change G.mul (G.mul (evalWord G (extendRep ρ v) (b0.conj.map (fun p => (p.1.castSucc, p.2))))
                (extendRep ρ v b0.src.castSucc))
                (G.inv (evalWord G (extendRep ρ v) (b0.conj.map (fun p => (p.1.castSucc, p.2))))) =
              extendRep ρ v b0.dst.castSucc
            rw [evalWord_map_castSucc, extendRep_castSucc, extendRep_castSucc]
            have hfn : (fun i => extendRep ρ v i.castSucc) = ρ :=
              funext (fun i => extendRep_castSucc ρ v i)
            rw [hfn]
            exact hρ b0 hb0⟩
    let bwd : {ρ' // IsRibbonRep (stabilize P a w) G ρ'} → {ρ // IsRibbonRep P G ρ} :=
      fun ⟨ρ', hρ'⟩ =>
        ⟨fun i => ρ' i.castSucc, by
          intro b hb
          have hmem :
              ({ src := b.src.castSucc
                 dst := b.dst.castSucc
                 conj := b.conj.map (fun p => (p.1.castSucc, p.2)) } :
                BandRel (P.numDisks + 2)) ∈ (stabilize P a w).bands :=
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
          have hrel := hρ' _ hmem
          have hew := evalWord_map_castSucc G (ρ' : Fin (P.numDisks + 1 + 1) → G.Carrier) b.conj
          exact (congrArg (fun u => G.mul (G.mul u (ρ' b.src.castSucc)) (G.inv u)) hew).symm.trans hrel⟩
    refine ⟨fwd, bwd, ?_, ?_⟩
    · intro ⟨ρ, hρ⟩
      apply Subtype.ext
      funext i
      exact extendRep_castSucc ρ _ i
    · intro ⟨ρ', hρ'⟩
      apply Subtype.ext
      funext i
      let ρ0 : Fin (P.numDisks + 1) → G.Carrier := fun j => ρ' j.castSucc
      let v0 : G.Carrier := G.mul (G.mul (evalWord G ρ0 w) (ρ0 a)) (G.inv (evalWord G ρ0 w))
      change extendRep ρ0 v0 i = ρ' i
      by_cases hi : i.val < P.numDisks + 1
      · unfold extendRep
        rw [dif_pos hi]
        rfl
      · have hlast : i = Fin.last (P.numDisks + 1) := by
          apply Fin.ext
          exact Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi)
        rw [hlast, extendRep_last]
        have hrel := hρ' _ List.mem_cons_self
        have hew := evalWord_map_castSucc G (ρ' : Fin (P.numDisks + 1 + 1) → G.Carrier) w
        exact (congrArg (fun u => G.mul (G.mul u (ρ' a.castSucc)) (G.inv u)) hew).symm.trans hrel
  | invBand P pre post b hbands =>
    apply repBijection_same_numDisks
    intro ρ
    constructor
    · intro hρ c hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact hρ c (hbands ▸ List.mem_append.mpr (Or.inl hc1))
      · rcases List.mem_cons.mp hc2 with rfl | hc3
        · have hb := hρ b (hbands ▸ List.mem_append.mpr (Or.inr List.mem_cons_self))
          change G.mul (G.mul (evalWord G ρ (invertWord b.conj)) (ρ b.dst))
              (G.inv (evalWord G ρ (invertWord b.conj))) = ρ b.src
          rw [evalWord_invertWord]
          exact (conj_iff_inv G (evalWord G ρ b.conj) (ρ b.src) (ρ b.dst)).mp hb
        · exact hρ c (hbands ▸ List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hc3)))
    · intro hρ c hc
      rw [hbands] at hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact hρ c (List.mem_append.mpr (Or.inl hc1))
      · rcases List.mem_cons.mp hc2 with hcb | hc3
        · rw [hcb]
          have hb := hρ (invertBand b) (List.mem_append.mpr (Or.inr List.mem_cons_self))
          change G.mul (G.mul (evalWord G ρ (invertWord b.conj)) (ρ b.dst))
              (G.inv (evalWord G ρ (invertWord b.conj))) = ρ b.src at hb
          rw [evalWord_invertWord] at hb
          exact (conj_iff_inv G (evalWord G ρ b.conj) (ρ b.src) (ρ b.dst)).mpr hb
        · exact hρ c (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hc3)))
  | swapBands P pre post b₁ b₂ hbands =>
    apply repBijection_same_numDisks
    intro ρ
    constructor
    · intro hρ c hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact hρ c (hbands ▸ List.mem_append.mpr (Or.inl hc1))
      · rcases List.mem_cons.mp hc2 with hcb2 | hc3
        · rw [hcb2]
          exact hρ b₂ (hbands ▸ List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
        · rcases List.mem_cons.mp hc3 with hcb1 | hc4
          · rw [hcb1]
            exact hρ b₁ (hbands ▸ List.mem_append.mpr (Or.inr List.mem_cons_self))
          · exact hρ c (hbands ▸ List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc4))))
    · intro hρ c hc
      rw [hbands] at hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact hρ c (List.mem_append.mpr (Or.inl hc1))
      · rcases List.mem_cons.mp hc2 with hcb1 | hc3
        · rw [hcb1]
          exact hρ b₁ (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
        · rcases List.mem_cons.mp hc3 with hcb2 | hc4
          · rw [hcb2]
            exact hρ b₂ (List.mem_append.mpr (Or.inr List.mem_cons_self))
          · exact hρ c (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc4))))
  | selfSlide P pre post b hbands =>
    apply repBijection_same_numDisks
    intro ρ
    constructor
    · intro hρ c hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact hρ c (hbands ▸ List.mem_append.mpr (Or.inl hc1))
      · rcases List.mem_cons.mp hc2 with hcb | hc3
        · rw [hcb]
          have hb := hρ b (hbands ▸ List.mem_append.mpr (Or.inr List.mem_cons_self))
          change G.mul (G.mul (evalWord G ρ (b.conj ++ [(b.src, true)])) (ρ b.src))
              (G.inv (evalWord G ρ (b.conj ++ [(b.src, true)]))) = ρ b.dst
          rw [evalWord_append]
          change G.mul (G.mul (G.mul (evalWord G ρ b.conj) (G.mul (ρ b.src) G.one)) (ρ b.src))
              (G.inv (G.mul (evalWord G ρ b.conj) (G.mul (ρ b.src) G.one))) = ρ b.dst
          rw [G.mul_one, conj_self_slide]
          exact hb
        · exact hρ c (hbands ▸ List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hc3)))
    · intro hρ c hc
      rw [hbands] at hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact hρ c (List.mem_append.mpr (Or.inl hc1))
      · rcases List.mem_cons.mp hc2 with hcb | hc3
        · rw [hcb]
          have hb := hρ { src := b.src, dst := b.dst, conj := b.conj ++ [(b.src, true)] }
            (List.mem_append.mpr (Or.inr List.mem_cons_self))
          change G.mul (G.mul (evalWord G ρ (b.conj ++ [(b.src, true)])) (ρ b.src))
              (G.inv (evalWord G ρ (b.conj ++ [(b.src, true)]))) = ρ b.dst at hb
          rw [evalWord_append] at hb
          change G.mul (G.mul (G.mul (evalWord G ρ b.conj) (G.mul (ρ b.src) G.one)) (ρ b.src))
              (G.inv (G.mul (evalWord G ρ b.conj) (G.mul (ρ b.src) G.one))) = ρ b.dst at hb
          rw [G.mul_one, conj_self_slide] at hb
          exact hb
        · exact hρ c (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hc3)))

-- Part 2: Connected ribbon presentations have cyclic abelianization
private lemma conj_abelian (G : Grp) (hcomm : ∀ x y, G.mul x y = G.mul y x)
    (u x : G.Carrier) : G.mul (G.mul u x) (G.inv u) = x := by
  rw [hcomm u x, G.mul_assoc, G.mul_right_inv, G.mul_one]

private lemma bandReach_abelian_eq (P : RibbonPres) (G : Grp)
    (hcomm : ∀ x y, G.mul x y = G.mul y x)
    (ρ : Fin (P.numDisks + 1) → G.Carrier) (hρ : IsRibbonRep P G ρ)
    {i j : Fin (P.numDisks + 1)} (hr : BandReach P i j) : ρ i = ρ j := by
  induction hr with
  | refl _ => rfl
  | step_fwd hb _ ih =>
    have hrel := hρ _ hb
    rw [conj_abelian G hcomm] at hrel
    exact hrel.trans ih
  | step_bwd hb _ ih =>
    have hrel := hρ _ hb
    rw [conj_abelian G hcomm] at hrel
    exact hrel.symm.trans ih

private lemma connected_abelian_const (P : RibbonPres) (hconn : IsConnectedRibbon P)
    (G : Grp) (hcomm : ∀ x y, G.mul x y = G.mul y x)
    (ρ : Fin (P.numDisks + 1) → G.Carrier) (hρ : IsRibbonRep P G ρ)
    (i : Fin (P.numDisks + 1)) : ρ i = ρ ⟨0, Nat.zero_lt_succ _⟩ :=
  (bandReach_abelian_eq P G hcomm ρ hρ (hconn.2 i)).symm

-- Part 3: Symmetric group S_3, constructive pigeonhole, and separating 0_1 from 6_1
private inductive S3 where
  | e : S3
  | r : S3
  | r2 : S3
  | s0 : S3
  | s1 : S3
  | s2 : S3

private def s3Mul : S3 → S3 → S3
  | .e, y => y
  | .r, .e => .r | .r, .r => .r2 | .r, .r2 => .e | .r, .s0 => .s2 | .r, .s1 => .s0 | .r, .s2 => .s1
  | .r2, .e => .r2 | .r2, .r => .e | .r2, .r2 => .r | .r2, .s0 => .s1 | .r2, .s1 => .s2 | .r2, .s2 => .s0
  | .s0, .e => .s0 | .s0, .r => .s1 | .s0, .r2 => .s2 | .s0, .s0 => .e | .s0, .s1 => .r | .s0, .s2 => .r2
  | .s1, .e => .s1 | .s1, .r => .s2 | .s1, .r2 => .s0 | .s1, .s0 => .r2 | .s1, .s1 => .e | .s1, .s2 => .r
  | .s2, .e => .s2 | .s2, .r => .s0 | .s2, .r2 => .s1 | .s2, .s0 => .r | .s2, .s1 => .r2 | .s2, .s2 => .e

private def s3Inv : S3 → S3
  | .e => .e
  | .r => .r2
  | .r2 => .r
  | .s0 => .s0
  | .s1 => .s1
  | .s2 => .s2

private def S3Grp : Grp where
  Carrier := S3
  one := .e
  mul := s3Mul
  inv := s3Inv
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_left_inv := fun a => by cases a <;> rfl
  mul_right_inv := fun a => by cases a <;> rfl

private def s3ToFin : S3 → Fin 6
  | .e => ⟨0, by decide⟩
  | .r => ⟨1, by decide⟩
  | .r2 => ⟨2, by decide⟩
  | .s0 => ⟨3, by decide⟩
  | .s1 => ⟨4, by decide⟩
  | .s2 => ⟨5, by decide⟩

private lemma s3ToFin_inj {a b : S3} (h : s3ToFin a = s3ToFin b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private def punchOut {n : Nat} (v x : Fin (n + 1)) (h : x ≠ v) : Fin n :=
  if hlt : x.val < v.val then
    ⟨x.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ v.isLt)⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ v.val := fun heq => h (Fin.ext heq)
      have hgt : v.val < x.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
      exact Nat.sub_lt_right_of_lt_add (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le v.val) hgt)) x.isLt⟩

private lemma punchOut_inj {n : Nat} (v x y : Fin (n + 1)) (hx : x ≠ v) (hy : y ≠ v)
    (heq : punchOut v x hx = punchOut v y hy) : x = y := by
  unfold punchOut at heq
  by_cases h1 : x.val < v.val <;> by_cases h2 : y.val < v.val
  · rw [dif_pos h1, dif_pos h2] at heq
    have hval : x.val = y.val := congrArg (fun z : Fin n => z.val) heq
    exact Fin.ext hval
  · rw [dif_pos h1, dif_neg h2] at heq
    have hval : x.val = y.val - 1 := congrArg Fin.val heq
    have hny : y.val ≠ v.val := fun e => hy (Fin.ext e)
    have hgt : v.val < y.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) hny.symm
    have : v.val ≤ y.val - 1 := Nat.le_sub_one_of_lt hgt
    exact absurd (hval ▸ h1) (Nat.not_lt.mpr this)
  · rw [dif_neg h1, dif_pos h2] at heq
    have hval : x.val - 1 = y.val := congrArg Fin.val heq
    have hnx : x.val ≠ v.val := fun e => hx (Fin.ext e)
    have hgt : v.val < x.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) hnx.symm
    have : v.val ≤ x.val - 1 := Nat.le_sub_one_of_lt hgt
    exact absurd (hval ▸ h2) (Nat.not_lt.mpr this)
  · rw [dif_neg h1, dif_neg h2] at heq
    have hval : x.val - 1 = y.val - 1 := congrArg Fin.val heq
    have hnx : x.val ≠ v.val := fun e => hx (Fin.ext e)
    have hny : y.val ≠ v.val := fun e => hy (Fin.ext e)
    have hgx : 1 ≤ x.val := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) hnx.symm))
    have hgy : 1 ≤ y.val := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) hny.symm))
    have hxy : x.val = y.val := by
      have := congrArg (· + 1) hval
      rw [Nat.sub_add_cancel hgx, Nat.sub_add_cancel hgy] at this
      exact this
    exact Fin.ext hxy

private def findMatch : ∀ (k : Nat) (p : Fin k → Bool),
    Option {i : Fin k // p i = true}
  | 0, _ => none
  | k + 1, p =>
    if h : p (Fin.last k) = true then
      some ⟨Fin.last k, h⟩
    else
      match findMatch k (fun i => p i.castSucc) with
      | some ⟨i, hi⟩ => some ⟨i.castSucc, hi⟩
      | none => none

private lemma findMatch_none : ∀ (k : Nat) (p : Fin k → Bool),
    findMatch k p = none → ∀ i : Fin k, p i = false
  | 0, _, _, i => Fin.elim0 i
  | k + 1, p, hnone, i => by
    unfold findMatch at hnone
    by_cases hl : p (Fin.last k) = true
    · rw [dif_pos hl] at hnone
      cases hnone
    · rw [dif_neg hl] at hnone
      have hfalse_last : p (Fin.last k) = false := by
        cases hval : p (Fin.last k)
        · rfl
        · exact absurd hval hl
      cases hrec : findMatch k (fun j => p j.castSucc) with
      | some s =>
        rw [hrec] at hnone
        cases hnone
      | none =>
        by_cases hi : i.val < k
        · have heq : i = (⟨i.val, hi⟩ : Fin k).castSucc := Fin.ext rfl
          rw [heq]
          exact findMatch_none k (fun j => p j.castSucc) hrec ⟨i.val, hi⟩
        · have heq : i = Fin.last k := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi))
          rw [heq]
          exact hfalse_last

private lemma pigeonhole_fin : ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f => by
    let v := f (Fin.last (n + 1))
    let p : Fin (n + 1) → Bool := fun i => decide (f i.castSucc = v)
    cases hm : findMatch (n + 1) p with
    | some s =>
      refine ⟨s.val.castSucc, Fin.last (n + 1), ?_, of_decide_eq_true s.property⟩
      intro heq
      have hval : s.val.val = n + 1 := congrArg Fin.val heq
      exact Nat.ne_of_lt s.val.isLt hval
    | none =>
      have hne : ∀ i : Fin (n + 1), f i.castSucc ≠ v := fun i =>
        of_decide_eq_false (findMatch_none (n + 1) p hm i)
      let g : Fin (n + 1) → Fin n := fun i => punchOut v (f i.castSucc) (hne i)
      rcases pigeonhole_fin n g with ⟨i, j, hij, hgij⟩
      refine ⟨i.castSucc, j.castSucc, ?_, punchOut_inj v _ _ (hne i) (hne j) hgij⟩
      intro heq
      have hval : i.val = j.val := congrArg (fun z : Fin (n + 2) => z.val) heq
      exact hij (Fin.ext hval)

private def unknotBand : BandRel 2 :=
  { src := ⟨0, by decide⟩, dst := ⟨1, by decide⟩, conj := [] }

private def unknotPres : RibbonPres where
  numDisks := 1
  bands := [unknotBand]

private def stevedoreBand : BandRel 2 :=
  { src := ⟨0, by decide⟩
    dst := ⟨1, by decide⟩
    conj :=
      [(⟨0, by decide⟩, true), (⟨1, by decide⟩, false),
       (⟨0, by decide⟩, false), (⟨1, by decide⟩, true),
       (⟨0, by decide⟩, true), (⟨1, by decide⟩, false),
       (⟨0, by decide⟩, false), (⟨1, by decide⟩, true)] }

private def stevedorePres : RibbonPres where
  numDisks := 1
  bands := [stevedoreBand]

private lemma unknot_connected : IsConnectedRibbon unknotPres := by
  refine ⟨rfl, ?_⟩
  intro i
  match i with
  | ⟨0, _⟩ => exact BandReach.refl _
  | ⟨1, _⟩ => exact @BandReach.step_fwd unknotPres unknotBand ⟨1, by decide⟩ List.mem_cons_self (BandReach.refl _)

private lemma stevedore_connected : IsConnectedRibbon stevedorePres := by
  refine ⟨rfl, ?_⟩
  intro i
  match i with
  | ⟨0, _⟩ => exact BandReach.refl _
  | ⟨1, _⟩ => exact @BandReach.step_fwd stevedorePres stevedoreBand ⟨1, by decide⟩ List.mem_cons_self (BandReach.refl _)

private lemma unknot_rep_eq (G : Grp) (ρ : Fin 2 → G.Carrier)
    (hρ : IsRibbonRep unknotPres G ρ) : ρ ⟨0, by decide⟩ = ρ ⟨1, by decide⟩ := by
  have hb := hρ unknotBand List.mem_cons_self
  change G.mul (G.mul G.one (ρ ⟨0, by decide⟩)) (G.inv G.one) = ρ ⟨1, by decide⟩ at hb
  rw [G.one_mul, grp_inv_one, G.mul_one] at hb
  exact hb

private lemma const_is_stevedore_rep (x : S3) :
    IsRibbonRep stevedorePres S3Grp (fun _ => x) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb'
  · cases x <;> rfl
  · cases hb'

private def nonAbStevedoreFun : Fin 2 → S3
  | ⟨0, _⟩ => .s0
  | ⟨1, _⟩ => .s1

private lemma nonAbStevedore_is_rep :
    IsRibbonRep stevedorePres S3Grp nonAbStevedoreFun := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb'
  · rfl
  · cases hb'

private def sevenStevedoreReps : Fin 7 → {ρ // IsRibbonRep stevedorePres S3Grp ρ}
  | ⟨0, _⟩ => ⟨fun _ => .e, const_is_stevedore_rep .e⟩
  | ⟨1, _⟩ => ⟨fun _ => .r, const_is_stevedore_rep .r⟩
  | ⟨2, _⟩ => ⟨fun _ => .r2, const_is_stevedore_rep .r2⟩
  | ⟨3, _⟩ => ⟨fun _ => .s0, const_is_stevedore_rep .s0⟩
  | ⟨4, _⟩ => ⟨fun _ => .s1, const_is_stevedore_rep .s1⟩
  | ⟨5, _⟩ => ⟨fun _ => .s2, const_is_stevedore_rep .s2⟩
  | ⟨6, _⟩ => ⟨nonAbStevedoreFun, nonAbStevedore_is_rep⟩

private lemma sevenStevedoreReps_inj {i j : Fin 7}
    (h : sevenStevedoreReps i = sevenStevedoreReps j) : i = j := by
  have h0 : (sevenStevedoreReps i).val ⟨0, by decide⟩ = (sevenStevedoreReps j).val ⟨0, by decide⟩ :=
    congrArg (fun x => x.val ⟨0, by decide⟩) h
  have h1 : (sevenStevedoreReps i).val ⟨1, by decide⟩ = (sevenStevedoreReps j).val ⟨1, by decide⟩ :=
    congrArg (fun x => x.val ⟨1, by decide⟩) h
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => rfl
  | 3, 6 | 6, 3 => cases h1
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6
  | 6, 0 | 6, 1 | 6, 2 | 6, 4 | 6, 5 => cases h0

private lemma non_stably_equiv_pair :
    ∃ P₁ P₂ : RibbonPres,
      P₁.numDisks = 1 ∧ P₂.numDisks = 1 ∧
      IsConnectedRibbon P₁ ∧ IsConnectedRibbon P₂ ∧
      (∀ G : Grp, (∀ x y, G.mul x y = G.mul y x) → RepBijection P₁ P₂ G) ∧
      ¬ StableEquiv P₁ P₂ := by
  refine ⟨unknotPres, stevedorePres, rfl, rfl, unknot_connected, stevedore_connected, ?_, ?_⟩
  · intro G hcomm
    apply repBijection_same_numDisks unknotPres [stevedoreBand] G
    intro ρ
    constructor
    · intro hρ b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · rw [conj_abelian G hcomm]
        exact unknot_rep_eq G ρ hρ
      · cases hb'
    · intro hρ b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · have h01 := (connected_abelian_const stevedorePres stevedore_connected G hcomm ρ hρ ⟨1, by decide⟩).symm
        change G.mul (G.mul G.one (ρ ⟨0, by decide⟩)) (G.inv G.one) = ρ ⟨1, by decide⟩
        rw [G.one_mul, grp_inv_one, G.mul_one]
        exact h01
      · cases hb'
  · intro hse
    rcases stableEquiv_repBijection unknotPres stevedorePres hse S3Grp with ⟨fwd, bwd, _, hfb⟩
    let g : Fin 7 → Fin 6 := fun k => s3ToFin ((bwd (sevenStevedoreReps k)).val ⟨0, by decide⟩)
    rcases pigeonhole_fin 6 g with ⟨i, j, hij, hgij⟩
    have h0 : (bwd (sevenStevedoreReps i)).val ⟨0, by decide⟩ =
        (bwd (sevenStevedoreReps j)).val ⟨0, by decide⟩ := s3ToFin_inj hgij
    have hbwd_eq : bwd (sevenStevedoreReps i) = bwd (sevenStevedoreReps j) := by
      apply Subtype.ext
      funext idx
      match idx with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ =>
        have hi1 := unknot_rep_eq S3Grp (bwd (sevenStevedoreReps i)).val (bwd (sevenStevedoreReps i)).property
        have hj1 := unknot_rep_eq S3Grp (bwd (sevenStevedoreReps j)).val (bwd (sevenStevedoreReps j)).property
        exact hi1.symm.trans (h0.trans hj1)
    have hrep_eq : sevenStevedoreReps i = sevenStevedoreReps j := by
      calc
        sevenStevedoreReps i = fwd (bwd (sevenStevedoreReps i)) := (hfb _).symm
        _ = fwd (bwd (sevenStevedoreReps j)) := by rw [hbwd_eq]
        _ = sevenStevedoreReps j := hfb _
    exact hij (sevenStevedoreReps_inj hrep_eq)

end OMA.P_mo_156150

theorem OMA.solution : type_of% @OMA.S_mo_156150.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.P_mo_156150.stableEquiv_repBijection
  · exact OMA.P_mo_156150.connected_abelian_const
  · exact OMA.P_mo_156150.non_stably_equiv_pair
