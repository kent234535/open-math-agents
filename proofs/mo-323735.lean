import OMAStatements.S_mo_323735

open OMA.S_mo_323735

theorem OMA.solution : type_of% @OMA.S_mo_323735.main := by
  classical
  intro m n k d p h select pick cap hc hj huniform hcap
  have hpart1 : ∀ f, Embeds p h f ↔ ∀ i, stageOK p h f i := by
    intro f
    constructor
    · rintro ⟨hinj, htag, harcs⟩ i
      refine ⟨htag i, fun j hji heq => (ne_of_lt hji) (hinj heq), fun j _ key => ?_⟩
      exact ⟨harcs j i key, harcs i j key⟩
    · intro hok
      refine ⟨?_, fun i => (hok i).1, fun i j key => ?_⟩
      · intro i j hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact absurd hij ((hok j).2.1 i hlt)
        · rfl
        · exact absurd hij.symm ((hok i).2.1 j hgt)
      · rcases le_total i j with hij | hji
        · exact ((hok j).2.2 i hij key).1
        · exact ((hok i).2.2 j hji key).2
  have hpart2 : ∀ f ∈ embeddings p h,
      (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) = d ^ m := by
    intro f hf
    have hemb : Embeds p h f := (Finset.mem_filter.mp hf).2
    have hmem_pool : ∀ i : Fin m, f i ∈ pool p h f i (select f i) := by
      intro i
      rw [pool, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hemb.2.1 i, ?_⟩
      have hji := hj f i
      cases hs : select f i with
      | tagOnly => trivial
      | loopAt key =>
        rw [hs] at hji
        exact lt_of_lt_of_le hji (hemb.2.2 i i key)
      | fromEarlier j key =>
        rw [hs] at hji
        exact lt_of_lt_of_le hji.2 (hemb.2.2 j i key)
      | toEarlier j key =>
        rw [hs] at hji
        exact lt_of_lt_of_le hji.2 (hemb.2.2 i j key)
    rw [traces, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
    calc ∏ i : Fin m, (tickets pick f i).card * (pool p h f i (select f i)).card
        = ∏ _i : Fin m, d := by
          refine Finset.prod_congr rfl fun i _ => ?_
          exact huniform f i (f i) (hmem_pool i)
      _ = d ^ m := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpart3 : (∑ f ∈ embeddings p h,
      (traces pick f).card * (∏ i, (pool p h f i (select f i)).card)) =
      (embeddings p h).card * d ^ m := by
    calc ∑ f ∈ embeddings p h, (traces pick f).card * (∏ i, (pool p h f i (select f i)).card)
        = ∑ _f ∈ embeddings p h, d ^ m := Finset.sum_congr rfl hpart2
      _ = (embeddings p h).card * d ^ m := by rw [Finset.sum_const, smul_eq_mul]
  have hdisj : Set.PairwiseDisjoint (embeddings p h : Set (Fin m → Fin n)) (traces pick) := by
    intro f _ g _ hfg
    change Disjoint (traces pick f) (traces pick g)
    rw [Finset.disjoint_left]
    intro z hzf hzg
    apply hfg
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hprefix : ∀ j, j < i → f j = g j := fun j hji => ih j hji
      have hpf : pick f i (z i) = some (f i) :=
        (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hzf) i)).2
      have hpg : pick g i (z i) = some (g i) :=
        (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hzg) i)).2
      have hceq : pick f i (z i) = pick g i (z i) := hc f g i hprefix (z i)
      have hsome : some (f i) = some (g i) := hpf.symm.trans (hceq.trans hpg)
      exact Option.some.inj hsome
  refine ⟨hpart1, hpart2, hpart3, ?_⟩
  rw [← hpart3, Finset.card_biUnion hdisj, Finset.sum_mul]
  refine Finset.sum_le_sum fun f _ => ?_
  refine Nat.mul_le_mul_left _ ?_
  exact Finset.prod_le_prod' fun i _ => hcap f i
