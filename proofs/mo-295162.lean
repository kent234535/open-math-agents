import OMAStatements.S_mo_295162

namespace OMA.S_mo_295162

open Finset

variable {G : Type} [Group G] [Finite G]

private def Full (x : G) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∣ orderOf x

private theorem full_of_same_order {x y : G} (hx : Full x) (h : orderOf y = orderOf x) :
    Full y := fun p hp hd => h ▸ hx p hp hd

private theorem neighbor_one_iff (hG : 2 < Nat.card G) (x : G) :
    ((coprimeGraph G).neighborSet x).ncard = 1 ↔ Full x := by
  classical
  have hone : (coprimeGraph G).neighborSet (1 : G) = {1}ᶜ := by
    ext y
    change (1 ≠ y ∧ Nat.Coprime (orderOf (1 : G)) _) ↔ y ∉ ({1} : Set G)
    simp [ne_comm]
  have hcard : Nat.card G ≠ 1 := by omega
  obtain ⟨p, hp, hpG⟩ := Nat.exists_prime_and_dvd hcard
  constructor
  · intro hx
    have hx1 : x ≠ 1 := by
      intro he
      rw [he, hone, Set.ncard_compl, Set.ncard_singleton] at hx
      omega
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hx
    have hin : (1 : G) ∈ (coprimeGraph G).neighborSet x := by
      change x ≠ 1 ∧ Nat.Coprime _ (orderOf (1 : G))
      simpa using hx1
    have hz1 : z = 1 := (show (1 : G) = z by simpa [hz] using hin).symm
    intro q hq hqG
    by_contra hn
    haveI : Fact q.Prime := ⟨hq⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q hqG
    have hy1 : y ≠ (1 : G) := by
      intro he
      rw [he, orderOf_one] at hy
      exact hq.ne_one hy.symm
    have hyx : y ≠ x := by
      intro he
      exact hn (he ▸ hy.symm ▸ dvd_rfl)
    have hyadj : y ∈ (coprimeGraph G).neighborSet x :=
      ⟨hyx.symm, hy.symm ▸ (hq.coprime_iff_not_dvd.mpr hn).symm⟩
    exact hy1 (by simpa [hz, hz1] using hyadj)
  · intro hx
    have hx1 : x ≠ 1 := by
      intro he
      have h := hx p hp hpG
      rw [he, orderOf_one, Nat.dvd_one] at h
      exact hp.ne_one h
    have he : (coprimeGraph G).neighborSet x = {1} := by
      ext y
      change (x ≠ y ∧ Nat.Coprime (orderOf x) (orderOf y)) ↔ y = 1
      constructor
      · intro h
        by_contra hn
        obtain ⟨q, hq, hqy⟩ := Nat.exists_prime_and_dvd
          (fun hy => hn (orderOf_eq_one_iff.mp hy))
        exact hq.not_dvd_one ((Nat.dvd_gcd (hx q hq (hqy.trans (orderOf_dvd_natCard y))) hqy).trans
          (show Nat.gcd (orderOf x) (orderOf y) ∣ 1 from h.2 ▸ dvd_rfl))
      · rintro rfl
        simpa using hx1
    simp [he]

private noncomputable def fullElements (G : Type) [Group G] [Finite G] : Finset G := by
  classical
  letI := Fintype.ofFinite G
  exact univ.filter Full

private theorem mem_fullElements {x : G} : x ∈ fullElements G ↔ Full x := by
  classical
  simp [fullElements]

private theorem leaves_eq (hG : 2 < Nat.card G) : numLeaves G = (fullElements G).card := by
  have he : {x : G | ((coprimeGraph G).neighborSet x).ncard = 1} = ↑(fullElements G) := by
    ext x
    exact (neighbor_one_iff hG x).trans mem_fullElements.symm
  rw [numLeaves, he, Set.ncard_coe_finset]

private theorem leaves_le : numLeaves G ≤ Nat.card G := by
  have h : {x : G | ((coprimeGraph G).neighborSet x).ncard = 1} ⊆ Set.univ := Set.subset_univ _
  simpa [numLeaves] using Set.ncard_le_ncard h

private theorem one_prime (hG : 2 < Nat.card G) {p : ℕ} (hp : p.Prime) (hpG : p ∣ Nat.card G)
    (hall : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q = p) :
    numLeaves G + 1 = Nat.card G := by
  have he : {x : G | ((coprimeGraph G).neighborSet x).ncard = 1} = {1}ᶜ := by
    ext x
    change ((coprimeGraph G).neighborSet x).ncard = 1 ↔ x ≠ 1
    rw [neighbor_one_iff hG]
    constructor
    · intro h hx
      have h' := h p hp hpG
      rw [hx, orderOf_one, Nat.dvd_one] at h'
      exact hp.ne_one h'
    · intro hx q hq hqG
      have hx' : orderOf x ≠ 1 := fun hx' => hx (orderOf_eq_one_iff.mp hx')
      obtain ⟨r, hr, hrx⟩ := Nat.exists_prime_and_dvd hx'
      have hq' := hall q hq hqG
      have hr' := hall r hr (hrx.trans (orderOf_dvd_natCard x))
      simpa [hq', hr'] using hrx
  rw [numLeaves, he, Set.ncard_compl, Set.ncard_singleton]
  omega

private theorem cyc_eq_iff {x y : G} :
    Subgroup.zpowers x = Subgroup.zpowers y ↔ x ∈ Subgroup.zpowers y ∧ orderOf x = orderOf y := by
  constructor
  · intro h
    refine ⟨h ▸ Subgroup.mem_zpowers x, ?_⟩
    rw [← Nat.card_zpowers, ← Nat.card_zpowers, h]
  · rintro ⟨hm, horder⟩
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hm)
    rw [Nat.card_zpowers, Nat.card_zpowers, horder]

private noncomputable def generators (x : G) : Finset G := by
  classical
  letI := Fintype.ofFinite G
  exact univ.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers x)

private theorem mem_generators {x y : G} :
    y ∈ generators x ↔ Subgroup.zpowers y = Subgroup.zpowers x := by
  classical
  simp [generators]

private theorem generators_congr {x y : G} (h : Subgroup.zpowers x = Subgroup.zpowers y) :
    generators x = generators y := by
  ext z
  simp [mem_generators, h]

private theorem generators_card (x : G) : (generators x).card = (orderOf x).totient := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite (Subgroup.zpowers x)
  have hc := IsCyclic.card_orderOf_eq_totient (α := Subgroup.zpowers x) (d := orderOf x)
    (by rw [← Nat.card_eq_fintype_card, Nat.card_zpowers])
  rw [← hc]
  symm
  refine card_bij (fun a _ => (a : G)) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    exact mem_generators.mpr (cyc_eq_iff.mpr ⟨a.2, by simpa [Subgroup.orderOf_coe] using ha⟩)
  · intro a _ b _ h
    exact Subtype.ext h
  · intro y hy
    obtain ⟨hm, horder⟩ := cyc_eq_iff.mp (mem_generators.mp hy)
    refine ⟨⟨y, hm⟩, ?_, rfl⟩
    simpa [Subgroup.orderOf_coe] using horder

private theorem generators_subset {x : G} (hx : Full x) : generators x ⊆ fullElements G :=
  fun _ hz => mem_fullElements.mpr (full_of_same_order hx (cyc_eq_iff.mp (mem_generators.mp hz)).2)

private theorem generators_disjoint {x y : G} (h : Subgroup.zpowers x ≠ Subgroup.zpowers y) :
    Disjoint (generators x) (generators y) := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  exact h ((mem_generators.mp ha).symm.trans (mem_generators.mp hb))

private theorem order_le_four_totient {n : ℕ} (hn : 0 < n) (ht : n.totient ≤ 4) :
    n ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12} : Finset ℕ) := by
  have hpos : 0 < n.totient := Nat.totient_pos.mpr hn
  have h120 : n ∣ 120 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p a hp hd
    cases a with
    | zero => simp
    | succ a =>
        have h := (Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd hd)).trans ht
        rw [Nat.totient_prime_pow hp (Nat.succ_pos a), Nat.succ_sub_one] at h
        have hp₂ := hp.two_le
        have hpow : 0 < p ^ a := by positivity
        have hmul := Nat.le_mul_of_pos_left (p - 1) hpow
        have hp₅ : p ≤ 5 := by omega
        interval_cases p
        · have ha : a ≤ 2 := by
            by_contra! ha
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ a by omega)
            omega
          interval_cases a <;> decide
        · have ha : a = 0 := by
            by_contra hne
            have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ a by omega)
            omega
          subst a
          decide
        · exact (show ¬ Nat.Prime 4 by decide) hp |>.elim
        · have ha : a = 0 := by
            by_contra hne
            have := Nat.pow_le_pow_right (by decide : 0 < 5) (show 1 ≤ a by omega)
            omega
          subst a
          decide
  have hm := Nat.mem_divisors.mpr ⟨h120, (by decide : (120 : ℕ) ≠ 0)⟩
  rw [show Nat.divisors 120 =
      {1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120} by decide] at hm
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> first | decide | (exfalso; revert ht; decide)

private theorem small_order {x : G} (hx : Full x) (hc : (fullElements G).card ≤ 4)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpG : p ∣ Nat.card G) (hqG : q ∣ Nat.card G)
    (hpq : p ≠ q) : orderOf x = 6 ∨ orderOf x = 10 ∨ orderOf x = 12 := by
  have ht := (card_le_card (generators_subset hx)).trans hc
  rw [generators_card] at ht
  have hmem := order_le_four_totient (orderOf_pos x) ht
  let n := orderOf x
  have hpx := hx p hp hpG
  have hqx := hx q hq hqG
  change n ∈ _ at hmem
  change p ∣ n at hpx
  change q ∣ n at hqx
  change n = 6 ∨ n = 10 ∨ n = 12
  have hp' : p < n+1 := Nat.lt_succ_of_le (Nat.le_of_dvd (orderOf_pos x) hpx)
  have hq' : q < n+1 := Nat.lt_succ_of_le (Nat.le_of_dvd (orderOf_pos x) hqx)
  have hbad : ∃ p q : Fin (n+1), p.val.Prime ∧ q.val.Prime ∧
      p.val ∣ n ∧ q.val ∣ n ∧ p ≠ q :=
    ⟨⟨p, hp'⟩, ⟨q, hq'⟩, hp, hq, hpx, hqx, fun he => hpq (congrArg Fin.val he)⟩
  have hcases (m : ℕ) (hm : m ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12} : Finset ℕ))
      (hw : ∃ p q : Fin (m+1), p.val.Prime ∧ q.val.Prime ∧
        p.val ∣ m ∧ q.val ∣ m ∧ p ≠ q) : m = 6 ∨ m = 10 ∨ m = 12 := by
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; revert hw; decide)
  exact hcases n hmem hbad

private theorem totient_six : (6 : ℕ).totient = 2 := by decide
private theorem totient_ten : (10 : ℕ).totient = 4 := by decide
private theorem totient_twelve : (12 : ℕ).totient = 4 := by decide

private theorem generators_card_le {x : G} (hx : Full x) :
    (orderOf x).totient ≤ (fullElements G).card :=
  by
    rw [← generators_card]
    exact card_le_card (generators_subset hx)

private theorem two_fiber_bound {x y : G} (hx : Full x) (hy : Full y)
    (hxy : Subgroup.zpowers x ≠ Subgroup.zpowers y) :
    (orderOf x).totient + (orderOf y).totient ≤ (fullElements G).card := by
  classical
  rw [← generators_card, ← generators_card, ← card_union_of_disjoint (generators_disjoint hxy)]
  exact card_le_card (union_subset (generators_subset hx) (generators_subset hy))

private theorem order_eq_of_cyclic_eq {x y : G} (h : Subgroup.zpowers x = Subgroup.zpowers y) :
    orderOf x = orderOf y := (cyc_eq_iff.mp h).2

private theorem prime_of_dvd_six {p : ℕ} (hp : p.Prime) (hd : p ∣ 6) : p = 2 ∨ p = 3 := by
  have h := Nat.le_of_dvd (by decide : 0 < 6) hd
  interval_cases p <;> norm_num at *

private theorem prime_of_dvd_ten {p : ℕ} (hp : p.Prime) (hd : p ∣ 10) : p = 2 ∨ p = 5 := by
  have h := Nat.le_of_dvd (by decide : 0 < 10) hd
  interval_cases p <;> norm_num at *

private theorem prime_of_dvd_twelve {p : ℕ} (hp : p.Prime) (hd : p ∣ 12) : p = 2 ∨ p = 3 := by
  have h := Nat.le_of_dvd (by decide : 0 < 12) hd
  interval_cases p <;> norm_num at *

private theorem not_twelve {x : G} (hx : Full x) (hc : (fullElements G).card ≤ 4) :
    orderOf x ≠ 12 := by
  intro h
  have hy : orderOf (x^2) = 6 := by rw [orderOf_pow, h]; decide
  have hfull : Full (x^2) := by
    intro p hp hpG
    have hd := hx p hp hpG
    rw [h] at hd
    rw [hy]
    rcases prime_of_dvd_twelve hp hd with rfl | rfl <;> decide
  have hdiff : Subgroup.zpowers x ≠ Subgroup.zpowers (x^2) := by
    intro he
    have hh := order_eq_of_cyclic_eq he
    omega
  have hb := two_fiber_bound hx hfull hdiff
  rw [h, hy, totient_twelve, totient_six] at hb
  omega

private theorem one_fiber {x : G} (hx : Full x)
    (he : ∀ y : G, Full y → Subgroup.zpowers y = Subgroup.zpowers x) :
    fullElements G = generators x := by
  exact subset_antisymm
    (fun y hy => mem_generators.mpr (he y (mem_fullElements.mp hy))) (generators_subset hx)

private theorem two_six_fibers
    (hcard : (fullElements G).card = 4) (hord : ∀ x : G, Full x → orderOf x = 6) :
    ∃ x y : G, Full x ∧ Full y ∧ Subgroup.zpowers x ≠ Subgroup.zpowers y ∧
      ∀ z : G, Full z → Subgroup.zpowers z = Subgroup.zpowers x ∨
        Subgroup.zpowers z = Subgroup.zpowers y := by
  classical
  obtain ⟨x, hx'⟩ := card_pos.mp (show 0 < (fullElements G).card by omega)
  have hx := mem_fullElements.mp hx'
  obtain ⟨y, hy, hxy⟩ : ∃ y : G, Full y ∧ Subgroup.zpowers y ≠ Subgroup.zpowers x := by
    by_contra! he
    have hb := congrArg Finset.card (one_fiber hx he)
    rw [hcard, generators_card, hord x hx, totient_six] at hb
    omega
  refine ⟨x, y, hx, hy, hxy.symm, fun z hz => ?_⟩
  by_contra! h
  have hab := generators_disjoint hxy.symm
  have hdis : Disjoint (generators x ∪ generators y) (generators z) :=
    disjoint_union_left.mpr ⟨generators_disjoint h.1.symm, generators_disjoint h.2.symm⟩
  have hsub : generators x ∪ generators y ∪ generators z ⊆ fullElements G :=
    union_subset (union_subset (generators_subset hx) (generators_subset hy)) (generators_subset hz)
  have hb := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_union_of_disjoint hab,
    generators_card, generators_card, generators_card, hord x hx, hord y hy, hord z hz, hcard] at hb
  simp only [totient_six] at hb
  omega

private abbrev conjugate (g : G) (K : Subgroup G) := (MulAut.conj g).mapSubgroup K

private theorem conjugate_zpowers (g x : G) :
    conjugate g (Subgroup.zpowers x) = Subgroup.zpowers (g*x*g⁻¹) := by
  change (Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom = _
  rw [MonoidHom.map_zpowers]
  rfl

private theorem conj_order (g x : G) : orderOf (g*x*g⁻¹) = orderOf x :=
  (MulAut.conj g).orderOf_eq x

private theorem conjugate_mem_pair {x y : G}
    (hx : Full x) (hy : Full y)
    (hall : ∀ z : G, Full z → Subgroup.zpowers z = Subgroup.zpowers x ∨
      Subgroup.zpowers z = Subgroup.zpowers y) (g : G) :
    (conjugate g (Subgroup.zpowers x) = Subgroup.zpowers x ∨
      conjugate g (Subgroup.zpowers x) = Subgroup.zpowers y) ∧
    (conjugate g (Subgroup.zpowers y) = Subgroup.zpowers x ∨
      conjugate g (Subgroup.zpowers y) = Subgroup.zpowers y) := by
  simpa only [conjugate_zpowers] using
    ⟨hall _ (full_of_same_order hx (conj_order g x)),
     hall _ (full_of_same_order hy (conj_order g y))⟩

private theorem two_choice_fixed {α : Type*} {a b : α} {f : α → α}
    (hab : a ≠ b) (hinj : Function.Injective f)
    (ha : f a = a ∨ f a = b) (hb : f b = a ∨ f b = b)
    (h3 : ∀ x, f (f (f x)) = x) : f a = a ∧ f b = b := by
  rcases ha with ha | ha
  · exact ⟨ha, hb.resolve_left fun h => hab (hinj (ha.trans h.symm))⟩
  · have hb' := hb.resolve_right fun h => hab (hinj (ha.trans h.symm))
    exact (hab (by simpa [ha, hb'] using (h3 a).symm)).elim

private theorem conj_triple {g : G} (hg : g^3 = 1) (H : Subgroup G) :
    conjugate g (conjugate g (conjugate g H)) = H := by
  change ((H.map _).map _).map _ = H
  rw [Subgroup.map_map, Subgroup.map_map]
  let f := (MulAut.conj g).toMonoidHom
  have hm : (f.comp f).comp f = MonoidHom.id G := by
    ext y
    change g * (g * (g * y * g⁻¹) * g⁻¹) * g⁻¹ = y
    have hh : (g⁻¹)^3 = 1 := by rw [inv_pow, hg, inv_one]
    calc
      _ = g^3 * y * (g⁻¹)^3 := by simp [pow_succ, mul_assoc]
      _ = y := by simp [hg, hh]
  change H.map ((f.comp f).comp f) = H
  rw [hm, Subgroup.map_id]

private theorem commutes_of_norm_order {H : Subgroup G} {g x : G}
    (hg : g ∈ Subgroup.normalizer (H : Set G))
    (hx : x ∈ H) (hc : Nat.Coprime (orderOf g) (Nat.card (MulAut H))) : Commute g x := by
  let f := H.normalizerMonoidHom
  let a : Subgroup.normalizer (H : Set G) := ⟨g, hg⟩
  have hdiv := orderOf_map_dvd f a
  rw [← Subgroup.orderOf_coe] at hdiv
  change orderOf (f a) ∣ orderOf g at hdiv
  have hd := Nat.dvd_gcd hdiv (orderOf_dvd_natCard (f a))
  rw [hc.gcd_eq_one, Nat.dvd_one] at hd
  have hf : f a = 1 := orderOf_eq_one_iff.mp hd
  have h := congrArg (fun k : MulAut H => (k (⟨x, hx⟩ : H)).val) hf
  change g*x*g⁻¹ = x at h
  unfold Commute SemiconjBy
  calc
    g*x = (g*x*g⁻¹)*g := by group
    _ = x*g := by rw [h]

private theorem centralizes_two_cyclic_six {x y : G}
    (hx : Full x) (hy : Full y) (hox : orderOf x = 6) (hoy : orderOf y = 6)
    (hxy : Subgroup.zpowers x ≠ Subgroup.zpowers y)
    (hall : ∀ z : G, Full z → Subgroup.zpowers z = Subgroup.zpowers x ∨
      Subgroup.zpowers z = Subgroup.zpowers y) :
    ∀ {g z : G}, orderOf g = 3 → z ∈ Subgroup.zpowers x ∨ z ∈ Subgroup.zpowers y →
      Commute g z := by
  intro g z hg hz
  have hm := conjugate_mem_pair hx hy hall g
  have hfixed := two_choice_fixed hxy (MulAut.conj g).mapSubgroup.injective hm.1 hm.2
    (conj_triple (hg ▸ pow_orderOf_eq_one g))
  rcases hz with hz | hz
  · apply commutes_of_norm_order (Subgroup.mem_normalizer_iff_map_conj_eq.mpr hfixed.1) hz
    rw [IsCyclic.card_mulAut, Nat.card_zpowers, hox, hg]
    decide
  · apply commutes_of_norm_order (Subgroup.mem_normalizer_iff_map_conj_eq.mpr hfixed.2) hz
    rw [IsCyclic.card_mulAut, Nat.card_zpowers, hoy, hg]
    decide

private theorem unique_involution {H : Subgroup G} [IsCyclic H]
    (heven : 2 ∣ Nat.card H) {a b : G} (ha : a ∈ H) (hb : b ∈ H)
    (hoa : orderOf a = 2) (hob : orderOf b = 2) : a = b := by
  classical
  letI := Fintype.ofFinite H
  have hcard := IsCyclic.card_orderOf_eq_totient (α := H) (d := 2)
    (by rwa [← Nat.card_eq_fintype_card])
  have ht : (2 : ℕ).totient = 1 := by decide
  rw [ht] at hcard
  obtain ⟨c, hc⟩ := card_eq_one.mp hcard
  have ham : (⟨a, ha⟩ : H) ∈ univ.filter (fun a : H => orderOf a = 2) := by
    simp [Subgroup.orderOf_coe, hoa]
  have hbm : (⟨b, hb⟩ : H) ∈ univ.filter (fun a : H => orderOf a = 2) := by
    simp [Subgroup.orderOf_coe, hob]
  rw [hc, mem_singleton] at ham hbm
  exact congrArg Subtype.val (ham.trans hbm.symm)

private theorem two_six_impossible
    {x y : G} (hx : Full x) (hy : Full y) (hox : orderOf x = 6) (hoy : orderOf y = 6)
    (hxy : Subgroup.zpowers x ≠ Subgroup.zpowers y)
    (hall : ∀ z : G, Full z → Subgroup.zpowers z = Subgroup.zpowers x ∨
      Subgroup.zpowers z = Subgroup.zpowers y) : False := by
  let a := x^2
  let b := y^2
  let u := x^3
  let v := y^3
  have ha : orderOf a = 3 := by dsimp [a]; rw [orderOf_pow, hox]; decide
  have hb : orderOf b = 3 := by dsimp [b]; rw [orderOf_pow, hoy]; decide
  have hu : orderOf u = 2 := by dsimp [u]; rw [orderOf_pow, hox]; decide
  have hv : orderOf v = 2 := by dsimp [v]; rw [orderOf_pow, hoy]; decide
  have ha₀ : a ∈ Subgroup.zpowers x := Subgroup.npow_mem_zpowers x 2
  have hb₀ : b ∈ Subgroup.zpowers y := Subgroup.npow_mem_zpowers y 2
  have hu₀ : u ∈ Subgroup.zpowers x := Subgroup.npow_mem_zpowers x 3
  have hv₀ : v ∈ Subgroup.zpowers y := Subgroup.npow_mem_zpowers y 3
  have ha3 : a^3=1 := ha ▸ pow_orderOf_eq_one a
  have hb3 : b^3=1 := hb ▸ pow_orderOf_eq_one b
  have hu2 : u^2=1 := hu ▸ pow_orderOf_eq_one u
  have hv2 : v^2=1 := hv ▸ pow_orderOf_eq_one v
  have hc {g z : G} (hg : orderOf g = 3)
      (hz : z ∈ Subgroup.zpowers x ∨ z ∈ Subgroup.zpowers y) : Commute g z :=
    centralizes_two_cyclic_six hx hy hox hoy hxy hall hg hz
  have hfull {z : G} (hz : orderOf z = 6) : Full z := full_of_same_order hx (hz.trans hox.symm)
  have hxu : x = u*a^2 := by
    have h6 : x^6=1 := hox ▸ pow_orderOf_eq_one x
    dsimp [u,a]
    rw [← pow_mul, ← pow_add, show 3 + 2*2 = 6+1 by decide, pow_add, h6]
    simp
  have hyv : y = v*b^2 := by
    have h6 : y^6=1 := hoy ▸ pow_orderOf_eq_one y
    dsimp [v,b]
    rw [← pow_mul, ← pow_add, show 3 + 2*2 = 6+1 by decide, pow_add, h6]
    simp
  by_cases huv : u = v
  · have hne : a*b ≠ 1 := by
      intro h
      have hmem : b ∈ Subgroup.zpowers x := by
        have he : b = a⁻¹ := by
          calc
            b = a⁻¹ * (a*b) := by group
            _ = a⁻¹ := by rw [h,mul_one]
        exact he ▸ (Subgroup.zpowers x).inv_mem ha₀
      exact hxy ((cyc_eq_iff.mpr ⟨by
        rw [hyv, ← huv]
        exact (Subgroup.zpowers x).mul_mem hu₀ ((Subgroup.zpowers x).pow_mem hmem 2),
        hoy.trans hox.symm⟩).symm)
    have hab := hc ha (Or.inr hb₀)
    have h3 : (a*b)^3=1 := by rw [hab.mul_pow, ha3, hb3, mul_one]
    have ho : orderOf (a*b) = 3 := by
      have := orderOf_dvd_of_pow_eq_one h3
      have := Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 3) _ this
      exact this.resolve_left (fun h => hne (orderOf_eq_one_iff.mp h))
    have hcomm := (hc ha (Or.inl hu₀)).mul_left (hc hb (Or.inl hu₀))
    have hz : orderOf ((a*b)*u) = 6 := by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ho,hu]; decide), ho, hu]
    rcases hall _ (hfull hz) with h | h
    · have hm := (cyc_eq_iff.mp h).1
      have hab₀ : a*b ∈ Subgroup.zpowers x := by
        have ht := (Subgroup.zpowers x).mul_mem hm ((Subgroup.zpowers x).inv_mem hu₀)
        simpa [mul_assoc] using ht
      have hb' := (Subgroup.zpowers x).mul_mem ((Subgroup.zpowers x).inv_mem ha₀) hab₀
      apply hxy
      apply Eq.symm (cyc_eq_iff.mpr ⟨?_, hoy.trans hox.symm⟩)
      rw [hyv, ← huv]
      exact (Subgroup.zpowers x).mul_mem hu₀ ((Subgroup.zpowers x).pow_mem
        (by simpa [mul_assoc] using hb') 2)
    · have hm := (cyc_eq_iff.mp h).1
      rw [huv] at hm
      have hab₀ : a*b ∈ Subgroup.zpowers y := by
        have ht := (Subgroup.zpowers y).mul_mem hm ((Subgroup.zpowers y).inv_mem hv₀)
        simpa [mul_assoc] using ht
      have ha' := (Subgroup.zpowers y).mul_mem hab₀ ((Subgroup.zpowers y).inv_mem hb₀)
      apply hxy
      apply cyc_eq_iff.mpr
      refine ⟨?_, hox.trans hoy.symm⟩
      rw [hxu, huv]
      exact (Subgroup.zpowers y).mul_mem hv₀ ((Subgroup.zpowers y).pow_mem
        (by simpa [mul_assoc] using ha') 2)
  · have huN : u ∈ Subgroup.normalizer (Subgroup.zpowers x : Set G) :=
      (Subgroup.zpowers x).le_normalizer hu₀
    have hfixed := Subgroup.mem_normalizer_iff_map_conj_eq.mp huN
    have hm := (conjugate_mem_pair hx hy hall u).2
    have hN : u ∈ Subgroup.normalizer (Subgroup.zpowers y : Set G) :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mpr (hm.resolve_left fun h =>
        hxy ((MulAut.conj u).mapSubgroup.injective (hfixed.trans h.symm)))
    have hconj : u*v*u⁻¹ ∈ Subgroup.zpowers y := by
      have he := Subgroup.mem_normalizer_iff_map_conj_eq.mp hN
      rw [← he]
      exact ⟨v, hv₀, rfl⟩
    have hevenY : 2 ∣ Nat.card (Subgroup.zpowers y) := by rw [Nat.card_zpowers, hoy]; decide
    have heq := unique_involution hevenY hconj hv₀ ((conj_order u v).trans hv) hv
    have huvcomm : Commute u v := by
      unfold Commute SemiconjBy
      calc
        u*v = (u*v*u⁻¹)*u := by group
        _ = v*u := by rw [heq]
    let w := u*v
    have hw₂ : w^2=1 := by dsimp [w]; rw [huvcomm.mul_pow, hu2, hv2, one_mul]
    have hwne : w ≠ 1 := by
      intro h
      have huinv : u⁻¹ = u := by calc u⁻¹ = u⁻¹*(u*u) := by rw [← pow_two, hu2, mul_one]
                                       _ = u := by group
      have he : v = u⁻¹ := by
        calc
          v = u⁻¹ * w := by dsimp [w]; group
          _ = u⁻¹ := by rw [h,mul_one]
      exact huv ((he.trans huinv).symm)
    have hw : orderOf w = 2 := by
      have hd := orderOf_dvd_of_pow_eq_one hw₂
      exact (Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 2) _ hd).resolve_left
        (fun h => hwne (orderOf_eq_one_iff.mp h))
    have hac : Commute a w := (hc ha (Or.inl hu₀)).mul_right (hc ha (Or.inr hv₀))
    have hwa : orderOf (a*w) = 6 := by
      rw [hac.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha,hw]; decide), ha,hw]
    have hcube : (a*w)^3 = w := by
      rw [hac.mul_pow, ha3, one_mul, show 3=2+1 by decide, pow_add, hw₂, one_mul, pow_one]
    rcases hall _ (hfull hwa) with h | h
    · have hmem := (Subgroup.zpowers x).pow_mem (cyc_eq_iff.mp h).1 3
      rw [hcube] at hmem
      have heven : 2 ∣ Nat.card (Subgroup.zpowers x) := by rw [Nat.card_zpowers, hox]; decide
      have he := unique_involution heven hmem hu₀ hw hu
      dsimp [w] at he
      have hv1 : v=1 := by apply mul_left_cancel (a := u); simpa using he
      rw [hv1, orderOf_one] at hv
      omega
    · have hmem := (Subgroup.zpowers y).pow_mem (cyc_eq_iff.mp h).1 3
      rw [hcube] at hmem
      have he := unique_involution hevenY hmem hv₀ hw hv
      dsimp [w] at he
      have hu1 : u=1 := by apply mul_right_cancel (b := v); simpa using he
      rw [hu1, orderOf_one] at hu
      omega

private theorem inner_comm {H : Subgroup G} [IsCyclic H] {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : Commute a b := by
  letI := IsCyclic.isMulCommutative (α := H)
  exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : H) ⟨b, hb⟩)

private theorem centralizer_le_cyclic_of_ten {x : G}
    (hx : Full x) (ho : orderOf x = 10)
    (hall : ∀ z : G, Full z → Subgroup.zpowers z = Subgroup.zpowers x) :
    Subgroup.centralizer ((Subgroup.zpowers (x^2) : Subgroup G) : Set G) = Subgroup.zpowers x := by
  let H := Subgroup.zpowers x
  let U := Subgroup.zpowers (x^2)
  let C := Subgroup.centralizer (U : Set G)
  let u := x^2
  let t := x^5
  have hu : orderOf u = 5 := by dsimp [u]; rw [orderOf_pow, ho]; decide
  have ht : orderOf t = 2 := by dsimp [t]; rw [orderOf_pow, ho]; decide
  have huU : u ∈ U := Subgroup.mem_zpowers u
  have hUH : U ≤ H := Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers x 2)
  have hHC : H ≤ C := by
    intro g hg
    exact Subgroup.mem_centralizer_iff.mpr (fun y hy => (inner_comm (hUH hy) hg).eq)
  have htH : t ∈ H := Subgroup.npow_mem_zpowers x 5
  have even_mem {g : G} (hg : g ∈ C) (he : 2 ∣ orderOf g) : g ∈ H := by
    by_cases h5 : 5 ∣ orderOf g
    · have hfull : Full g := by
        intro p hp hpG
        have hd := hx p hp hpG
        rw [ho] at hd
        rcases prime_of_dvd_ten hp hd with rfl | rfl
        · exact he
        · exact h5
      exact (cyc_eq_iff.mp (hall g hfull)).1
    · have hgu : Commute g u := (show Commute u g from Subgroup.mem_centralizer_iff.mp hg u huU).symm
      have hcop : Nat.Coprime (orderOf g) (orderOf u) := by
        rw [hu, Nat.coprime_comm]
        exact (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5
      have hguo := hgu.orderOf_mul_eq_mul_orderOf_of_coprime hcop
      rw [hu] at hguo
      have hfull : Full (g*u) := by
        intro p hp hpG
        have hd := hx p hp hpG
        rw [ho] at hd
        rw [hguo]
        rcases prime_of_dvd_ten hp hd with rfl | rfl
        · exact he.trans (dvd_mul_right _ _)
        · exact dvd_mul_left _ _
      have hguH := (cyc_eq_iff.mp (hall _ hfull)).1
      simpa [mul_assoc] using H.mul_mem hguH (H.inv_mem (hUH huU))
  apply le_antisymm ?_ hHC
  intro g hg
  by_cases he : 2 ∣ orderOf g
  · exact even_mem hg he
  · have htC := hHC htH
    have hconj : g*t*g⁻¹ ∈ C := C.mul_mem (C.mul_mem hg htC) (C.inv_mem hg)
    have hconjord : orderOf (g*t*g⁻¹) = 2 := (conj_order g t).trans ht
    have hconjH := even_mem hconj (hconjord ▸ dvd_rfl)
    have hEven : 2 ∣ Nat.card H := by dsimp [H]; rw [Nat.card_zpowers, ho]; decide
    have hfix := unique_involution hEven hconjH htH hconjord ht
    have hcomm : Commute g t := by
      unfold Commute SemiconjBy
      calc
        g*t = (g*t*g⁻¹)*g := by group
        _ = t*g := by rw [hfix]
    have hcop : Nat.Coprime (orderOf g) (orderOf t) := by
      rw [ht, Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr he
    have hdiv : 2 ∣ orderOf (g*t) := by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, ht]
      exact dvd_mul_left _ _
    have hgt := even_mem (C.mul_mem hg htC) hdiv
    simpa [mul_assoc] using H.mul_mem hgt (H.inv_mem htH)

private theorem normal_five_of_unique_ten {x : G} (hx : Full x) (ho : orderOf x = 10)
    (hall : ∀ z : G, Full z → Subgroup.zpowers z = Subgroup.zpowers x) :
    ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
        Nat.card (Subgroup.centralizer (U : Set G)) = 10 := by
  let U := Subgroup.zpowers (x^2)
  refine ⟨U, ?_, ?_, ?_⟩
  · apply Subgroup.normalizer_eq_top_iff.mp
    apply top_unique
    intro g _
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change conjugate g U = U
    have hxg := full_of_same_order hx (conj_order g x)
    have hg := hall _ hxg
    have hgx := (cyc_eq_iff.mp hg).1
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hgx
    change conjugate g (Subgroup.zpowers (x^2)) = Subgroup.zpowers (x^2)
    rw [conjugate_zpowers]
    rw [show g*x^2*g⁻¹ = (g*x*g⁻¹)^2 from map_pow (MulAut.conj g) x 2]
    apply cyc_eq_iff.mpr
    refine ⟨?_, by
      change orderOf (((MulAut.conj g) x)^2) = orderOf (x^2)
      rw [← (map_pow (MulAut.conj g) x 2), MulEquiv.orderOf_eq]⟩
    rw [← hk]
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (x^k), ← zpow_mul, mul_comm]
  · dsimp [U]
    rw [Nat.card_zpowers, orderOf_pow, ho]
    decide
  · change Nat.card (Subgroup.centralizer
        ((Subgroup.zpowers (x^2) : Subgroup G) : Set G)) = 10
    rw [centralizer_le_cyclic_of_ten hx ho hall, Nat.card_zpowers, ho]

private theorem prime_of_dvd_four {p : ℕ} (hp : p.Prime) (hd : p ∣ 4) : p = 2 := by
  have h := Nat.le_of_dvd (by decide : 0 < 4) hd
  interval_cases p <;> norm_num at *

private theorem four_of_normal_five {U : Subgroup G} (hN : U.Normal) (hU : Nat.card U = 5)
    (hC : Nat.card (Subgroup.centralizer (U : Set G)) = 10) : numLeaves G = 4 := by
  classical
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  haveI : IsCyclic U := isCyclic_of_prime_card hU
  let C := Subgroup.centralizer (U : Set G)
  have hCN : 10 ∣ Nat.card G := hC ▸ C.card_subgroup_dvd_card
  have hGCard : 2 < Nat.card G := by
    have hp : 0 < Nat.card G := Nat.card_pos
    have := Nat.le_of_dvd hp hCN
    omega
  have hUC : U ≤ C := by
    intro x hx
    exact Subgroup.mem_centralizer_iff.mpr fun y hy => (inner_comm hy hx).eq
  have hUN (g : G) : g ∈ Subgroup.normalizer (U : Set G) := by
    rw [Subgroup.normalizer_eq_top_iff.mpr hN]
    trivial
  have hAut : Nat.card (MulAut U) = 4 := by
    rw [IsCyclic.card_mulAut, hU]
    decide
  have centralizes {p : ℕ} {g : G} (hg : orderOf g = p) (hc : Nat.Coprime p 4) :
      g ∈ C := by
    refine Subgroup.mem_centralizer_iff.mpr fun x hx => ?_
    exact (commutes_of_norm_order (hUN g) hx (by rw [hg,hAut]; exact hc)).symm.eq
  have hprimes {p : ℕ} (hp : p.Prime) (hpG : p ∣ Nat.card G) : p = 2 ∨ p = 5 := by
    by_cases h2 : p = 2
    · exact Or.inl h2
    · haveI : Fact p.Prime := ⟨hp⟩
      obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p hpG
      have hcop := hp.coprime_iff_not_dvd.mpr (fun h => h2 (prime_of_dvd_four hp h))
      have hgC := centralizes hg hcop
      have hh := orderOf_dvd_natCard (⟨g,hgC⟩ : C)
      rw [← Subgroup.orderOf_coe] at hh
      change orderOf g ∣ Nat.card C at hh
      rw [hg, hC] at hh
      exact prime_of_dvd_ten hp hh
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨us,hus⟩ := exists_prime_orderOf_dvd_card' (G := U) 5 (by rw [hU])
  obtain ⟨ts,hts⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 (by rw [hC]; decide)
  let u : G := us.val
  let t : G := ts.val
  have hu : orderOf u = 5 := by simpa [u, Subgroup.orderOf_coe] using hus
  have ht : orderOf t = 2 := by simpa [t, Subgroup.orderOf_coe] using hts
  have huU : u ∈ U := us.property
  have htC : t ∈ C := ts.property
  have hComm : Commute t u :=
    (show Commute u t from Subgroup.mem_centralizer_iff.mp htC u huU).symm
  let x := t*u
  have hx : orderOf x = 10 := by
    dsimp [x]
    rw [hComm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ht,hu]; decide), ht, hu]
  have hxC : x ∈ C := C.mul_mem htC (hUC huU)
  have heC : Subgroup.zpowers x = C := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxC)
    exact le_of_eq (hC.trans ((Nat.card_zpowers x).trans hx).symm)
  have hfullX : Full x := by
    intro p hp hpd
    rw [hx]
    rcases hprimes hp hpd with rfl | rfl <;> decide
  have hfive {a : G} (ha : orderOf a = 5) : a ∈ U := by
    have haC := centralizes ha (by decide)
    rw [← heC] at haC
    have hh := (orderOf_pos_iff.1 (orderOf_pos x)).mem_zpowers_iff_mem_range_orderOf.mp haC
    obtain ⟨i, -, hi⟩ : ∃ i < orderOf x, x^i=a := by simpa using hh
    have hsq : a^2 ∈ U := by
      rw [← hi, ← pow_mul]
      have htp : t^2 = 1 := ht ▸ pow_orderOf_eq_one t
      change (t*u)^(i*2) ∈ U
      rw [hComm.mul_pow, pow_mul t i 2, ← pow_mul, Nat.mul_comm i 2, pow_mul t 2 i,
        htp, one_pow, one_mul]
      exact U.pow_mem huU _
    have ha5 : a^5 = 1 := ha ▸ pow_orderOf_eq_one a
    have h3 := U.pow_mem hsq 3
    rw [← pow_mul, show (2:ℕ)*3=5+1 by decide, pow_add, ha5, one_mul, pow_one] at h3
    exact h3
  have hfullIn {g : G} (hg : Full g) : g ∈ C := by
    have h5 : 5 ∣ orderOf g := hg 5 (by decide) ((by decide : 5 ∣ 10).trans hCN)
    let a := g^(orderOf g / 5)
    have ha : orderOf a = 5 := by
      dsimp [a]
      rw [orderOf_pow_of_dvd (by
        obtain ⟨n,hn⟩ := h5
        have hpos := orderOf_pos g
        rw [hn] at hpos ⊢
        omega) (Nat.div_dvd_of_dvd h5), Nat.div_div_self h5 (ne_of_gt (orderOf_pos g))]
    have haU := hfive ha
    have hza : Subgroup.zpowers a = U := by
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr haU)
      exact le_of_eq (hU.trans ((Nat.card_zpowers a).trans ha).symm)
    change g ∈ Subgroup.centralizer (U : Set G)
    rw [← hza]
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ((Commute.refl g).pow_left (orderOf g / 5) |>.zpow_left k).eq
  have hsingle : ∀ g : G, Full g → Subgroup.zpowers g = Subgroup.zpowers x := by
    intro g hg
    have hgC := hfullIn hg
    have hd := orderOf_dvd_natCard (⟨g,hgC⟩ : C)
    rw [← Subgroup.orderOf_coe] at hd
    change orderOf g ∣ Nat.card C at hd
    rw [hC] at hd
    have h2 : 2 ∣ orderOf g := hg 2 (by decide) ((by decide : 2 ∣ 10).trans hCN)
    have h5 : 5 ∣ orderOf g := hg 5 (by decide) ((by decide : 5 ∣ 10).trans hCN)
    have hten : 10 ∣ orderOf g := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5) h2 h5
    have hgo := Nat.dvd_antisymm hd hten
    exact cyc_eq_iff.mpr ⟨heC ▸ hgC, hgo.trans hx.symm⟩
  rw [leaves_eq hGCard, one_fiber hfullX hsingle, generators_card, hx]
  decide

theorem full_solution : ∀ (G : Type) [Group G] [Finite G],
    (numLeaves G = 3 ↔ Nat.card G = 4) ∧
    (numLeaves G = 4 ↔ Nat.card G = 5 ∨
      ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
        Nat.card (Subgroup.centralizer (U : Set G)) = 10) := by
  intro G _ _
  have hsmall {d : ℕ} (hd : Nat.card G = d) (hp : d = 4 ∨ d = 5) :
      numLeaves G + 1 = Nat.card G := by
    rcases hp with rfl | rfl
    · apply one_prime (p := 2) (by omega) (by decide) (by rw [hd]; decide)
      intro q hq hqG
      exact prime_of_dvd_four hq (hd ▸ hqG)
    · apply one_prime (p := 5) (by omega) (by decide) (by rw [hd])
      intro q hq hqG
      exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ (hd ▸ hqG)).resolve_left hq.ne_one
  have classify {d : ℕ} (hd : d = 3 ∨ d = 4) (h : numLeaves G = d) :
      Nat.card G = d+1 ∨ (d=4 ∧ ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
        Nat.card (Subgroup.centralizer (U : Set G)) = 10) := by
    classical
    have hG : 2 < Nat.card G := by have := leaves_le (G := G); omega
    obtain ⟨p,hp,hpG⟩ := Nat.exists_prime_and_dvd (show Nat.card G ≠ 1 by omega)
    by_cases hsingle : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q = p
    · have := one_prime hG hp hpG hsingle
      exact Or.inl (by omega)
    · push_neg at hsingle
      obtain ⟨q,hq,hqG,hqp⟩ := hsingle
      have hcard : (fullElements G).card = d := (leaves_eq hG).symm.trans h
      have hle : (fullElements G).card ≤ 4 := by omega
      have hOrders (x : G) (hx : Full x) : orderOf x = 6 ∨ orderOf x = 10 :=
        (small_order hx hle hp hq hpG hqG hqp.symm).imp_right
          (fun hs => hs.resolve_right (not_twelve hx hle))
      by_cases ht : ∃ x : G, Full x ∧ orderOf x = 10
      · obtain ⟨x,hx,hxo⟩ := ht
        have hb := generators_card_le hx
        rw [hxo, hcard, totient_ten] at hb
        have hd4 : d = 4 := by omega
        have hUnique (y : G) (hy : Full y) : Subgroup.zpowers y = Subgroup.zpowers x := by
          by_contra hne
          have hb := two_fiber_bound hx hy (fun h => hne h.symm)
          rw [hxo, hcard, hd4] at hb
          rcases hOrders y hy with hh | hh <;> rw [hh] at hb <;>
            simp only [totient_six, totient_ten] at hb <;> omega
        exact Or.inr ⟨hd4, normal_five_of_unique_ten hx hxo hUnique⟩
      · have hO (x : G) (hx : Full x) : orderOf x = 6 :=
          (hOrders x hx).resolve_right (fun ho => ht ⟨x,hx,ho⟩)
        exfalso
        rcases hd with rfl | rfl
        · obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < (fullElements G).card by omega)
          have hx := mem_fullElements.mp hx'
          have hUnique (y : G) (hy : Full y) : Subgroup.zpowers y = Subgroup.zpowers x := by
            by_contra hne
            have hb := two_fiber_bound hx hy (fun h => hne h.symm)
            rw [hcard, hO x hx, hO y hy, totient_six] at hb
            omega
          have he := congrArg Finset.card (one_fiber hx hUnique)
          rw [hcard, generators_card, hO x hx, totient_six] at he
          omega
        · obtain ⟨x,y,hx,hy,hne,hall⟩ := two_six_fibers hcard hO
          exact two_six_impossible hx hy (hO x hx) (hO y hy) hne hall
  constructor
  · constructor
    · intro h
      rcases classify (d := 3) (Or.inl rfl) h with h | h <;> omega
    · intro h
      have := hsmall h (Or.inl rfl)
      omega
  · constructor
    · intro h
      rcases classify (d := 4) (Or.inr rfl) h with h | h
      · exact Or.inl h
      · exact Or.inr h.2
    · intro h
      rcases h with h | ⟨U,hN,hU,hC⟩
      · have := hsmall h (Or.inr rfl)
        omega
      · exact four_of_normal_five hN hU hC

end OMA.S_mo_295162

theorem OMA.solution : type_of% @OMA.S_mo_295162.main :=
  OMA.S_mo_295162.full_solution
