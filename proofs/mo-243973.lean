import OMAStatements.S_mo_243973

namespace OMA.P_mo_243973

open OMA.S_mo_243973

-- ============================================================================
-- Part 1: General Pullback / Composition Theorem for Valuation Subrings
-- ============================================================================

private theorem isUnit_subring_iff {K : Type*} [Field K] {V : Subring K} (x : V) :
    IsUnit x ↔ (x : K) ≠ 0 ∧ (x : K)⁻¹ ∈ V := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : ((u : V) : K) * ((u⁻¹ : Vˣ) : K) = 1 := by
      have h : (u : V) * (u⁻¹ : Vˣ) = 1 := u.mul_inv
      exact congrArg Subtype.val h
    have hx0 : ((u : V) : K) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      exact zero_ne_one hmul
    have hinv : ((u : V) : K)⁻¹ = ((u⁻¹ : Vˣ) : K) := by
      apply inv_eq_of_mul_eq_one_right hmul
    exact ⟨hx0, hinv ▸ (u⁻¹ : Vˣ).1.2⟩
  · rintro ⟨hx0, hinv⟩
    refine ⟨⟨x, ⟨(x : K)⁻¹, hinv⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      exact mul_inv_cancel₀ hx0
    · apply Subtype.ext
      exact inv_mul_cancel₀ hx0

private theorem pullback_isValSubring {K k : Type*} [Field K] [Field k]
    (V : Subring K) (π : V →+* k) (W : Subring k)
    (hV : IsValSubring V) (hπ : IsResidueMap V π) (hW : IsValSubring W) :
    IsValSubring (pullbackSubring V π W) := by
  intro x
  by_cases hxV : x ∈ V
  · by_cases hWx : π ⟨x, hxV⟩ ∈ W
    · exact Or.inl ⟨hxV, hWx⟩
    · right
      rcases hW (π ⟨x, hxV⟩) with h | hinvW
      · exact absurd h hWx
      · have hne0 : π ⟨x, hxV⟩ ≠ 0 := fun h0 => hWx (h0 ▸ W.zero_mem)
        have hu : IsUnit (⟨x, hxV⟩ : V) := by
          by_contra hnu
          exact hne0 ((hπ.2 ⟨x, hxV⟩).mpr hnu)
        obtain ⟨hx0, hxinvV⟩ := (isUnit_subring_iff ⟨x, hxV⟩).mp hu
        refine ⟨hxinvV, ?_⟩
        have hmul : π ⟨x, hxV⟩ * π ⟨x⁻¹, hxinvV⟩ = 1 := by
          rw [← map_mul]
          have h1 : (⟨x, hxV⟩ : V) * ⟨x⁻¹, hxinvV⟩ = 1 := by
            apply Subtype.ext
            exact mul_inv_cancel₀ hx0
          rw [h1, map_one]
        have hpiinv : π ⟨x⁻¹, hxinvV⟩ = (π ⟨x, hxV⟩)⁻¹ :=
          eq_inv_of_mul_eq_one_right hmul
        rw [hpiinv]
        exact hinvW
  · right
    rcases hV x with h | hxinvV
    · exact absurd h hxV
    · refine ⟨hxinvV, ?_⟩
      have hnu : ¬ IsUnit (⟨x⁻¹, hxinvV⟩ : V) := by
        intro hu
        obtain ⟨_, hinv2⟩ := (isUnit_subring_iff ⟨x⁻¹, hxinvV⟩).mp hu
        rw [inv_inv] at hinv2
        exact hxV hinv2
      rw [(hπ.2 ⟨x⁻¹, hxinvV⟩).mpr hnu]
      exact W.zero_mem

private def pullbackProj {K k : Type*} [Field K] [Field k]
    (V : Subring K) (π : V →+* k) (W : Subring k) :
    pullbackSubring V π W →+* W where
  toFun x := ⟨π ⟨x.1, x.2.1⟩, x.2.2⟩
  map_one' := by
    apply Subtype.ext
    show π ⟨1, V.one_mem⟩ = 1
    exact map_one π
  map_mul' x y := by
    apply Subtype.ext
    show π (⟨x.1, x.2.1⟩ * ⟨y.1, y.2.1⟩) = π ⟨x.1, x.2.1⟩ * π ⟨y.1, y.2.1⟩
    exact map_mul π _ _
  map_zero' := by
    apply Subtype.ext
    show π ⟨0, V.zero_mem⟩ = 0
    exact map_zero π
  map_add' x y := by
    apply Subtype.ext
    show π (⟨x.1, x.2.1⟩ + ⟨y.1, y.2.1⟩) = π ⟨x.1, x.2.1⟩ + π ⟨y.1, y.2.1⟩
    exact map_add π _ _

private theorem pullbackProj_surj {K k : Type*} [Field K] [Field k]
    (V : Subring K) (π : V →+* k) (W : Subring k)
    (hπ : IsResidueMap V π) :
    Function.Surjective (pullbackProj V π W) := by
  intro w
  obtain ⟨v, hv⟩ := hπ.1 w.1
  refine ⟨⟨v.1, v.2, hv.symm ▸ w.2⟩, ?_⟩
  apply Subtype.ext
  exact hv

private theorem pullback_residueMap {K k k' : Type*} [Field K] [Field k] [Field k']
    (V : Subring K) (π : V →+* k) (W : Subring k) (πW : W →+* k')
    (hπ : IsResidueMap V π) (hπW : IsResidueMap W πW) :
    IsResidueMap (pullbackSubring V π W) (πW.comp (pullbackProj V π W)) := by
  constructor
  · exact hπW.1.comp (pullbackProj_surj V π W hπ)
  · intro x
    change πW (pullbackProj V π W x) = 0 ↔ ¬ IsUnit x
    rw [hπW.2]
    constructor
    · intro hnu hu
      exact hnu (hu.map (pullbackProj V π W))
    · intro hnu huW
      apply hnu
      obtain ⟨hw0, hwinv⟩ := (isUnit_subring_iff (pullbackProj V π W x)).mp huW
      have hne0 : π ⟨x.1, x.2.1⟩ ≠ 0 := hw0
      have huV : IsUnit (⟨x.1, x.2.1⟩ : V) := by
        by_contra hnuV
        exact hne0 ((hπ.2 ⟨x.1, x.2.1⟩).mpr hnuV)
      obtain ⟨hx0, hxinvV⟩ := (isUnit_subring_iff ⟨x.1, x.2.1⟩).mp huV
      apply (isUnit_subring_iff x).mpr
      refine ⟨hx0, hxinvV, ?_⟩
      have hmul : π ⟨x.1, x.2.1⟩ * π ⟨x.1⁻¹, hxinvV⟩ = 1 := by
        rw [← map_mul]
        have h1 : (⟨x.1, x.2.1⟩ : V) * ⟨x.1⁻¹, hxinvV⟩ = 1 := by
          apply Subtype.ext
          exact mul_inv_cancel₀ hx0
        rw [h1, map_one]
      have hpiinv : π ⟨x.1⁻¹, hxinvV⟩ = (π ⟨x.1, x.2.1⟩)⁻¹ :=
        eq_inv_of_mul_eq_one_right hmul
      rw [hpiinv]
      exact hwinv

private theorem comap_strictMono_of_surj {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) {Q₁ Q₂ : Ideal S} (h : Q₁ < Q₂) :
    Ideal.comap f Q₁ < Ideal.comap f Q₂ := by
  refine lt_of_le_of_ne (Ideal.comap_mono h.le) ?_
  intro heq
  apply h.ne
  apply le_antisymm h.le
  intro y hy
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ Ideal.comap f Q₂ := hy
  rw [← heq] at hx
  exact hx

private theorem pullback_ker_gt_bot {K k : Type*} [Field K] [Field k]
    (V : Subring K) (π : V →+* k) (W : Subring k)
    (hπ : IsResidueMap V π) (hdimV : HasDim1 V) :
    (⊥ : Ideal (pullbackSubring V π W)) < RingHom.ker (pullbackProj V π W) := by
  obtain ⟨P₁, hP₁, hbotP₁, _⟩ := hdimV
  have hne : P₁ ≠ ⊥ := hbotP₁.ne'
  have hex : ∃ a : V, a ∈ P₁ ∧ a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext a
    simp only [Ideal.mem_bot]
    exact ⟨hall a, fun h => h ▸ P₁.zero_mem⟩
  obtain ⟨a, haP₁, ha0⟩ := hex
  have hnu : ¬ IsUnit a := fun hu => hP₁.ne_top (Ideal.eq_top_of_isUnit_mem P₁ haP₁ hu)
  have hpa : π a = 0 := (hπ.2 a).mpr hnu
  have haR : a.1 ∈ pullbackSubring V π W := ⟨a.2, hpa.symm ▸ W.zero_mem⟩
  refine lt_of_le_of_ne bot_le ?_
  intro heq
  have hmem : (⟨a.1, haR⟩ : pullbackSubring V π W) ∈ RingHom.ker (pullbackProj V π W) := by
    rw [RingHom.mem_ker]
    apply Subtype.ext
    exact hpa
  rw [← heq, Ideal.mem_bot] at hmem
  exact ha0 (Subtype.ext (congrArg (Subtype.val : pullbackSubring V π W → K) hmem))

private theorem pullback_prime_classify {K k : Type*} [Field K] [Field k]
    (V : Subring K) (π : V →+* k) (W : Subring k)
    (hπ : IsResidueMap V π) (hW : IsValSubring W) (hdimV : HasDim1 V)
    (P : Ideal (pullbackSubring V π W)) (hP : P.IsPrime) :
    P = ⊥ ∨ ∃ Q : Ideal W, Q.IsPrime ∧ P = Ideal.comap (pullbackProj V π W) Q := by
  let R := pullbackSubring V π W
  let f : R →+* W := pullbackProj V π W
  let M : Ideal R := RingHom.ker f
  have hfsurj : Function.Surjective f := pullbackProj_surj V π W hπ
  by_cases hMP : M ≤ P
  · right
    refine ⟨Ideal.map f P, ?_, ?_⟩
    · have hcomap : Ideal.comap f (Ideal.map f P) = P := by
        ext x
        constructor
        · intro hx
          change f x ∈ Ideal.map f P at hx
          rw [Ideal.mem_map_iff_of_surjective f hfsurj] at hx
          obtain ⟨y, hyP, hfy⟩ := hx
          have hsub : x - y ∈ M := by
            change f (x - y) = 0
            rw [map_sub, hfy, sub_self]
          have hxy : (x - y) + y ∈ P := P.add_mem (hMP hsub) hyP
          simpa using hxy
        · intro hx
          exact Ideal.mem_map_of_mem f hx
      constructor
      · intro htop
        apply hP.ne_top
        rw [← hcomap, htop, Ideal.comap_top]
      · intro a b hab
        obtain ⟨x, rfl⟩ := hfsurj a
        obtain ⟨y, rfl⟩ := hfsurj b
        have hxy : x * y ∈ P := by
          rw [← hcomap]
          change f (x * y) ∈ Ideal.map f P
          rw [map_mul]
          exact hab
        rcases hP.mem_or_mem hxy with hx | hy
        · exact Or.inl (Ideal.mem_map_of_mem f hx)
        · exact Or.inr (Ideal.mem_map_of_mem f hy)
    · ext x
      constructor
      · intro hx
        exact Ideal.mem_map_of_mem f hx
      · intro hx
        change f x ∈ Ideal.map f P at hx
        rw [Ideal.mem_map_iff_of_surjective f hfsurj] at hx
        obtain ⟨y, hyP, hfy⟩ := hx
        have hsub : x - y ∈ M := by
          change f (x - y) = 0
          rw [map_sub, hfy, sub_self]
        have hxy : (x - y) + y ∈ P := P.add_mem (hMP hsub) hyP
        simpa using hxy
  · left
    -- Pick a ∈ M \ P
    have hexA : ∃ a : R, a ∈ M ∧ a ∉ P := by
      by_contra hall
      push Not at hall
      exact hMP hall
    obtain ⟨a, haM, haP⟩ := hexA
    -- Step 1: P ≤ M
    have hPM : P ≤ M := by
      intro x hxP
      by_contra hxM
      have hne0 : π ⟨x.1, x.2.1⟩ ≠ 0 := fun h0 => hxM (Subtype.ext h0)
      have huV : IsUnit (⟨x.1, x.2.1⟩ : V) := by
        by_contra hnuV
        exact hne0 ((hπ.2 ⟨x.1, x.2.1⟩).mpr hnuV)
      obtain ⟨hx0, hxinvV⟩ := (isUnit_subring_iff ⟨x.1, x.2.1⟩).mp huV
      have haxV : a.1 * x.1⁻¹ ∈ V := V.mul_mem a.2.1 hxinvV
      have hpa : π ⟨a.1, a.2.1⟩ = 0 := congrArg Subtype.val haM
      have haxW : π ⟨a.1 * x.1⁻¹, haxV⟩ ∈ W := by
        have hmul : (⟨a.1 * x.1⁻¹, haxV⟩ : V) = ⟨a.1, a.2.1⟩ * ⟨x.1⁻¹, hxinvV⟩ := rfl
        rw [hmul, map_mul, hpa, zero_mul]
        exact W.zero_mem
      let c : R := ⟨a.1 * x.1⁻¹, haxV, haxW⟩
      have hca : c * x = a := by
        apply Subtype.ext
        change a.1 * x.1⁻¹ * x.1 = a.1
        rw [inv_mul_cancel_right₀ hx0]
      exact haP (hca ▸ P.mul_mem_left c hxP)
    -- Helper: every v : V can be scaled into R by some s : R \ M
    have hclear : ∀ v : V, ∃ s : R, s ∉ M ∧ (s.1 * v.1 ∈ R) := by
      intro v
      by_cases hvR : v.1 ∈ R
      · refine ⟨1, ?_, ?_⟩
        · intro h1M
          have h10 : (1 : W) = 0 := by
            have h := congrArg Subtype.val h1M
            change π 1 = 0 at h
            rw [map_one] at h
            exact Subtype.ext h
          exact one_ne_zero h10
        · simpa using hvR
      · have hnvW : π v ∉ W := fun h => hvR ⟨v.2, h⟩
        rcases hW (π v) with h | hinvW
        · exact absurd h hnvW
        · have hne0 : π v ≠ 0 := fun h0 => hnvW (h0 ▸ W.zero_mem)
          have huV : IsUnit v := by
            by_contra hnuV
            exact hne0 ((hπ.2 v).mpr hnuV)
          obtain ⟨hv0, hvinvV⟩ := (isUnit_subring_iff v).mp huV
          have hmul : π v * π ⟨v.1⁻¹, hvinvV⟩ = 1 := by
            rw [← map_mul]
            have h1 : v * ⟨v.1⁻¹, hvinvV⟩ = 1 := by
              apply Subtype.ext
              exact mul_inv_cancel₀ hv0
            rw [h1, map_one]
          have hpiinv : π ⟨v.1⁻¹, hvinvV⟩ = (π v)⁻¹ := eq_inv_of_mul_eq_one_right hmul
          let s : R := ⟨v.1⁻¹, hvinvV, hpiinv ▸ hinvW⟩
          refine ⟨s, ?_, ?_⟩
          · intro hsM
            have h0 : (π v)⁻¹ = 0 := by
              have h := congrArg Subtype.val hsM
              exact hpiinv ▸ h
            exact inv_ne_zero hne0 h0
          · have h1 : s.1 * v.1 = 1 := inv_mul_cancel₀ hv0
            rw [h1]
            exact R.one_mem
    -- Step 2: M is prime (since W is a domain)
    have hMprime : M.IsPrime := RingHom.ker_isPrime f
    -- Step 3: Extend P to a prime ideal PV of V
    let PV : Ideal V :=
      { carrier := {v : V | ∃ s : R, s ∉ M ∧ ∃ x : R, x ∈ P ∧ s.1 * v.1 = x.1}
        zero_mem' := by
          refine ⟨1, ?_, 0, P.zero_mem, by simp⟩
          intro h1
          exact hMprime.ne_top (Ideal.eq_top_of_isUnit_mem M h1 isUnit_one)
        add_mem' := by
          rintro u v ⟨s₁, hs₁, x₁, hx₁, h₁⟩ ⟨s₂, hs₂, x₂, hx₂, h₂⟩
          refine ⟨s₁ * s₂, fun h => (hMprime.mem_or_mem h).elim hs₁ hs₂,
            s₂ * x₁ + s₁ * x₂, P.add_mem (P.mul_mem_left s₂ hx₁) (P.mul_mem_left s₁ hx₂), ?_⟩
          change (s₁.1 * s₂.1) * (u.1 + v.1) = s₂.1 * x₁.1 + s₁.1 * x₂.1
          rw [mul_add]
          have t1 : s₁.1 * s₂.1 * u.1 = s₂.1 * x₁.1 := by rw [← h₁]; ring
          have t2 : s₁.1 * s₂.1 * v.1 = s₁.1 * x₂.1 := by rw [← h₂]; ring
          rw [t1, t2]
        smul_mem' := by
          rintro c v ⟨s, hs, x, hx, hxv⟩
          obtain ⟨sc, hsc, hscR⟩ := hclear c
          refine ⟨sc * s, fun h => (hMprime.mem_or_mem h).elim hsc hs,
            ⟨sc.1 * c.1, hscR⟩ * x, P.mul_mem_left _ hx, ?_⟩
          change (sc.1 * s.1) * (c.1 * v.1) = (sc.1 * c.1) * x.1
          rw [← hxv]
          ring }
    have hPVprime : PV.IsPrime := by
      constructor
      · intro htop
        have h1 : (1 : V) ∈ PV := htop ▸ Submodule.mem_top
        obtain ⟨s, hs, x, hx, hsx⟩ := h1
        have hseq : s = x := Subtype.ext (by simpa using hsx)
        exact hs (hPM (hseq ▸ hx))
      · intro u v huv
        obtain ⟨s, hs, x, hx, hsuv⟩ := huv
        obtain ⟨su, hsu, hsuR⟩ := hclear u
        obtain ⟨sv, hsv, hsvR⟩ := hclear v
        let ru : R := ⟨su.1 * u.1, hsuR⟩
        let rv : R := ⟨sv.1 * v.1, hsvR⟩
        have hprod : s * (ru * rv) = (su * sv) * x := by
          apply Subtype.ext
          change s.1 * ((su.1 * u.1) * (sv.1 * v.1)) = (su.1 * sv.1) * x.1
          rw [← hsuv, Subring.coe_mul]
          ring
        have hmemP : s * (ru * rv) ∈ P := hprod ▸ P.mul_mem_left (su * sv) hx
        rcases hP.mem_or_mem hmemP with hsP | hruvP
        · exact absurd (hPM hsP) hs
        · rcases hP.mem_or_mem hruvP with hruP | hrvP
          · exact Or.inl ⟨su, hsu, ru, hruP, rfl⟩
          · exact Or.inr ⟨sv, hsv, rv, hrvP, rfl⟩
    -- Step 4: a ∈ V is NOT in PV, whereas any nonzero prime of V contains a
    obtain ⟨P₁, hP₁, hbotP₁, hallV⟩ := hdimV
    have haPV : (⟨a.1, a.2.1⟩ : V) ∉ PV := by
      rintro ⟨s, hs, x, hx, hsa⟩
      have hmul : s * a = x := Subtype.ext hsa
      rcases hP.mem_or_mem (hmul ▸ hx) with hsP | haP'
      · exact hs (hPM hsP)
      · exact haP haP'
    have hPVbot : PV = ⊥ := by
      rcases hallV PV hPVprime with h | h
      · exact h
      · exfalso
        apply haPV
        rw [h]
        -- Since HasDim1 V, P₁ is the maximal ideal = nonunits V, and a is a nonunit of V
        have hpa : π ⟨a.1, a.2.1⟩ = 0 := congrArg Subtype.val haM
        have hnuA : ¬ IsUnit (⟨a.1, a.2.1⟩ : V) := (hπ.2 ⟨a.1, a.2.1⟩).mp hpa
        -- Every nonunit of V belongs to some maximal ideal, which must be P₁
        obtain ⟨m, hmMax, haMem⟩ := Ideal.exists_le_maximal (Ideal.span {(⟨a.1, a.2.1⟩ : V)})
          (Ideal.span_singleton_ne_top hnuA)
        have hmEq : m = P₁ := by
          rcases hallV m hmMax.isPrime with hm0 | hm1
          · exfalso
            have h0 : (⟨a.1, a.2.1⟩ : V) = 0 := by
              have hmem : (⟨a.1, a.2.1⟩ : V) ∈ (⊥ : Ideal V) := hm0 ▸ haMem (Ideal.subset_span rfl)
              exact Ideal.mem_bot.mp hmem
            have ha0 : a = 0 := Subtype.ext (congrArg (Subtype.val : V → K) h0)
            exact haP (ha0 ▸ P.zero_mem)
          · exact hm1
        exact hmEq ▸ haMem (Ideal.subset_span rfl)
    -- Step 5: P = ⊥
    ext x
    simp only [Ideal.mem_bot]
    refine ⟨fun hx => ?_, fun h => h ▸ P.zero_mem⟩
    have hxPV : (⟨x.1, x.2.1⟩ : V) ∈ PV := by
      refine ⟨1, ?_, x, hx, by simp⟩
      intro h1
      exact hMprime.ne_top (Ideal.eq_top_of_isUnit_mem M h1 isUnit_one)
    rw [hPVbot, Ideal.mem_bot] at hxPV
    exact Subtype.ext (congrArg (Subtype.val : V → K) hxPV)

private theorem pullback_dim2 {K k : Type*} [Field K] [Field k]
    (V : Subring K) (π : V →+* k) (W : Subring k)
    (hπ : IsResidueMap V π) (hW : IsValSubring W)
    (hdimV : HasDim1 V) (hdimW : HasDim1 W) :
    HasDim2 (pullbackSubring V π W) := by
  obtain ⟨Q₁, hQ₁, hbotQ₁, hallW⟩ := hdimW
  let f := pullbackProj V π W
  have hf := pullbackProj_surj V π W hπ
  refine ⟨Ideal.comap f ⊥, Ideal.comap f Q₁, RingHom.ker_isPrime f,
    Ideal.comap_isPrime f Q₁, pullback_ker_gt_bot V π W hπ hdimV,
    comap_strictMono_of_surj f hf hbotQ₁, ?_⟩
  intro P hP
  rcases pullback_prime_classify V π W hπ hW hdimV P hP with rfl | ⟨Q, hQ, rfl⟩
  · exact Or.inl rfl
  · rcases hallW Q hQ with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private theorem pullback_dim3 {K k : Type*} [Field K] [Field k]
    (V : Subring K) (π : V →+* k) (W : Subring k)
    (hπ : IsResidueMap V π) (hW : IsValSubring W)
    (hdimV : HasDim1 V) (hdimW : HasDim2 W) :
    HasDim3 (pullbackSubring V π W) := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hbotQ₁, hQ₁Q₂, hallW⟩ := hdimW
  let f := pullbackProj V π W
  have hf := pullbackProj_surj V π W hπ
  refine ⟨Ideal.comap f ⊥, Ideal.comap f Q₁, Ideal.comap f Q₂,
    RingHom.ker_isPrime f, Ideal.comap_isPrime f Q₁, Ideal.comap_isPrime f Q₂,
    pullback_ker_gt_bot V π W hπ hdimV,
    comap_strictMono_of_surj f hf hbotQ₁,
    comap_strictMono_of_surj f hf hQ₁Q₂, ?_⟩
  intro P hP
  rcases pullback_prime_classify V π W hπ hW hdimV P hP with rfl | ⟨Q, hQ, rfl⟩
  · exact Or.inl rfl
  · rcases hallW Q hQ with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

-- ============================================================================
-- Reusable DVR / Uniformizer Helper
-- ============================================================================

private structure HasUniformizer {K : Type*} [Field K] (V : Subring K) (t : V) : Prop where
  t_ne_zero : t ≠ 0
  t_not_unit : ¬ IsUnit t
  factor : ∀ x : V, x ≠ 0 → ∃ (n : Nat) (u : V), IsUnit u ∧ x = t ^ n * u

private theorem hasDim1_of_uniformizer {K : Type*} [Field K] {V : Subring K} {t : V}
    (ht : HasUniformizer V t) : HasDim1 V := by
  let M : Ideal V := Ideal.span {t}
  have hMprime : M.IsPrime := by
    constructor
    · exact Ideal.span_singleton_ne_top ht.t_not_unit
    · intro a b hab
      by_cases ha : a = 0
      · exact Or.inl (ha ▸ M.zero_mem)
      by_cases hb : b = 0
      · exact Or.inr (hb ▸ M.zero_mem)
      obtain ⟨na, ua, hua, rfl⟩ := ht.factor a ha
      obtain ⟨nb, ub, hub, rfl⟩ := ht.factor b hb
      cases na with
      | zero =>
        cases nb with
        | zero =>
          exfalso
          simp only [pow_zero, one_mul] at hab
          exact Ideal.span_singleton_ne_top ht.t_not_unit
            (Ideal.eq_top_of_isUnit_mem M hab (hua.mul hub))
        | succ nb' =>
          right
          rw [pow_succ']
          exact M.mul_mem_right _ (M.mul_mem_right _ (Ideal.subset_span rfl))
      | succ na' =>
        left
        rw [pow_succ']
        exact M.mul_mem_right _ (M.mul_mem_right _ (Ideal.subset_span rfl))
  refine ⟨M, hMprime, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le ?_
    intro heq
    have ht0 : t ∈ (⊥ : Ideal V) := heq ▸ Ideal.subset_span rfl
    exact ht.t_ne_zero (Ideal.mem_bot.mp ht0)
  · intro P hP
    by_cases hP0 : P = ⊥
    · exact Or.inl hP0
    · right
      have hex : ∃ x : V, x ∈ P ∧ x ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hP0
        ext x
        simp only [Ideal.mem_bot]
        exact ⟨hall x, fun h => h ▸ P.zero_mem⟩
      obtain ⟨x, hxP, hx0⟩ := hex
      obtain ⟨n, u, hu, rfl⟩ := ht.factor x hx0
      have htP : t ∈ P := by
        cases n with
        | zero =>
          simp only [pow_zero, one_mul] at hxP
          exact absurd (Ideal.eq_top_of_isUnit_mem P hxP hu) hP.ne_top
        | succ n' =>
          rcases hP.mem_or_mem hxP with htn | huP
          · exact hP.mem_of_pow_mem (n' + 1) htn
          · exact absurd (Ideal.eq_top_of_isUnit_mem P huP hu) hP.ne_top
      apply le_antisymm
      · intro y hyP
        by_cases hy0 : y = 0
        · exact hy0 ▸ M.zero_mem
        · obtain ⟨m, v, hv, rfl⟩ := ht.factor y hy0
          cases m with
          | zero =>
            simp only [pow_zero, one_mul] at hyP
            exact absurd (Ideal.eq_top_of_isUnit_mem P hyP hv) hP.ne_top
          | succ m' =>
            rw [pow_succ']
            exact M.mul_mem_right _ (M.mul_mem_right _ (Ideal.subset_span rfl))
      · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr htP)

-- ============================================================================
-- Part 2: 1-D and 2-D Valuation Rings on F(X) and 𝔽_p(X, Y)
-- ============================================================================

private theorem poly_factor_X {F : Type*} [Field F] (p : Polynomial F) (hp : p ≠ 0) :
    ∃ (n : Nat) (p₀ : Polynomial F), p₀.coeff 0 ≠ 0 ∧ p = Polynomial.X ^ n * p₀ := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases h0 : p.coeff 0 ≠ 0
    · exact ⟨0, p, h0, by simp⟩
    · push Not at h0
      have hdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr h0
      obtain ⟨q, rfl⟩ := hdvd
      have hq0 : q ≠ 0 := right_ne_zero_of_mul hp
      have hdeg : q.natDegree < d := by
        rw [← hn, Polynomial.natDegree_X_mul hq0]
        exact Nat.lt_succ_self _
      obtain ⟨n, p₀, hp₀, hqeq⟩ := ih q.natDegree hdeg q hq0 rfl
      refine ⟨n + 1, p₀, hp₀, ?_⟩
      rw [hqeq, pow_succ', mul_assoc]

private theorem valSubringAtZero_props (F : Type*) [Field F] :
    IsValSubring (valSubringAtZero F) ∧
    HasDim1 (valSubringAtZero F) ∧
    ∃ π : valSubringAtZero F →+* F, IsResidueMap (valSubringAtZero F) π := by
  have hinj : Function.Injective (algebraMap (Polynomial F) (RatFunc F)) :=
    IsFractionRing.injective (Polynomial F) (RatFunc F)
  have hVal : IsValSubring (valSubringAtZero F) := by
    intro f
    by_cases hf0 : f = 0
    · exact Or.inl (hf0 ▸ (valSubringAtZero F).zero_mem)
    · obtain ⟨p, q, hq0, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial F) f
      have hp0 : p ≠ 0 := by
        intro hp
        apply hf0
        simp [hp]
      obtain ⟨a, p₀, hp₀, rfl⟩ := poly_factor_X p hp0
      obtain ⟨b, q₀, hq₀, rfl⟩ := poly_factor_X q (nonZeroDivisors.ne_zero hq0)
      have hX0 : algebraMap (Polynomial F) (RatFunc F) Polynomial.X ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr Polynomial.X_ne_zero
      by_cases hab : b ≤ a
      · left
        refine ⟨Polynomial.X ^ (a - b) * p₀, q₀, hq₀, ?_⟩
        rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
        have hpow : (algebraMap (Polynomial F) (RatFunc F) Polynomial.X) ^ a =
            (algebraMap (Polynomial F) (RatFunc F) Polynomial.X) ^ b *
              (algebraMap (Polynomial F) (RatFunc F) Polynomial.X) ^ (a - b) := by
          rw [← pow_add, Nat.add_sub_cancel' hab]
        rw [hpow, mul_assoc]
        exact mul_div_mul_left _ _ (pow_ne_zero b hX0)
      · right
        have hba : a ≤ b := Nat.le_of_not_ge hab
        refine ⟨Polynomial.X ^ (b - a) * q₀, p₀, hp₀, ?_⟩
        rw [inv_div, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
        have hpow : (algebraMap (Polynomial F) (RatFunc F) Polynomial.X) ^ b =
            (algebraMap (Polynomial F) (RatFunc F) Polynomial.X) ^ a *
              (algebraMap (Polynomial F) (RatFunc F) Polynomial.X) ^ (b - a) := by
          rw [← pow_add, Nat.add_sub_cancel' hba]
        rw [hpow, mul_assoc]
        exact mul_div_mul_left _ _ (pow_ne_zero a hX0)
  -- Uniformizer t = X
  let t : valSubringAtZero F :=
    ⟨algebraMap (Polynomial F) (RatFunc F) Polynomial.X,
      ⟨Polynomial.X, 1, by simp, by simp⟩⟩
  have ht_unif : HasUniformizer (valSubringAtZero F) t := by
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have hX : algebraMap (Polynomial F) (RatFunc F) Polynomial.X = 0 := congrArg Subtype.val h0
      exact Polynomial.X_ne_zero ((map_eq_zero_iff _ hinj).mp hX)
    · intro hu
      obtain ⟨_, hinv⟩ := (isUnit_subring_iff t).mp hu
      obtain ⟨p, q, hq0, heq⟩ := hinv
      have hX0 : algebraMap (Polynomial F) (RatFunc F) Polynomial.X ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr Polynomial.X_ne_zero
      have hqne0 : algebraMap (Polynomial F) (RatFunc F) q ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr (fun h => hq0 (by simp [h]))
      have hmul : algebraMap (Polynomial F) (RatFunc F) q =
          algebraMap (Polynomial F) (RatFunc F) (Polynomial.X * p) := by
        have h1 : (algebraMap (Polynomial F) (RatFunc F) Polynomial.X)⁻¹ *
            algebraMap (Polynomial F) (RatFunc F) Polynomial.X = 1 := inv_mul_cancel₀ hX0
        have h2 : algebraMap (Polynomial F) (RatFunc F) p /
            algebraMap (Polynomial F) (RatFunc F) q *
            algebraMap (Polynomial F) (RatFunc F) Polynomial.X = 1 := by
          rw [← heq]; exact h1
        have h3 : algebraMap (Polynomial F) (RatFunc F) p *
            algebraMap (Polynomial F) (RatFunc F) Polynomial.X =
            algebraMap (Polynomial F) (RatFunc F) q := by
          rw [div_mul_eq_mul_div, div_eq_iff hqne0, one_mul] at h2
          exact h2
        rw [map_mul, mul_comm]
        exact h3.symm
      have hpoly : q = Polynomial.X * p := hinj hmul
      have hc0 : q.coeff 0 = 0 := by rw [hpoly, Polynomial.mul_coeff_zero]; simp
      exact hq0 hc0
    · intro x hx0
      obtain ⟨p, q, hq0, hxeq⟩ := x.2
      have hp0 : p ≠ 0 := by
        intro hp
        apply hx0
        apply Subtype.ext
        rw [hxeq, hp, map_zero, zero_div]; rfl
      obtain ⟨n, p₀, hp₀, rfl⟩ := poly_factor_X p hp0
      let u : valSubringAtZero F :=
        ⟨algebraMap (Polynomial F) (RatFunc F) p₀ / algebraMap (Polynomial F) (RatFunc F) q,
          ⟨p₀, q, hq0, rfl⟩⟩
      have hu : IsUnit u := by
        apply (isUnit_subring_iff u).mpr
        have hp₀0 : algebraMap (Polynomial F) (RatFunc F) p₀ ≠ 0 :=
          (map_ne_zero_iff _ hinj).mpr (fun h => hp₀ (by simp [h]))
        have hq0' : algebraMap (Polynomial F) (RatFunc F) q ≠ 0 :=
          (map_ne_zero_iff _ hinj).mpr (fun h => hq0 (by simp [h]))
        refine ⟨div_ne_zero hp₀0 hq0', ?_⟩
        refine ⟨q, p₀, hp₀, ?_⟩
        exact inv_div _ _
      refine ⟨n, u, hu, ?_⟩
      apply Subtype.ext
      show x.1 = (algebraMap (Polynomial F) (RatFunc F) Polynomial.X) ^ n *
        (algebraMap (Polynomial F) (RatFunc F) p₀ / algebraMap (Polynomial F) (RatFunc F) q)
      rw [hxeq, map_mul, map_pow, mul_div_assoc]
  -- Residue map π(p / q) = p(0) / q(0)
  have hwell : ∀ (p₁ q₁ p₂ q₂ : Polynomial F),
      q₁.coeff 0 ≠ 0 → q₂.coeff 0 ≠ 0 →
      algebraMap (Polynomial F) (RatFunc F) p₁ / algebraMap (Polynomial F) (RatFunc F) q₁ =
      algebraMap (Polynomial F) (RatFunc F) p₂ / algebraMap (Polynomial F) (RatFunc F) q₂ →
      p₁.coeff 0 / q₁.coeff 0 = p₂.coeff 0 / q₂.coeff 0 := by
    intro p₁ q₁ p₂ q₂ hq₁ hq₂ heq
    have ha₁ : algebraMap (Polynomial F) (RatFunc F) q₁ ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (fun h => hq₁ (by simp [h]))
    have ha₂ : algebraMap (Polynomial F) (RatFunc F) q₂ ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (fun h => hq₂ (by simp [h]))
    have hmul : algebraMap (Polynomial F) (RatFunc F) (p₁ * q₂) =
        algebraMap (Polynomial F) (RatFunc F) (p₂ * q₁) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff ha₁ ha₂).mp heq
    have hpoly : p₁ * q₂ = p₂ * q₁ := hinj hmul
    have hc : (p₁ * q₂).coeff 0 = (p₂ * q₁).coeff 0 := congrArg (fun r => r.coeff 0) hpoly
    rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero] at hc
    exact (div_eq_div_iff hq₁ hq₂).mpr hc
  let πFun : valSubringAtZero F → F := fun x =>
    (Classical.choose x.2).coeff 0 / (Classical.choose (Classical.choose_spec x.2)).coeff 0
  have hπEval : ∀ (x : valSubringAtZero F) (p q : Polynomial F),
      q.coeff 0 ≠ 0 →
      x.1 = algebraMap (Polynomial F) (RatFunc F) p / algebraMap (Polynomial F) (RatFunc F) q →
      πFun x = p.coeff 0 / q.coeff 0 := by
    intro x p q hq hxeq
    have hspec := Classical.choose_spec (Classical.choose_spec x.2)
    exact hwell _ _ p q hspec.1 hq (hspec.2.symm.trans hxeq)
  let π : valSubringAtZero F →+* F :=
    { toFun := πFun
      map_one' := by
        rw [hπEval 1 1 1 (by simp) (by simp)]
        simp
      map_mul' := by
        intro x y
        obtain ⟨p₁, q₁, hq₁, hx⟩ := x.2
        obtain ⟨p₂, q₂, hq₂, hy⟩ := y.2
        rw [hπEval x p₁ q₁ hq₁ hx, hπEval y p₂ q₂ hq₂ hy]
        have hxy : (x * y).1 = algebraMap (Polynomial F) (RatFunc F) (p₁ * p₂) /
            algebraMap (Polynomial F) (RatFunc F) (q₁ * q₂) := by
          change x.1 * y.1 = _
          rw [hx, hy, map_mul, map_mul, div_mul_div_comm]
        rw [hπEval (x * y) (p₁ * p₂) (q₁ * q₂)
          (by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hq₁ hq₂) hxy,
          Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, div_mul_div_comm]
      map_zero' := by
        rw [hπEval 0 0 1 (by simp) (by simp)]
        simp
      map_add' := by
        intro x y
        obtain ⟨p₁, q₁, hq₁, hx⟩ := x.2
        obtain ⟨p₂, q₂, hq₂, hy⟩ := y.2
        rw [hπEval x p₁ q₁ hq₁ hx, hπEval y p₂ q₂ hq₂ hy]
        have ha₁ : algebraMap (Polynomial F) (RatFunc F) q₁ ≠ 0 :=
          (map_ne_zero_iff _ hinj).mpr (fun h => hq₁ (by simp [h]))
        have ha₂ : algebraMap (Polynomial F) (RatFunc F) q₂ ≠ 0 :=
          (map_ne_zero_iff _ hinj).mpr (fun h => hq₂ (by simp [h]))
        have hxy : (x + y).1 = algebraMap (Polynomial F) (RatFunc F) (p₁ * q₂ + p₂ * q₁) /
            algebraMap (Polynomial F) (RatFunc F) (q₁ * q₂) := by
          change x.1 + y.1 = _
          rw [hx, hy, div_add_div _ _ ha₁ ha₂, map_add, map_mul, map_mul, map_mul,
            mul_comm (algebraMap (Polynomial F) (RatFunc F) q₁)]
        rw [hπEval (x + y) (p₁ * q₂ + p₂ * q₁) (q₁ * q₂)
          (by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hq₁ hq₂) hxy,
          Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
          Polynomial.mul_coeff_zero, div_add_div _ _ hq₁ hq₂]
        ring }
  have hπRes : IsResidueMap (valSubringAtZero F) π := by
    constructor
    · intro c
      refine ⟨⟨algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c),
        ⟨Polynomial.C c, 1, by simp, by simp⟩⟩, ?_⟩
      change πFun _ = c
      rw [hπEval _ (Polynomial.C c) 1 (by simp) (by simp)]
      simp
    · intro x
      obtain ⟨p, q, hq0, hx⟩ := x.2
      change πFun x = 0 ↔ ¬ IsUnit x
      rw [hπEval x p q hq0 hx, div_eq_zero_iff]
      simp only [hq0, or_false]
      constructor
      · intro hp0 hu
        obtain ⟨hx0, hinv⟩ := (isUnit_subring_iff x).mp hu
        have hmul : (x * ⟨x.1⁻¹, hinv⟩).1 = 1 := mul_inv_cancel₀ hx0
        have hpi1 : πFun (x * ⟨x.1⁻¹, hinv⟩) = 1 := by
          rw [hπEval _ 1 1 (by simp) (by simp [hmul])]
          simp
        have hpi0 : πFun (x * ⟨x.1⁻¹, hinv⟩) = 0 := by
          change π (x * ⟨x.1⁻¹, hinv⟩) = 0
          rw [map_mul]
          change πFun x * πFun ⟨x.1⁻¹, hinv⟩ = 0
          rw [hπEval x p q hq0 hx, hp0, zero_div, zero_mul]
        exact zero_ne_one (hpi0.symm.trans hpi1)
      · intro hnu
        by_contra hp0
        apply hnu
        apply (isUnit_subring_iff x).mpr
        have hap : algebraMap (Polynomial F) (RatFunc F) p ≠ 0 :=
          (map_ne_zero_iff _ hinj).mpr (fun h => hp0 (by simp [h]))
        have haq : algebraMap (Polynomial F) (RatFunc F) q ≠ 0 :=
          (map_ne_zero_iff _ hinj).mpr (fun h => hq0 (by simp [h]))
        refine ⟨hx ▸ div_ne_zero hap haq, ?_⟩
        refine ⟨q, p, hp0, ?_⟩
        rw [hx, inv_div]
  exact ⟨hVal, hasDim1_of_uniformizer ht_unif, π, hπRes⟩

private theorem fp_xy_val_rings (p : Nat) [Fact p.Prime] :
    (∃ V₁ : Subring (RatFunc (RatFunc (ZMod p))),
      IsValSubring V₁ ∧ HasDim1 V₁ ∧
      ∃ π₁ : V₁ →+* RatFunc (ZMod p), IsResidueMap V₁ π₁) ∧
    (∃ V₂ : Subring (RatFunc (RatFunc (ZMod p))),
      IsValSubring V₂ ∧ HasDim2 V₂ ∧
      ∃ π₂ : V₂ →+* ZMod p, IsResidueMap V₂ π₂) := by
  obtain ⟨hV₁, hdim₁, π₁, hπ₁⟩ := valSubringAtZero_props (RatFunc (ZMod p))
  obtain ⟨hW, hdimW, πW, hπW⟩ := valSubringAtZero_props (ZMod p)
  refine ⟨⟨valSubringAtZero (RatFunc (ZMod p)), hV₁, hdim₁, π₁, hπ₁⟩, ?_⟩
  refine ⟨pullbackSubring (valSubringAtZero (RatFunc (ZMod p))) π₁ (valSubringAtZero (ZMod p)),
    pullback_isValSubring _ π₁ _ hV₁ hπ₁ hW,
    pullback_dim2 _ π₁ _ hπ₁ hW hdim₁ hdimW,
    πW.comp (pullbackProj _ π₁ _),
    pullback_residueMap _ π₁ _ πW hπ₁ hπW⟩

-- ============================================================================
-- Part 3: p-adic Valuation on ℚ and Gauss Extensions to ℚ(X, Y)
-- ============================================================================

private theorem nat_factor_prime (p : Nat) (hp : p.Prime) :
    ∀ m : Nat, m ≠ 0 → ∃ (k r : Nat), ¬ p ∣ r ∧ m = p ^ k * r := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm0
    by_cases hdvd : p ∣ m
    · obtain ⟨q, rfl⟩ := hdvd
      have hq0 : q ≠ 0 := right_ne_zero_of_mul hm0
      have hlt : q < p * q := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hq0) hp.one_lt
      obtain ⟨k, r, hnr, hqeq⟩ := ih q hlt hq0
      refine ⟨k + 1, r, hnr, ?_⟩
      rw [hqeq, pow_succ', mul_assoc]
    · exact ⟨0, m, hdvd, by simp⟩

private theorem int_factor_prime (p : Nat) (hp : p.Prime) (z : ℤ) (hz : z ≠ 0) :
    ∃ (k : Nat) (r : ℤ), ¬ (p : ℤ) ∣ r ∧ z = (p : ℤ) ^ k * r := by
  have hna : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  obtain ⟨k, r, hnr, hnaeq⟩ := nat_factor_prime p hp z.natAbs hna
  rcases Int.natAbs_eq z with hpos | hneg
  · refine ⟨k, (r : ℤ), ?_, ?_⟩
    · intro hd
      exact hnr (Int.ofNat_dvd.mp hd)
    · rw [hpos, hnaeq, Nat.cast_mul, Nat.cast_pow]
  · refine ⟨k, -(r : ℤ), ?_, ?_⟩
    · intro hd
      exact hnr (Int.ofNat_dvd.mp (dvd_neg.mp hd))
    · rw [hneg, hnaeq, Nat.cast_mul, Nat.cast_pow, mul_neg]

private theorem padicSubring_props (p : Nat) [Fact p.Prime] :
    IsValSubring (padicSubring p) ∧ HasDim1 (padicSubring p) ∧
    (∃ t : padicSubring p, HasUniformizer (padicSubring p) t) ∧
    ∃ π₀ : padicSubring p →+* ZMod p, IsResidueMap (padicSubring p) π₀ := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  -- Uniformizer t = p
  let t : padicSubring p := ⟨(p : ℚ), by
    change ¬ p ∣ ((p : ℚ)).den
    simp [hp.not_dvd_one]⟩
  have hfactor : ∀ x : padicSubring p, x ≠ 0 →
      ∃ (n : Nat) (u : padicSubring p), IsUnit u ∧ x = t ^ n * u := by
    intro x hx0
    have hq0 : x.1 ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hnum0 : x.1.num ≠ 0 := Rat.num_ne_zero.mpr hq0
    obtain ⟨n, r, hnr, hnumeq⟩ := int_factor_prime p hp x.1.num hnum0
    have hden_ndvd : ¬ p ∣ x.1.den := x.2
    let uq : ℚ := (r : ℚ) / (x.1.den : ℚ)
    have huq_mem : uq ∈ padicSubring p := by
      intro hdvd
      have huq_eq : uq = Rat.divInt r x.1.den := by
        rw [Rat.divInt_eq_div]; simp [uq]
      have hd : uq.den ∣ x.1.den := by
        rw [huq_eq]
        exact Int.ofNat_dvd.mp (Rat.den_dvd r x.1.den)
      exact hden_ndvd (dvd_trans hdvd hd)
    have huq_inv_mem : uq⁻¹ ∈ padicSubring p := by
      have hr0 : r ≠ 0 := fun h => hnr (h ▸ dvd_zero _)
      intro hdvd
      have h1 : uq⁻¹ = (x.1.den : ℚ) * ((r : ℚ))⁻¹ := by
        simp [uq, div_eq_mul_inv]
      have h2 : (uq⁻¹).den ∣ (x.1.den : ℚ).den * ((r : ℚ)⁻¹).den := h1 ▸ Rat.mul_den_dvd _ _
      have h3 : ((x.1.den : ℚ)).den = 1 := Rat.den_natCast x.1.den
      rw [h3, one_mul] at h2
      have h4 : ((r : ℚ)⁻¹).den ∣ r.natAbs := by
        have hinv_eq : (r : ℚ)⁻¹ = Rat.divInt 1 r := by
          rw [Rat.divInt_eq_div, Int.cast_one, one_div]
        rw [hinv_eq]
        exact Int.natCast_dvd.mp (Rat.den_dvd 1 r)
      have h5 : p ∣ r.natAbs := dvd_trans hdvd (dvd_trans h2 h4)
      exact hnr (Int.natCast_dvd.mpr h5)
    let u : padicSubring p := ⟨uq, huq_mem⟩
    have hu_unit : IsUnit u := by
      apply (isUnit_subring_iff u).mpr
      have hr0 : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h => hnr (h ▸ dvd_zero _))
      have hd0 : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
      exact ⟨div_ne_zero hr0 hd0, huq_inv_mem⟩
    refine ⟨n, u, hu_unit, ?_⟩
    apply Subtype.ext
    show x.1 = (p : ℚ) ^ n * ((r : ℚ) / (x.1.den : ℚ))
    conv_lhs => rw [← Rat.num_div_den x.1]
    rw [hnumeq, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_div_assoc]
  have ht_unif : HasUniformizer (padicSubring p) t := by
    refine ⟨?_, ?_, hfactor⟩
    · intro h0
      exact hp0 (congrArg Subtype.val h0)
    · intro hu
      obtain ⟨_, hinv⟩ := (isUnit_subring_iff t).mp hu
      set q := (p : ℚ)⁻¹
      have hqd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hqeq : (q.num : ℚ) / (q.den : ℚ) = 1 / (p : ℚ) := by
        rw [Rat.num_div_den, one_div]
      have hmulQ : (q.num : ℚ) * (p : ℚ) = 1 * (q.den : ℚ) :=
        (div_eq_div_iff hqd0 hp0).mp hqeq
      have hmulZ : q.num * (p : ℤ) = (q.den : ℤ) := by
        have h1 : (q.num : ℚ) * (p : ℚ) = (q.den : ℚ) := by simpa using hmulQ
        exact_mod_cast h1
      have hdvd : (p : ℤ) ∣ (q.den : ℤ) := ⟨q.num, by rw [mul_comm]; exact hmulZ.symm⟩
      exact hinv (Int.ofNat_dvd.mp hdvd)
  have hVal : IsValSubring (padicSubring p) := by
    intro q
    by_cases hq : q ∈ padicSubring p
    · exact Or.inl hq
    · right
      have hq : p ∣ q.den := Classical.not_not.mp hq
      intro hdiv
      have hq0 : q ≠ 0 := by
        intro h0
        rw [h0] at hq
        exact hp.not_dvd_one hq
      have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
      have hinv_den : (q⁻¹).den ∣ q.num.natAbs := by
        have h1 : q⁻¹ = (q.den : ℚ) / (q.num : ℚ) := by
          conv_lhs => rw [← Rat.num_div_den q]
          rw [inv_div]
        have h2 : q⁻¹ = Rat.divInt q.den q.num := by
          rw [Rat.divInt_eq_div]; exact h1
        rw [h2]
        exact Int.natCast_dvd.mp (Rat.den_dvd q.den q.num)
      have hp_num : p ∣ q.num.natAbs := dvd_trans hdiv hinv_den
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_num hq)
  -- Residue map π₀ : ℤ_{(p)} →+* ZMod p
  have hden_ne : ∀ q : padicSubring p, ((q.1.den : ℕ) : ZMod p) ≠ 0 := by
    intro q h0
    exact q.2 ((ZMod.natCast_eq_zero_iff q.1.den p).mp h0)
  have hrat_eval : ∀ (q : padicSubring p) (a : ℤ) (b : ℕ),
      ¬ p ∣ b → q.1 = (a : ℚ) / (b : ℚ) →
      (q.1.num : ZMod p) / (q.1.den : ZMod p) = (a : ZMod p) / (b : ZMod p) := by
    intro q a b hnb heq
    have hbd0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hnb (h ▸ dvd_zero _))
    have hqd0 : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.1.den_nz
    have hmulQ : (q.1.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.1.den : ℚ) := by
      have h1 : (q.1.num : ℚ) / (q.1.den : ℚ) = (a : ℚ) / (b : ℚ) :=
        (Rat.num_div_den q.1).trans heq
      exact (div_eq_div_iff hqd0 hbd0).mp h1
    have hmulZ : q.1.num * (b : ℤ) = a * (q.1.den : ℤ) := by
      exact_mod_cast hmulQ
    have hmulF : (q.1.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.1.den : ZMod p) := by
      have h := congrArg (Int.cast : ℤ → ZMod p) hmulZ
      simpa using h
    have hbF : (b : ZMod p) ≠ 0 := fun h => hnb ((ZMod.natCast_eq_zero_iff b p).mp h)
    exact (div_eq_div_iff (hden_ne q) hbF).mpr hmulF
  let π₀ : padicSubring p →+* ZMod p :=
    { toFun := fun q => (q.1.num : ZMod p) / (q.1.den : ZMod p)
      map_one' := by simp
      map_mul' := by
        intro x y
        have hxy : (x * y).1 = ((x.1.num * y.1.num : ℤ) : ℚ) / ((x.1.den * y.1.den : ℕ) : ℚ) := by
          change x.1 * y.1 = _
          conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
          rw [div_mul_div_comm]
          push_cast; rfl
        have hnd : ¬ p ∣ (x.1.den * y.1.den) := fun h => (hp.dvd_mul.mp h).elim x.2 y.2
        rw [hrat_eval (x * y) (x.1.num * y.1.num) (x.1.den * y.1.den) hnd hxy]
        push_cast
        exact (div_mul_div_comm _ _ _ _).symm
      map_zero' := by simp
      map_add' := by
        intro x y
        have hxd0 : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
        have hyd0 : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.1.den_nz
        have hxy : (x + y).1 =
            ((x.1.num * (y.1.den : ℤ) + y.1.num * (x.1.den : ℤ) : ℤ) : ℚ) /
            ((x.1.den * y.1.den : ℕ) : ℚ) := by
          change x.1 + y.1 = _
          conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
          rw [div_add_div _ _ hxd0 hyd0]
          push_cast; ring
        have hnd : ¬ p ∣ (x.1.den * y.1.den) := fun h => (hp.dvd_mul.mp h).elim x.2 y.2
        rw [hrat_eval (x + y) (x.1.num * y.1.den + y.1.num * x.1.den) (x.1.den * y.1.den) hnd hxy]
        push_cast
        rw [div_add_div _ _ (hden_ne x) (hden_ne y), mul_comm (x.1.den : ZMod p) (y.1.num : ZMod p)] }
  have hπ₀ : IsResidueMap (padicSubring p) π₀ := by
    constructor
    · intro z
      let n : ℕ := z.val
      refine ⟨⟨(n : ℚ), by
        change ¬ p ∣ (n : ℚ).den
        rw [Rat.den_natCast]
        exact hp.not_dvd_one⟩, ?_⟩
      change (((n : ℚ).num : ZMod p) / ((n : ℚ).den : ZMod p)) = z
      rw [Rat.den_natCast, Rat.num_natCast]
      simp [n]
    · intro x
      change (x.1.num : ZMod p) / (x.1.den : ZMod p) = 0 ↔ ¬ IsUnit x
      rw [div_eq_zero_iff]
      simp only [hden_ne x, or_false]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · intro hdvd hu
        obtain ⟨hx0, hinv⟩ := (isUnit_subring_iff x).mp hu
        have hnum0 : x.1.num ≠ 0 := Rat.num_ne_zero.mpr hx0
        have hinv_eq : (x.1)⁻¹ = (x.1.den : ℚ) / (x.1.num : ℚ) := by
          conv_lhs => rw [← Rat.num_div_den x.1]
          rw [inv_div]
        have h1 : (x.1.num : ℚ) * (x.1)⁻¹ = (x.1.den : ℚ) := by
          rw [hinv_eq, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hnum0)]
        have hden_dvd : (p : ℤ) ∣ x.1.den := by
          obtain ⟨m, hm⟩ := hdvd
          have h2 : (p : ℚ) * ((m : ℚ) * (x.1)⁻¹) = (x.1.den : ℚ) := by
            rw [← mul_assoc, ← Int.cast_natCast, ← Int.cast_mul, ← hm, h1]
          have hmem : (m : ℚ) * (x.1)⁻¹ ∈ padicSubring p :=
            (padicSubring p).mul_mem (by change ¬ p ∣ (m : ℚ).den; simp [hp.not_dvd_one]) hinv
          -- Wait: p * q = x.den with q ∈ ℤ_(p), so p ∣ x.den
          set q := (m : ℚ) * (x.1)⁻¹
          have hqnum : (p : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) = (x.1.den : ℚ) := by
            rw [Rat.num_div_den, h2]
          have hqd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
          have hmulZ : (p : ℤ) * q.num = (x.1.den : ℤ) * (q.den : ℤ) := by
            have h3 : (p : ℚ) * (q.num : ℚ) = (x.1.den : ℚ) * (q.den : ℚ) := by
              rw [← mul_div_assoc] at hqnum
              exact (div_eq_iff hqd0).mp hqnum
            exact_mod_cast h3
          have hd : (p : ℤ) ∣ (x.1.den : ℤ) * (q.den : ℤ) := ⟨q.num, hmulZ.symm⟩
          have hdNat : p ∣ x.1.den * q.den := Int.ofNat_dvd.mp (by simpa using hd)
          rcases hp.dvd_mul.mp hdNat with h | h
          · exact Int.ofNat_dvd.mpr h
          · exact absurd h hmem
        exact x.2 (Int.ofNat_dvd.mp hden_dvd)
      · intro hnu
        by_contra hndvd
        apply hnu
        have hnum0 : x.1.num ≠ 0 := fun h => hndvd (h ▸ dvd_zero _)
        have hx0 : x.1 ≠ 0 := Rat.num_ne_zero.mp hnum0
        apply (isUnit_subring_iff x).mpr
        refine ⟨hx0, ?_⟩
        intro hdvd
        have hinv_den : (x.1⁻¹).den ∣ x.1.num.natAbs := by
          have h1 : x.1⁻¹ = Rat.divInt x.1.den x.1.num := by
            rw [Rat.divInt_eq_div]
            conv_lhs => rw [← Rat.num_div_den x.1]
            rw [inv_div]
            simp
          rw [h1]
          exact Int.natCast_dvd.mp (Rat.den_dvd x.1.den x.1.num)
        have hpn : p ∣ x.1.num.natAbs := dvd_trans hdvd hinv_den
        exact hndvd (Int.natCast_dvd.mpr hpn)
  exact ⟨hVal, hasDim1_of_uniformizer ht_unif, ⟨t, ht_unif⟩, π₀, hπ₀⟩

-- ============================================================================
-- Reusable Gauss Extension of a DVR (V ⊆ K, t, π : V →+* k) to RatFunc K
-- ============================================================================

private theorem gauss_denom_ne_zero {K k : Type*} [Field K] [Field k]
    {V : Subring K} {π : V →+* k} {Q : Polynomial V} (hQ : Polynomial.map π Q ≠ 0) :
    algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q) ≠ 0 := by
  have hinjK : Function.Injective (algebraMap (Polynomial K) (RatFunc K)) :=
    IsFractionRing.injective (Polynomial K) (RatFunc K)
  have hinjV : Function.Injective (Polynomial.map V.subtype) :=
    Polynomial.map_injective V.subtype Subtype.val_injective
  have hQ0 : Q ≠ 0 := fun h => hQ (by rw [h, Polynomial.map_zero])
  have hmap0 : Polynomial.map V.subtype Q ≠ 0 := by
    intro h
    apply hQ0
    exact hinjV (by rw [h, Polynomial.map_zero])
  exact (map_ne_zero_iff _ hinjK).mpr hmap0

private noncomputable def gaussSubring {K k : Type*} [Field K] [Field k]
    (V : Subring K) (π : V →+* k) : Subring (RatFunc K) where
  carrier := {f : RatFunc K | ∃ (P Q : Polynomial V), Polynomial.map π Q ≠ 0 ∧
    f = algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P) /
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q)}
  mul_mem' := by
    rintro a b ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
    refine ⟨P₁ * P₂, Q₁ * Q₂, ?_, ?_⟩
    · rw [Polynomial.map_mul]
      exact mul_ne_zero hQ₁ hQ₂
    · rw [Polynomial.map_mul, Polynomial.map_mul, map_mul, map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
    refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, ?_, ?_⟩
    · rw [Polynomial.map_mul]
      exact mul_ne_zero hQ₁ hQ₂
    · have ha₁ : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₁) ≠ 0 :=
        gauss_denom_ne_zero hQ₁
      have ha₂ : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₂) ≠ 0 :=
        gauss_denom_ne_zero hQ₂
      rw [div_add_div _ _ ha₁ ha₂, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul, map_add, map_mul, map_mul, map_mul,
        mul_comm (algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₁))]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨P, Q, hQ, rfl⟩
    refine ⟨-P, Q, hQ, ?_⟩
    rw [Polynomial.map_neg, map_neg, neg_div]

private theorem gaussSubring_const_mem {K k : Type*} [Field K] [Field k]
    (V : Subring K) (π : V →+* k) (v : V) :
    algebraMap K (RatFunc K) v ∈ gaussSubring V π := by
  refine ⟨Polynomial.C v, 1, by simp, ?_⟩
  rw [Polynomial.map_C, Polynomial.map_one, map_one, div_one]
  exact IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) v

private theorem clear_denom_poly {K : Type*} [Field K] {V : Subring K} {t : V}
    (hV : IsValSubring V) (ht : HasUniformizer V t) (P : Polynomial K) :
    ∃ (N : Nat) (P₁ : Polynomial V),
      Polynomial.C ((t : K) ^ N) * P = Polynomial.map V.subtype P₁ := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨N₁, P₁, hP₁⟩ := ihp
    obtain ⟨N₂, Q₁, hQ₁⟩ := ihq
    refine ⟨N₁ + N₂, Polynomial.C (t ^ N₂) * P₁ + Polynomial.C (t ^ N₁) * Q₁, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, ← hP₁, ← hQ₁, mul_add, pow_add, map_mul]
    have h1 : Polynomial.C ((t : K) ^ N₁) * Polynomial.C ((t : K) ^ N₂) * p =
        Polynomial.C (V.subtype (t ^ N₂)) * (Polynomial.C ((t : K) ^ N₁) * p) := by
      simp only [Subring.coe_subtype, SubmonoidClass.coe_pow]; ring
    have h2 : Polynomial.C ((t : K) ^ N₁) * Polynomial.C ((t : K) ^ N₂) * q =
        Polynomial.C (V.subtype (t ^ N₁)) * (Polynomial.C ((t : K) ^ N₂) * q) := by
      simp only [Subring.coe_subtype, SubmonoidClass.coe_pow]; ring
    rw [h1, h2]
  | monomial n c =>
    have hclearC : ∃ (N : Nat) (cv : V), (t : K) ^ N * c = (cv : K) := by
      rcases hV c with hcV | hcinvV
      · exact ⟨0, ⟨c, hcV⟩, by simp⟩
      · by_cases hc0 : c = 0
        · exact ⟨0, 0, by simp [hc0]⟩
        · have hcinv0 : (⟨c⁻¹, hcinvV⟩ : V) ≠ 0 :=
            fun h => inv_ne_zero hc0 (congrArg Subtype.val h)
          obtain ⟨m, u, hu, hfac⟩ := ht.factor ⟨c⁻¹, hcinvV⟩ hcinv0
          obtain ⟨_, huinvV⟩ := (isUnit_subring_iff u).mp hu
          refine ⟨m, ⟨(u : K)⁻¹, huinvV⟩, ?_⟩
          have hval : c⁻¹ = (t : K) ^ m * (u : K) := by
            have h := congrArg Subtype.val hfac
            simpa using h
          have h1 : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0
          rw [hval, mul_assoc] at h1
          have h2 : (u : K) * ((t : K) ^ m * c) = 1 := by rw [← h1]; ring
          exact eq_inv_of_mul_eq_one_right h2
    obtain ⟨N, cv, hcv⟩ := hclearC
    refine ⟨N, Polynomial.monomial n cv, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, hcv]
    rfl

private theorem factor_primitive_poly {K k : Type*} [Field K] [Field k]
    {V : Subring K} {t : V} {π : V →+* k}
    (ht : HasUniformizer V t) (hπ : IsResidueMap V π)
    (P : Polynomial V) (hP : P ≠ 0) :
    ∃ (m : Nat) (P₀ : Polynomial V),
      Polynomial.map π P₀ ≠ 0 ∧ P = Polynomial.C (t ^ m) * P₀ := by
  -- Pick a nonzero coefficient of P and induct on its t-valuation
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  obtain ⟨v₀, u₀, hu₀, hlc_eq⟩ := ht.factor P.leadingCoeff hlc
  induction v₀ generalizing P u₀ with
  | zero =>
    refine ⟨0, P, ?_, by simp⟩
    intro h0
    have hcoeff : (Polynomial.map π P).coeff P.natDegree = 0 := by rw [h0]; simp
    rw [Polynomial.coeff_map] at hcoeff
    have hnu : ¬ IsUnit P.leadingCoeff := (hπ.2 P.leadingCoeff).mp hcoeff
    rw [hlc_eq, pow_zero, one_mul] at hnu
    exact hnu hu₀
  | succ k ih =>
    by_cases hred : Polynomial.map π P ≠ 0
    · exact ⟨0, P, hred, by simp⟩
    · push Not at hred
      -- Every coefficient of P is in ker π, hence divisible by t
      have hcoeff_dvd : ∀ i : Nat, ∃ c : V, P.coeff i = t * c := by
        intro i
        by_cases hci : P.coeff i = 0
        · exact ⟨0, by simp [hci]⟩
        · have hpi : π (P.coeff i) = 0 := by
            have h := congrArg (fun r => r.coeff i) hred
            simpa [Polynomial.coeff_map] using h
          have hnu : ¬ IsUnit (P.coeff i) := (hπ.2 _).mp hpi
          obtain ⟨m, u, hu, hfac⟩ := ht.factor (P.coeff i) hci
          cases m with
          | zero =>
            rw [pow_zero, one_mul] at hfac
            exact absurd (hfac ▸ hu) hnu
          | succ m' =>
            exact ⟨t ^ m' * u, by rw [hfac, pow_succ', mul_assoc]⟩
      let Q : Polynomial V :=
        ∑ i ∈ P.support, Polynomial.monomial i (Classical.choose (hcoeff_dvd i))
      have hPQ : P = Polynomial.C t * Q := by
        ext i
        rw [Polynomial.coeff_C_mul]
        simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_ite_eq']
        by_cases hi : i ∈ P.support
        · rw [if_pos hi]
          exact congrArg Subtype.val (Classical.choose_spec (hcoeff_dvd i))
        · rw [if_neg hi, mul_zero]
          exact congrArg Subtype.val (Polynomial.notMem_support_iff.mp hi)
      have hQ0 : Q ≠ 0 := by
        intro hQ
        apply hP
        rw [hPQ, hQ, mul_zero]
      have hdeg : Q.natDegree = P.natDegree := by
        have htne : (t : V) ≠ 0 := ht.t_ne_zero
        have hlcQ : t * Q.coeff P.natDegree = P.leadingCoeff := by
          have h := congrArg (fun r => r.coeff P.natDegree) hPQ
          simpa [Polynomial.coeff_C_mul] using h.symm
        have hle : Q.natDegree ≤ P.natDegree := by
          apply Polynomial.natDegree_le_of_degree_le
          refine le_trans (Polynomial.degree_sum_le _ _) ?_
          rw [Finset.sup_le_iff]
          intro i hi
          exact le_trans (Polynomial.degree_monomial_le i _)
            (WithBot.coe_le_coe.mpr (Polynomial.le_natDegree_of_mem_supp i hi))
        have hge : P.natDegree ≤ Q.natDegree := by
          apply Polynomial.le_natDegree_of_ne_zero
          intro h0
          rw [h0, mul_zero] at hlcQ
          exact hlc hlcQ.symm
        exact le_antisymm hle hge
      have hQlc : Q.leadingCoeff = t ^ k * u₀ := by
        have h1 : t * Q.leadingCoeff = P.leadingCoeff := by
          rw [Polynomial.leadingCoeff, hdeg]
          have h := congrArg (fun r => r.coeff P.natDegree) hPQ
          simpa [Polynomial.coeff_C_mul] using h.symm
        rw [hlc_eq, pow_succ', mul_assoc] at h1
        exact mul_left_cancel₀ ht.t_ne_zero h1
      obtain ⟨m, P₀, hP₀, hQeq⟩ := ih Q hQ0 (Polynomial.leadingCoeff_ne_zero.mpr hQ0) u₀ hu₀ hQlc
      refine ⟨m + 1, P₀, hP₀, ?_⟩
      rw [hPQ, hQeq, ← mul_assoc, ← map_mul, pow_succ']

private theorem gaussSubring_props {K k : Type*} [Field K] [Field k]
    (V : Subring K) (t : V) (π : V →+* k)
    (hV : IsValSubring V) (ht : HasUniformizer V t) (hπ : IsResidueMap V π) :
    IsValSubring (gaussSubring V π) ∧
    HasDim1 (gaussSubring V π) ∧
    HasUniformizer (gaussSubring V π)
      ⟨algebraMap K (RatFunc K) t, gaussSubring_const_mem V π t⟩ ∧
    (gaussSubring V π).comap (algebraMap K (RatFunc K)) = V ∧
    ∃ πG : gaussSubring V π →+* RatFunc k,
      IsResidueMap (gaussSubring V π) πG ∧
      ∀ v : V, πG ⟨algebraMap K (RatFunc K) v, gaussSubring_const_mem V π v⟩ =
        algebraMap k (RatFunc k) (π v) := by
  have hinjK : Function.Injective (algebraMap (Polynomial K) (RatFunc K)) :=
    IsFractionRing.injective (Polynomial K) (RatFunc K)
  have hinjV : Function.Injective (Polynomial.map V.subtype) :=
    Polynomial.map_injective V.subtype Subtype.val_injective
  have hinjk : Function.Injective (algebraMap (Polynomial k) (RatFunc k)) :=
    IsFractionRing.injective (Polynomial k) (RatFunc k)
  have htK0 : (t : K) ≠ 0 := fun h => ht.t_ne_zero (Subtype.ext h)
  have htR0 : algebraMap K (RatFunc K) t ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr htK0
  -- Helper: algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c) = algebraMap K (RatFunc K) c
  have hC : ∀ c : K,
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c) = algebraMap K (RatFunc K) c := by
    intro c
    exact (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) c).symm
  -- Helper: any nonzero polynomial P : Polynomial K factors as t^a * P₀ with map π P₀ ≠ 0
  have hfacK : ∀ P : Polynomial K, P ≠ 0 →
      ∃ (N m : Nat) (P₀ : Polynomial V),
        Polynomial.map π P₀ ≠ 0 ∧
        Polynomial.C ((t : K) ^ N) * P = Polynomial.C ((t : K) ^ m) * Polynomial.map V.subtype P₀ := by
    intro P hP
    obtain ⟨N, P₁, hP₁⟩ := clear_denom_poly hV ht P
    have hP₁0 : P₁ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hP₁
      have hCN : Polynomial.C ((t : K) ^ N) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (pow_ne_zero N htK0)
      exact (mul_ne_zero hCN hP) hP₁
    obtain ⟨m, P₀, hP₀, hP₁eq⟩ := factor_primitive_poly ht hπ P₁ hP₁0
    refine ⟨N, m, P₀, hP₀, ?_⟩
    rw [hP₁, hP₁eq, Polynomial.map_mul, Polynomial.map_C]
    simp
  -- 1. IsValSubring
  have hVal : IsValSubring (gaussSubring V π) := by
    intro f
    by_cases hf0 : f = 0
    · exact Or.inl (hf0 ▸ (gaussSubring V π).zero_mem)
    · obtain ⟨P, Q, hQ0, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K) f
      have hP0 : P ≠ 0 := fun h => hf0 (by simp [h])
      obtain ⟨NP, mP, P₀, hP₀, hPeq⟩ := hfacK P hP0
      obtain ⟨NQ, mQ, Q₀, hQ₀, hQeq⟩ := hfacK Q (nonZeroDivisors.ne_zero hQ0)
      have hP' : algebraMap (Polynomial K) (RatFunc K) P =
          (algebraMap K (RatFunc K) t) ^ mP / (algebraMap K (RatFunc K) t) ^ NP *
          algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P₀) := by
        have h := congrArg (algebraMap (Polynomial K) (RatFunc K)) hPeq
        rw [map_mul, map_mul, hC, hC, map_pow, map_pow] at h
        rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero NP htR0), mul_comm _ ((algebraMap K (RatFunc K) t) ^ NP), h]
      have hQ' : algebraMap (Polynomial K) (RatFunc K) Q =
          (algebraMap K (RatFunc K) t) ^ mQ / (algebraMap K (RatFunc K) t) ^ NQ *
          algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₀) := by
        have h := congrArg (algebraMap (Polynomial K) (RatFunc K)) hQeq
        rw [map_mul, map_mul, hC, hC, map_pow, map_pow] at h
        rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero NQ htR0), mul_comm _ ((algebraMap K (RatFunc K) t) ^ NQ), h]
      by_cases hle : mQ + NP ≤ mP + NQ
      · left
        let d := (mP + NQ) - (mQ + NP)
        refine ⟨Polynomial.C (t ^ d) * P₀, Q₀, hQ₀, ?_⟩
        rw [Polynomial.map_mul, Polynomial.map_C, map_mul, hC, map_pow, map_pow]
        change algebraMap (Polynomial K) (RatFunc K) P / algebraMap (Polynomial K) (RatFunc K) Q =
          (algebraMap K (RatFunc K) t) ^ d *
            algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P₀) /
            algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₀)
        rw [hP', hQ']
        have hQ₀0 : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₀) ≠ 0 :=
          gauss_denom_ne_zero hQ₀
        have htP : (algebraMap K (RatFunc K) t) ^ NP ≠ 0 := pow_ne_zero NP htR0
        have htQ : (algebraMap K (RatFunc K) t) ^ NQ ≠ 0 := pow_ne_zero NQ htR0
        have htmQ : (algebraMap K (RatFunc K) t) ^ mQ ≠ 0 := pow_ne_zero mQ htR0
        have hpow : (algebraMap K (RatFunc K) t) ^ mP * (algebraMap K (RatFunc K) t) ^ NQ =
            (algebraMap K (RatFunc K) t) ^ d *
              ((algebraMap K (RatFunc K) t) ^ mQ * (algebraMap K (RatFunc K) t) ^ NP) := by
          rw [← pow_add, ← pow_add, ← pow_add, Nat.sub_add_cancel hle]
        field_simp
        have h1 : (algebraMap K (RatFunc K) t) ^ mP *
            (algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P₀)) *
            (algebraMap K (RatFunc K) t) ^ NQ =
            ((algebraMap K (RatFunc K) t) ^ mP * (algebraMap K (RatFunc K) t) ^ NQ) *
            (algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P₀)) := by ring
        rw [h1, hpow]
        ring
      · right
        have hge : mP + NQ ≤ mQ + NP := Nat.le_of_not_ge hle
        let d := (mQ + NP) - (mP + NQ)
        refine ⟨Polynomial.C (t ^ d) * Q₀, P₀, hP₀, ?_⟩
        rw [inv_div, Polynomial.map_mul, Polynomial.map_C, map_mul, hC, map_pow, map_pow]
        change algebraMap (Polynomial K) (RatFunc K) Q / algebraMap (Polynomial K) (RatFunc K) P =
          (algebraMap K (RatFunc K) t) ^ d *
            algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₀) /
            algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P₀)
        rw [hP', hQ']
        have hP₀0 : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P₀) ≠ 0 :=
          gauss_denom_ne_zero hP₀
        have htP : (algebraMap K (RatFunc K) t) ^ NP ≠ 0 := pow_ne_zero NP htR0
        have htQ : (algebraMap K (RatFunc K) t) ^ NQ ≠ 0 := pow_ne_zero NQ htR0
        have htmP : (algebraMap K (RatFunc K) t) ^ mP ≠ 0 := pow_ne_zero mP htR0
        have hpow : (algebraMap K (RatFunc K) t) ^ mQ * (algebraMap K (RatFunc K) t) ^ NP =
            (algebraMap K (RatFunc K) t) ^ d *
              ((algebraMap K (RatFunc K) t) ^ mP * (algebraMap K (RatFunc K) t) ^ NQ) := by
          rw [← pow_add, ← pow_add, ← pow_add, Nat.sub_add_cancel hge]
        field_simp
        have h1 : (algebraMap K (RatFunc K) t) ^ mQ *
            (algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₀)) *
            (algebraMap K (RatFunc K) t) ^ NP =
            ((algebraMap K (RatFunc K) t) ^ mQ * (algebraMap K (RatFunc K) t) ^ NP) *
            (algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₀)) := by ring
        rw [h1, hpow]
        ring
  -- 2. HasUniformizer for tG = algebraMap K (RatFunc K) t
  let tG : gaussSubring V π :=
    ⟨algebraMap K (RatFunc K) t, gaussSubring_const_mem V π t⟩
  have hpi_t : π t = 0 := (hπ.2 t).mpr ht.t_not_unit
  have htG_unif : HasUniformizer (gaussSubring V π) tG := by
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      exact htR0 (congrArg Subtype.val h0)
    · intro hu
      obtain ⟨_, hinv⟩ := (isUnit_subring_iff tG).mp hu
      obtain ⟨P, Q, hQ0, heq⟩ := hinv
      have hQne : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q) ≠ 0 :=
        gauss_denom_ne_zero hQ0
      have hmul : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q) =
          algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype (Polynomial.C t * P)) := by
        rw [Polynomial.map_mul, Polynomial.map_C, map_mul, hC]
        have h1 : (algebraMap K (RatFunc K) t)⁻¹ * algebraMap K (RatFunc K) t = 1 :=
          inv_mul_cancel₀ htR0
        rw [heq, div_mul_eq_mul_div, div_eq_iff hQne, one_mul] at h1
        rw [mul_comm, Subring.coe_subtype, h1]
      have hpoly : Q = Polynomial.C t * P := hinjV (hinjK hmul)
      have hred : Polynomial.map π Q = 0 := by
        rw [hpoly, Polynomial.map_mul, Polynomial.map_C, hpi_t, map_zero, zero_mul]
      exact hQ0 hred
    · intro x hx0
      obtain ⟨P, Q, hQ0, hxeq⟩ := x.2
      have hP0 : P ≠ 0 := by
        intro h0
        apply hx0
        apply Subtype.ext
        rw [hxeq, h0, Polynomial.map_zero, map_zero, zero_div]; rfl
      obtain ⟨m, P₀, hP₀, rfl⟩ := factor_primitive_poly ht hπ P hP0
      let u : gaussSubring V π :=
        ⟨algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P₀) /
          algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q),
          ⟨P₀, Q, hQ0, rfl⟩⟩
      have hu : IsUnit u := by
        apply (isUnit_subring_iff u).mpr
        have hP₀ne : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P₀) ≠ 0 :=
          gauss_denom_ne_zero hP₀
        have hQne : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q) ≠ 0 :=
          gauss_denom_ne_zero hQ0
        refine ⟨div_ne_zero hP₀ne hQne, ⟨Q, P₀, hP₀, inv_div _ _⟩⟩
      refine ⟨m, u, hu, ?_⟩
      apply Subtype.ext
      show x.1 = (algebraMap K (RatFunc K) t) ^ m *
        (algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P₀) /
          algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q))
      rw [hxeq, Polynomial.map_mul, Polynomial.map_C, map_mul, hC, mul_div_assoc]
      simp
  -- 3. comap (algebraMap K (RatFunc K)) = V
  have hcomap : (gaussSubring V π).comap (algebraMap K (RatFunc K)) = V := by
    ext c
    simp only [Subring.mem_comap]
    constructor
    · rintro ⟨P, Q, hQ0, heq⟩
      by_contra hcV
      rcases hV c with h | hcinvV
      · exact hcV h
      · have hc0 : c ≠ 0 := fun h => hcV (h ▸ V.zero_mem)
        have hcinv0 : (⟨c⁻¹, hcinvV⟩ : V) ≠ 0 :=
          fun h => inv_ne_zero hc0 (congrArg Subtype.val h)
        obtain ⟨n, u, hu, hfac⟩ := ht.factor ⟨c⁻¹, hcinvV⟩ hcinv0
        cases n with
        | zero =>
          rw [pow_zero, one_mul] at hfac
          obtain ⟨_, hinv2⟩ := (isUnit_subring_iff ⟨c⁻¹, hcinvV⟩).mp (hfac ▸ hu)
          rw [inv_inv] at hinv2
          exact hcV hinv2
        | succ n' =>
          have hQne : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q) ≠ 0 :=
            gauss_denom_ne_zero hQ0
          have h1 : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P) =
              algebraMap K (RatFunc K) c *
                algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q) :=
            ((eq_div_iff hQne).mp heq).symm
          have h2 : algebraMap (Polynomial K) (RatFunc K)
              (Polynomial.map V.subtype (Polynomial.C ⟨c⁻¹, hcinvV⟩ * P)) =
              algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q) := by
            rw [Polynomial.map_mul, Polynomial.map_C, map_mul, hC, h1, ← mul_assoc,
              ← map_mul, Subring.coe_subtype, inv_mul_cancel₀ hc0, map_one, one_mul]
          have hpoly : Polynomial.C ⟨c⁻¹, hcinvV⟩ * P = Q := hinjV (hinjK h2)
          have hred : Polynomial.map π Q = 0 := by
            rw [← hpoly, Polynomial.map_mul, Polynomial.map_C, hfac, pow_succ']
            simp [hpi_t]
          exact hQ0 hred
    · intro hcV
      exact ⟨Polynomial.C ⟨c, hcV⟩, 1, by simp, by simp [hC]⟩
  -- 4. Residue map πG : gaussSubring V π →+* RatFunc k
  have hwellG : ∀ (P₁ Q₁ P₂ Q₂ : Polynomial V),
      Polynomial.map π Q₁ ≠ 0 → Polynomial.map π Q₂ ≠ 0 →
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P₁) /
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₁) =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P₂) /
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₂) →
      algebraMap (Polynomial k) (RatFunc k) (Polynomial.map π P₁) /
        algebraMap (Polynomial k) (RatFunc k) (Polynomial.map π Q₁) =
      algebraMap (Polynomial k) (RatFunc k) (Polynomial.map π P₂) /
        algebraMap (Polynomial k) (RatFunc k) (Polynomial.map π Q₂) := by
    intro P₁ Q₁ P₂ Q₂ hQ₁ hQ₂ heq
    have ha₁ : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₁) ≠ 0 :=
      gauss_denom_ne_zero hQ₁
    have ha₂ : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₂) ≠ 0 :=
      gauss_denom_ne_zero hQ₂
    have hmul : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype (P₁ * Q₂)) =
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype (P₂ * Q₁)) := by
      rw [Polynomial.map_mul, Polynomial.map_mul, map_mul, map_mul]
      exact (div_eq_div_iff ha₁ ha₂).mp heq
    have hpoly : P₁ * Q₂ = P₂ * Q₁ := hinjV (hinjK hmul)
    have hred : Polynomial.map π P₁ * Polynomial.map π Q₂ =
        Polynomial.map π P₂ * Polynomial.map π Q₁ := by
      rw [← Polynomial.map_mul, ← Polynomial.map_mul, hpoly]
    have hk₁ : algebraMap (Polynomial k) (RatFunc k) (Polynomial.map π Q₁) ≠ 0 :=
      (map_ne_zero_iff _ hinjk).mpr hQ₁
    have hk₂ : algebraMap (Polynomial k) (RatFunc k) (Polynomial.map π Q₂) ≠ 0 :=
      (map_ne_zero_iff _ hinjk).mpr hQ₂
    apply (div_eq_div_iff hk₁ hk₂).mpr
    rw [← map_mul, ← map_mul, hred]
  let πGFun : gaussSubring V π → RatFunc k := fun x =>
    algebraMap (Polynomial k) (RatFunc k) (Polynomial.map π (Classical.choose x.2)) /
    algebraMap (Polynomial k) (RatFunc k)
      (Polynomial.map π (Classical.choose (Classical.choose_spec x.2)))
  have hπGEval : ∀ (x : gaussSubring V π) (P Q : Polynomial V),
      Polynomial.map π Q ≠ 0 →
      x.1 = algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P) /
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q) →
      πGFun x = algebraMap (Polynomial k) (RatFunc k) (Polynomial.map π P) /
        algebraMap (Polynomial k) (RatFunc k) (Polynomial.map π Q) := by
    intro x P Q hQ hxeq
    have hspec := Classical.choose_spec (Classical.choose_spec x.2)
    exact hwellG _ _ P Q hspec.1 hQ (hspec.2.symm.trans hxeq)
  let πG : gaussSubring V π →+* RatFunc k :=
    { toFun := πGFun
      map_one' := by
        rw [hπGEval 1 1 1 (by simp) (by simp)]
        simp
      map_mul' := by
        intro x y
        obtain ⟨P₁, Q₁, hQ₁, hx⟩ := x.2
        obtain ⟨P₂, Q₂, hQ₂, hy⟩ := y.2
        rw [hπGEval x P₁ Q₁ hQ₁ hx, hπGEval y P₂ Q₂ hQ₂ hy]
        have hxy : (x * y).1 =
            algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype (P₁ * P₂)) /
            algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype (Q₁ * Q₂)) := by
          change x.1 * y.1 = _
          rw [hx, hy, Polynomial.map_mul, Polynomial.map_mul, map_mul, map_mul, div_mul_div_comm]
        rw [hπGEval (x * y) (P₁ * P₂) (Q₁ * Q₂)
          (by rw [Polynomial.map_mul]; exact mul_ne_zero hQ₁ hQ₂) hxy,
          Polynomial.map_mul, Polynomial.map_mul, map_mul, map_mul, div_mul_div_comm]
      map_zero' := by
        rw [hπGEval 0 0 1 (by simp) (by simp)]
        simp
      map_add' := by
        intro x y
        obtain ⟨P₁, Q₁, hQ₁, hx⟩ := x.2
        obtain ⟨P₂, Q₂, hQ₂, hy⟩ := y.2
        rw [hπGEval x P₁ Q₁ hQ₁ hx, hπGEval y P₂ Q₂ hQ₂ hy]
        have ha₁ : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₁) ≠ 0 :=
          gauss_denom_ne_zero hQ₁
        have ha₂ : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₂) ≠ 0 :=
          gauss_denom_ne_zero hQ₂
        have hxy : (x + y).1 =
            algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype (P₁ * Q₂ + P₂ * Q₁)) /
            algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype (Q₁ * Q₂)) := by
          change x.1 + y.1 = _
          rw [hx, hy, div_add_div _ _ ha₁ ha₂, Polynomial.map_add, Polynomial.map_mul,
            Polynomial.map_mul, Polynomial.map_mul, map_add, map_mul, map_mul, map_mul,
            mul_comm (algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q₁))]
        have hk₁ : algebraMap (Polynomial k) (RatFunc k) (Polynomial.map π Q₁) ≠ 0 :=
          (map_ne_zero_iff _ hinjk).mpr hQ₁
        have hk₂ : algebraMap (Polynomial k) (RatFunc k) (Polynomial.map π Q₂) ≠ 0 :=
          (map_ne_zero_iff _ hinjk).mpr hQ₂
        rw [hπGEval (x + y) (P₁ * Q₂ + P₂ * Q₁) (Q₁ * Q₂)
          (by rw [Polynomial.map_mul]; exact mul_ne_zero hQ₁ hQ₂) hxy,
          Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
          map_add, map_mul, map_mul, map_mul, div_add_div _ _ hk₁ hk₂]
        ring }
  have hπG_res : IsResidueMap (gaussSubring V π) πG := by
    constructor
    · intro g
      obtain ⟨p, q, hq0, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) g
      have hmap_surj : Function.Surjective (Polynomial.map π) :=
        Polynomial.map_surjective π hπ.1
      obtain ⟨P, hP⟩ := hmap_surj p
      obtain ⟨Q, hQ⟩ := hmap_surj q
      have hQne : Polynomial.map π Q ≠ 0 := hQ.symm ▸ nonZeroDivisors.ne_zero hq0
      refine ⟨⟨algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P) /
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q),
        ⟨P, Q, hQne, rfl⟩⟩, ?_⟩
      change πGFun _ = _
      rw [hπGEval _ P Q hQne rfl, hP, hQ]
    · intro x
      obtain ⟨P, Q, hQ0, hx⟩ := x.2
      change πGFun x = 0 ↔ ¬ IsUnit x
      have hkQ : algebraMap (Polynomial k) (RatFunc k) (Polynomial.map π Q) ≠ 0 :=
        (map_ne_zero_iff _ hinjk).mpr hQ0
      rw [hπGEval x P Q hQ0 hx, div_eq_zero_iff]
      simp only [hkQ, or_false, map_eq_zero_iff _ hinjk]
      constructor
      · intro hP0 hu
        obtain ⟨hx0, hinv⟩ := (isUnit_subring_iff x).mp hu
        have hmul : (x * ⟨x.1⁻¹, hinv⟩).1 = 1 := mul_inv_cancel₀ hx0
        have h1 : πG (x * ⟨x.1⁻¹, hinv⟩) = 1 := by
          change πGFun _ = 1
          rw [hπGEval _ 1 1 (by simp) (by simp [hmul])]
          simp
        have h0 : πG (x * ⟨x.1⁻¹, hinv⟩) = 0 := by
          rw [map_mul]
          change πGFun x * _ = 0
          rw [hπGEval x P Q hQ0 hx, hP0, map_zero, zero_div, zero_mul]
        exact zero_ne_one (h0.symm.trans h1)
      · intro hnu
        by_contra hP0
        apply hnu
        apply (isUnit_subring_iff x).mpr
        have haP : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype P) ≠ 0 :=
          gauss_denom_ne_zero hP0
        have haQ : algebraMap (Polynomial K) (RatFunc K) (Polynomial.map V.subtype Q) ≠ 0 :=
          gauss_denom_ne_zero hQ0
        refine ⟨hx ▸ div_ne_zero haP haQ, ⟨Q, P, hP0, hx ▸ inv_div _ _⟩⟩
  have hπG_const : ∀ v : V,
      πG ⟨algebraMap K (RatFunc K) v, ⟨Polynomial.C v, 1, by simp, by simp [hC]⟩⟩ =
      algebraMap k (RatFunc k) (π v) := by
    intro v
    change πGFun _ = _
    rw [hπGEval _ (Polynomial.C v) 1 (by simp) (by simp [hC]),
      Polynomial.map_C, Polynomial.map_one, map_one, div_one]
    exact (IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k) (π v)).symm
  exact ⟨hVal, hasDim1_of_uniformizer htG_unif, htG_unif, hcomap, πG, hπG_res, hπG_const⟩

private theorem part3_proof (p : Nat) [Fact p.Prime] :
    (IsValSubring (padicSubring p) ∧ HasDim1 (padicSubring p) ∧
      ∃ π₀ : padicSubring p →+* ZMod p, IsResidueMap (padicSubring p) π₀) ∧
    (∃ Vp : Subring (RatFunc (RatFunc ℚ)),
      IsValSubring Vp ∧ HasDim1 Vp ∧
      Vp.comap constEmbedQ = padicSubring p ∧
      ∃ πp : Vp →+* RatFunc (RatFunc (ZMod p)), IsResidueMap Vp πp) ∧
    (∃ V₃ : Subring (RatFunc (RatFunc ℚ)),
      IsValSubring V₃ ∧ HasDim3 V₃ ∧
      V₃.comap constEmbedQ = padicSubring p) := by
  obtain ⟨hV₀, hdim₀, ⟨t₀, ht₀⟩, π₀, hπ₀⟩ := padicSubring_props p
  -- First Gauss extension: ℚ → ℚ(X)
  obtain ⟨hVp1, _hdim1, ht1, hcomap1, πp1, hπp1, hconst1⟩ :=
    gaussSubring_props (padicSubring p) t₀ π₀ hV₀ ht₀ hπ₀
  -- Second Gauss extension: ℚ(X) → ℚ(X)(Y)
  let Vp1 := gaussSubring (padicSubring p) π₀
  let t1 : Vp1 := ⟨algebraMap ℚ (RatFunc ℚ) t₀, gaussSubring_const_mem (padicSubring p) π₀ t₀⟩
  obtain ⟨hVp, hdimVp, _ht2, hcomap2, πp, hπp, hconst2⟩ :=
    gaussSubring_props Vp1 t1 πp1 hVp1 ht1 hπp1
  let Vp := gaussSubring Vp1 πp1
  have hcomap_Vp : Vp.comap constEmbedQ = padicSubring p := by
    change Vp.comap ((algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ))).comp (algebraMap ℚ (RatFunc ℚ))) =
      padicSubring p
    rw [← Subring.comap_comap, hcomap2, hcomap1]
  -- Pull back 2-D valuation ring V₂ of 𝔽_p(X, Y) along πp : Vp →+* 𝔽_p(X, Y)
  obtain ⟨hV₁, hdim₁, π₁, hπ₁⟩ := valSubringAtZero_props (RatFunc (ZMod p))
  obtain ⟨hW, hdimW, _πW, _hπW⟩ := valSubringAtZero_props (ZMod p)
  let V₁ := valSubringAtZero (RatFunc (ZMod p))
  let W := valSubringAtZero (ZMod p)
  let V₂ := pullbackSubring V₁ π₁ W
  have hV₂ : IsValSubring V₂ := pullback_isValSubring V₁ π₁ W hV₁ hπ₁ hW
  have hdimV₂ : HasDim2 V₂ := pullback_dim2 V₁ π₁ W hπ₁ hW hdim₁ hdimW
  let V₃ := pullbackSubring Vp πp V₂
  have hV₃ : IsValSubring V₃ := pullback_isValSubring Vp πp V₂ hVp hπp hV₂
  have hdimV₃ : HasDim3 V₃ := pullback_dim3 Vp πp V₂ hπp hV₂ hdimVp hdimV₂
  -- Verify V₃.comap constEmbedQ = padicSubring p
  have hcomap_V₃ : V₃.comap constEmbedQ = padicSubring p := by
    ext q
    simp only [Subring.mem_comap]
    constructor
    · intro hq3
      have hqVp : constEmbedQ q ∈ Vp := hq3.1
      have : q ∈ Vp.comap constEmbedQ := hqVp
      rwa [hcomap_Vp] at this
    · intro hq0
      have hqVp : constEmbedQ q ∈ Vp := by
        have : q ∈ Vp.comap constEmbedQ := hcomap_Vp.symm ▸ hq0
        exact this
      refine ⟨hqVp, ?_⟩
      -- Show πp (constEmbedQ q) is the constant (π₀ q) in 𝔽_p ⊆ V₂
      have hq1 : algebraMap ℚ (RatFunc ℚ) q ∈ Vp1 := by
        have : q ∈ Vp1.comap (algebraMap ℚ (RatFunc ℚ)) := hcomap1.symm ▸ hq0
        exact this
      have hpi_eq : πp ⟨constEmbedQ q, hqVp⟩ =
          algebraMap (RatFunc (ZMod p)) (RatFunc (RatFunc (ZMod p)))
            (algebraMap (ZMod p) (RatFunc (ZMod p)) (π₀ ⟨q, hq0⟩)) := by
        have h1 : (⟨constEmbedQ q, hqVp⟩ : Vp) =
            ⟨algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ)) (⟨algebraMap ℚ (RatFunc ℚ) q, hq1⟩ : Vp1),
              gaussSubring_const_mem Vp1 πp1 ⟨algebraMap ℚ (RatFunc ℚ) q, hq1⟩⟩ := rfl
        rw [h1, hconst2]
        have h2 : (⟨algebraMap ℚ (RatFunc ℚ) q, hq1⟩ : Vp1) =
            ⟨algebraMap ℚ (RatFunc ℚ) (⟨q, hq0⟩ : padicSubring p),
              gaussSubring_const_mem (padicSubring p) π₀ ⟨q, hq0⟩⟩ := rfl
        rw [h2, hconst1]
      rw [hpi_eq]
      -- Every constant c ∈ 𝔽_p lies in V₂ = pullbackSubring V₁ π₁ W
      let c := π₀ ⟨q, hq0⟩
      let cX : RatFunc (ZMod p) := algebraMap (ZMod p) (RatFunc (ZMod p)) c
      have hc_in_V₁ : algebraMap (RatFunc (ZMod p)) (RatFunc (RatFunc (ZMod p))) cX ∈ V₁ := by
        refine ⟨Polynomial.C cX, 1, by simp, ?_⟩
        rw [map_one, div_one]
        exact IsScalarTower.algebraMap_apply (RatFunc (ZMod p))
          (Polynomial (RatFunc (ZMod p))) (RatFunc (RatFunc (ZMod p))) cX
      refine ⟨hc_in_V₁, ?_⟩
      -- π₁ maps the constant cX to cX (since π₁ is a ring hom and cX is a constant? Wait: π₁ : V₁ →+* RatFunc (ZMod p)!)
      -- Actually π₁(cX) might not be cX for an arbitrary π₁; use our explicit evalZero?
      -- Wait: π₁ is from valSubringAtZero_props, so let's check!
      -- Even better: for ANY cX ∈ RatFunc (ZMod p), cX = (algebraMap _ _ c) is in the image of ZMod p → V₁!
      -- Wait: every ring hom ZMod p →+* RatFunc (ZMod p) is UNIQUE (algebraMap (ZMod p) (RatFunc (ZMod p)))!
      have hpi1_c : π₁ ⟨algebraMap (RatFunc (ZMod p)) (RatFunc (RatFunc (ZMod p))) cX, hc_in_V₁⟩ =
          algebraMap (ZMod p) (RatFunc (ZMod p)) c := by
        let m : Nat := c.val
        have hc_nat : c = (m : ZMod p) := (ZMod.natCast_zmod_val c).symm
        have hlhs : (⟨algebraMap (RatFunc (ZMod p)) (RatFunc (RatFunc (ZMod p))) cX, hc_in_V₁⟩ : V₁) =
            (m : V₁) := by
          apply Subtype.ext
          change algebraMap (RatFunc (ZMod p)) (RatFunc (RatFunc (ZMod p)))
            (algebraMap (ZMod p) (RatFunc (ZMod p)) c) = (m : RatFunc (RatFunc (ZMod p)))
          rw [hc_nat, map_natCast, map_natCast]
        rw [hlhs, map_natCast, hc_nat, map_natCast]
      rw [hpi1_c]
      refine ⟨Polynomial.C c, 1, by simp, ?_⟩
      rw [map_one, div_one]
      exact IsScalarTower.algebraMap_apply (ZMod p) (Polynomial (ZMod p)) (RatFunc (ZMod p)) c
  exact ⟨⟨hV₀, hdim₀, π₀, hπ₀⟩, ⟨Vp, hVp, hdimVp, hcomap_Vp, πp, hπp⟩, ⟨V₃, hV₃, hdimV₃, hcomap_V₃⟩⟩

end OMA.P_mo_243973

theorem OMA.solution : type_of% @OMA.S_mo_243973.main :=
  ⟨⟨OMA.P_mo_243973.pullback_isValSubring,
    OMA.P_mo_243973.pullback_dim2,
    OMA.P_mo_243973.pullback_dim3⟩,
   ⟨OMA.P_mo_243973.valSubringAtZero_props,
    OMA.P_mo_243973.fp_xy_val_rings⟩,
   OMA.P_mo_243973.part3_proof⟩
