import OMAStatements.S_mo_279670
import Mathlib

/-!
# Proof of MO 279670

We prove all three regimes of `OMA.S_mo_279670.main` for `0 < N < M`:
1. `K ≤ 1`: `T = 0` trivially realizes any distance profile.
2. `2 ≤ K ≤ N + 1`:
   - `profile K` is strictly antitone on `[0, ∞)`.
   - For any affinely independent `p : Fin K → Space N`, the `K × K` symmetric matrix
     `G i j = if i = j then 1/2 else -1 / (2 * K * (1 + dist (p i) (p j)^2))`
     is strictly positive definite, so its eigenbasis gives vectors `q : Fin K → Space M`
     with `dist (q i) (q j) = profile K (dist (p i) (p j))`; after shifting by an affine dependency if `p`
     is linearly dependent, `p i ↦ q' i` extends to a linear map `Space N →ₗ[ℝ] Space M`.
   - `{p : Fin K → Space N | AffineIndependent ℝ p}` is open (finite union of nonzero `(K-1)×(K-1)`
     coordinate-minor determinants), full-measure on `Fin K → Fin N → ℝ` (by induction via
     `volume_preserving_piFinSuccAbove` and `addHaar_affineSubspace`), and dense.
3. `N + 2 ≤ K`: starting from a centered regular `N`-simplex scaled by `R / 4`, placing `p₀ (N+1) = 0`,
   and placing remaining points along `e₀` near `0`, an open neighborhood `U` enforces injectivity,
   norm `< R`, positive barycentric weights of `p (N+1)` inside `{p 0, ..., p N}`, and
   `dist (p (N+1)) (p i) < dist (p i) (p j)` (`i ≠ j ≤ N`). Any linear realization of a strictly
   antitone `f` on `[0, ∞)` yields `0 = ⟪u 0, ∑ w_j • u_j⟫ > 0`, contradiction.
-/

namespace OMA.P_mo_279670

open OMA.S_mo_279670 MeasureTheory Set

private lemma profile_strictAntiOn (K : ℕ) (hK : 2 ≤ K) :
    StrictAntiOn (profile K) (Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hden : (K : ℝ) * (1 + a ^ 2) < (K : ℝ) * (1 + b ^ 2) := by nlinarith
  have hden_pos : 0 < (K : ℝ) * (1 + a ^ 2) := by positivity
  have hfrac : 1 / ((K : ℝ) * (1 + b ^ 2)) < 1 / ((K : ℝ) * (1 + a ^ 2)) :=
    one_div_lt_one_div_of_lt hden_pos hden
  unfold profile
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

private lemma space_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Space n) (m : Fin n) :
    (∑ i ∈ s, f i).ofLp m = ∑ i ∈ s, (f i).ofLp m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).ofLp m + (∑ i ∈ s, f i).ofLp m = (f a).ofLp m + ∑ i ∈ s, (f i).ofLp m
    rw [ih]

private lemma space_smul_apply {n : ℕ} (c : ℝ) (x : Space n) (m : Fin n) :
    (c • x).ofLp m = c * x.ofLp m := rfl

private lemma dist_sq_euclidean {n : ℕ} (x y : Space n) :
    dist x y ^ 2 = ∑ m : Fin n, (x m - y m) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Real.dist_eq, sq_abs]

private lemma norm_sq_euclidean {n : ℕ} (x : Space n) :
    ‖x‖ ^ 2 = ∑ m : Fin n, x m ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma inner_euclidean {n : ℕ} (x y : Space n) :
    inner ℝ x y = ∑ m : Fin n, x m * y m := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private lemma linear_extend_of_linearIndependent {n m : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Space n) (hv : LinearIndependent ℝ v) (w : ι → Space m) :
    ∃ T : Space n →ₗ[ℝ] Space m, ∀ i, T (v i) = w i := by
  let S := Submodule.span ℝ (Set.range v)
  let b : Module.Basis ι ℝ S := Module.Basis.span hv
  let f : S →ₗ[ℝ] Space m := b.constr ℝ w
  rcases Submodule.exists_isCompl S with ⟨S', hcompl⟩
  let proj : Space n →ₗ[ℝ] S := Submodule.projectionOnto S S' hcompl
  refine ⟨f.comp proj, fun i => ?_⟩
  have hmem : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hproj : proj (v i) = ⟨v i, hmem⟩ :=
    Submodule.projectionOnto_apply_left hcompl ⟨v i, hmem⟩
  change f (proj (v i)) = w i
  rw [hproj, ← Module.Basis.span_apply hv i]
  exact b.constr_basis ℝ w i

private lemma affine_realizes_profile {N M K : ℕ} (hNM : N < M)
    (hK2 : 2 ≤ K) (hKN : K ≤ N + 1) (p : Fin K → Space N) (hp : AffineIndependent ℝ p) :
    realizes M p (profile K) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let G : Matrix (Fin K) (Fin K) ℝ := fun i j =>
    if i = j then (1 / 2 : ℝ) else -(1 / (2 * (K : ℝ) * (1 + dist (p i) (p j) ^ 2)))
  have hG_herm : G.IsHermitian := by
    ext i j
    change G j i = G i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [G, if_neg hij, if_neg (Ne.symm hij), dist_comm]
  have hG_pos : ∀ x : Fin K → ℝ, x ≠ 0 → 0 < dotProduct x (G.mulVec x) := by
    intro x hx
    have hpt : ∀ i j : Fin K,
        x i * G i j * x j ≥
          (if i = j then (1 / 2 + 1 / (2 * (K : ℝ))) * x i ^ 2 else 0) -
            (1 / (4 * (K : ℝ))) * (x i ^ 2 + x j ^ 2) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [G, if_pos rfl, if_true]
        have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
        have heq : x i * (1 / 2) * x i =
            (1 / 2 + 1 / (2 * (K : ℝ))) * x i ^ 2 - 1 / (4 * (K : ℝ)) * (x i ^ 2 + x i ^ 2) := by
          field_simp
          ring
        linarith
      · simp only [G, if_neg hij]
        set d : ℝ := 1 / (2 * (K : ℝ) * (1 + dist (p i) (p j) ^ 2))
        have hd_nonneg : 0 ≤ d := by positivity
        have hd_le : d ≤ 1 / (2 * (K : ℝ)) := by
          have h1 : 1 ≤ 1 + dist (p i) (p j) ^ 2 := by
            have := sq_nonneg (dist (p i) (p j))
            linarith
          have hle : 2 * (K : ℝ) ≤ 2 * (K : ℝ) * (1 + dist (p i) (p j) ^ 2) := by nlinarith
          exact one_div_le_one_div_of_le (by positivity) hle
        have hsq : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
          have h0 : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
          have habs : |x i * x j| = |x i| * |x j| := abs_mul (x i) (x j)
          have hsqi : |x i| ^ 2 = x i ^ 2 := sq_abs (x i)
          have hsqj : |x j| ^ 2 = x j ^ 2 := sq_abs (x j)
          nlinarith
        have h1 : d * (x i * x j) ≤ d * ((x i ^ 2 + x j ^ 2) / 2) := by
          have := le_abs_self (x i * x j)
          nlinarith
        have h2 : d * ((x i ^ 2 + x j ^ 2) / 2) ≤ (1 / (2 * (K : ℝ))) * ((x i ^ 2 + x j ^ 2) / 2) := by
          have hnn : 0 ≤ (x i ^ 2 + x j ^ 2) / 2 := by positivity
          nlinarith
        have h3 : (1 / (2 * (K : ℝ))) * ((x i ^ 2 + x j ^ 2) / 2) =
            (1 / (4 * (K : ℝ))) * (x i ^ 2 + x j ^ 2) := by ring
        linarith [show x i * (-d) * x j = -(d * (x i * x j)) by ring]
    have hsum_quad : dotProduct x (G.mulVec x) = ∑ i : Fin K, ∑ j : Fin K, x i * G i j * x j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsum_ge :
        ∑ i : Fin K, ∑ j : Fin K, x i * G i j * x j ≥
          ∑ i : Fin K, ∑ j : Fin K,
            ((if i = j then (1 / 2 + 1 / (2 * (K : ℝ))) * x i ^ 2 else 0) -
              (1 / (4 * (K : ℝ))) * (x i ^ 2 + x j ^ 2)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    have hdiag :
        ∑ i : Fin K, ∑ j : Fin K, (if i = j then (1 / 2 + 1 / (2 * (K : ℝ))) * x i ^ 2 else 0) =
          (1 / 2 + 1 / (2 * (K : ℝ))) * ∑ i : Fin K, x i ^ 2 := by
      simp [Finset.mul_sum]
    have hoff :
        ∑ i : Fin K, ∑ j : Fin K, (1 / (4 * (K : ℝ))) * (x i ^ 2 + x j ^ 2) =
          (1 / 2 : ℝ) * ∑ i : Fin K, x i ^ 2 := by
      have hsplit :
          ∑ i : Fin K, ∑ j : Fin K, (x i ^ 2 + x j ^ 2) =
            2 * (K : ℝ) * ∑ i : Fin K, x i ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
      calc
        ∑ i : Fin K, ∑ j : Fin K, (1 / (4 * (K : ℝ))) * (x i ^ 2 + x j ^ 2)
            = (1 / (4 * (K : ℝ))) * ∑ i : Fin K, ∑ j : Fin K, (x i ^ 2 + x j ^ 2) := by
                simp only [← Finset.mul_sum]
        _ = (1 / (4 * (K : ℝ))) * (2 * (K : ℝ) * ∑ i : Fin K, x i ^ 2) := by rw [hsplit]
        _ = (1 / 2 : ℝ) * ∑ i : Fin K, x i ^ 2 := by
            have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
            field_simp; ring
    have hsum_sq_pos : 0 < ∑ i : Fin K, x i ^ 2 := by
      have : ∃ i, x i ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      rcases this with ⟨i₀, hi₀⟩
      exact Finset.sum_pos' (fun i _ => sq_nonneg (x i)) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
    have hlower :
        (1 / (2 * (K : ℝ))) * ∑ i : Fin K, x i ^ 2 ≤ dotProduct x (G.mulVec x) := by
      rw [hsum_quad]
      have : ∑ i : Fin K, ∑ j : Fin K,
            ((if i = j then (1 / 2 + 1 / (2 * (K : ℝ))) * x i ^ 2 else 0) -
              (1 / (4 * (K : ℝ))) * (x i ^ 2 + x j ^ 2)) =
          (1 / (2 * (K : ℝ))) * ∑ i : Fin K, x i ^ 2 := by
        simp_rw [Finset.sum_sub_distrib]
        rw [hdiag, hoff]
        ring
      linarith
    exact lt_of_lt_of_le (by positivity) hlower
  let b := hG_herm.eigenvectorBasis
  let ev := hG_herm.eigenvalues
  have hev_pos : ∀ k : Fin K, 0 < ev k := by
    intro k
    have hmul : G.mulVec (b k).ofLp = ev k • (b k).ofLp := hG_herm.mulVec_eigenvectorBasis k
    have hb_ne : (b k).ofLp ≠ 0 := by
      intro h0
      have h1 : ‖b k‖ = 1 := b.orthonormal.1 k
      have h0' : b k = 0 := by ext m; exact congrFun h0 m
      rw [h0', norm_zero] at h1
      norm_num at h1
    have hpos := hG_pos (b k).ofLp hb_ne
    rw [hmul, dotProduct_smul, smul_eq_mul] at hpos
    have hdot_one : dotProduct (b k).ofLp (b k).ofLp = 1 := by
      have hn : ‖b k‖ ^ 2 = 1 := by rw [b.orthonormal.1 k]; norm_num
      rw [norm_sq_euclidean] at hn
      simpa [dotProduct, sq] using hn
    rw [hdot_one, mul_one] at hpos
    exact hpos
  have hG_decomp : ∀ i j : Fin K, G i j = ∑ k : Fin K, ev k * (b k i) * (b k j) := by
    intro i j
    let ej : Space K := WithLp.toLp 2 (Pi.single j 1)
    have hrepr : ej = ∑ k : Fin K, inner ℝ (b k) ej • b k := (b.sum_repr' ej).symm
    have hmul_apply : (G.mulVec ej.ofLp) i = G i j := by
      simp [Matrix.mulVec, dotProduct, ej, Pi.single_apply]
    have hmul_sum :
        (G.mulVec ej.ofLp) i = ∑ k : Fin K, inner ℝ (b k) ej * (ev k * b k i) := by
      have hej_of : ej.ofLp = ∑ k : Fin K, inner ℝ (b k) ej • (b k).ofLp := by
        ext m
        have hcoord := congrArg (fun v : Space K => v.ofLp m) hrepr
        rw [space_sum_apply] at hcoord
        simpa [space_smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcoord
      rw [hej_of, Matrix.mulVec_sum]
      simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmul_k : G.mulVec (b k).ofLp = ev k • (b k).ofLp := hG_herm.mulVec_eigenvectorBasis k
      rw [hmul_k]
      change inner ℝ (b k) ej * (ev k * (b k).ofLp i) = inner ℝ (b k) ej * (ev k * (b k).ofLp i)
      rfl
    have hinner_eq : ∀ k : Fin K, inner ℝ (b k) ej = b k j := by
      intro k
      rw [inner_euclidean]
      simp [ej, Pi.single_apply]
    rw [← hmul_apply, hmul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hinner_eq k]
    ring
  have hKM : K ≤ M := by omega
  let q : Fin K → Space M := fun i =>
    WithLp.toLp 2 (fun m : Fin M =>
      if hm : m.val < K then Real.sqrt (ev ⟨m.val, hm⟩) * b ⟨m.val, hm⟩ i else 0)
  have hq_dist : ∀ i j : Fin K, i ≠ j → dist (q i) (q j) = profile K (dist (p i) (p j)) := by
    intro i j hij
    have hsq : dist (q i) (q j) ^ 2 = 1 + 1 / ((K : ℝ) * (1 + dist (p i) (p j) ^ 2)) := by
      rw [dist_sq_euclidean]
      let emb : Fin K ↪ Fin M :=
        ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hKM⟩, fun a c h => Fin.ext (Fin.mk.inj h)⟩
      have hsub :
          ∑ m : Fin M, (q i m - q j m) ^ 2 =
            ∑ m ∈ Finset.univ.map emb, (q i m - q j m) ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm_not => ?_).symm
        have hm_nlt : ¬ m.val < K := by
          intro hlt
          exact hm_not (Finset.mem_map.mpr ⟨⟨m.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [q, hm_nlt]
      rw [hsub, Finset.sum_map]
      have hterm : ∀ k : Fin K,
          (q i (emb k) - q j (emb k)) ^ 2 =
            ev k * b k i * b k i + ev k * b k j * b k j - 2 * (ev k * b k i * b k j) := by
        intro k
        have hlt : (emb k).val < K := k.isLt
        have hqik : q i (emb k) = Real.sqrt (ev k) * b k i := by
          dsimp [q, emb]
          rw [dif_pos hlt]
          rfl
        have hqjk : q j (emb k) = Real.sqrt (ev k) * b k j := by
          dsimp [q, emb]
          rw [dif_pos hlt]
          rfl
        rw [hqik, hqjk]
        have hsqev : Real.sqrt (ev k) ^ 2 = ev k := Real.sq_sqrt (hev_pos k).le
        calc
          (Real.sqrt (ev k) * b k i - Real.sqrt (ev k) * b k j) ^ 2
              = Real.sqrt (ev k) ^ 2 * (b k i ^ 2 + b k j ^ 2 - 2 * (b k i * b k j)) := by ring
          _ = ev k * (b k i ^ 2 + b k j ^ 2 - 2 * (b k i * b k j)) := by rw [hsqev]
          _ = ev k * b k i * b k i + ev k * b k j * b k j - 2 * (ev k * b k i * b k j) := by ring
      calc
        ∑ k : Fin K, (q i (emb k) - q j (emb k)) ^ 2
            = ∑ k : Fin K,
                (ev k * b k i * b k i + ev k * b k j * b k j - 2 * (ev k * b k i * b k j)) :=
              Finset.sum_congr rfl fun k _ => hterm k
        _ = (∑ k : Fin K, ev k * b k i * b k i) + (∑ k : Fin K, ev k * b k j * b k j) -
              2 * ∑ k : Fin K, ev k * b k i * b k j := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        _ = G i i + G j j - 2 * G i j := by rw [← hG_decomp i i, ← hG_decomp j j, ← hG_decomp i j]
        _ = (1 / 2 : ℝ) + (1 / 2 : ℝ) -
              2 * (-(1 / (2 * (K : ℝ) * (1 + dist (p i) (p j) ^ 2)))) := by
              simp [G, hij]
        _ = 1 + 1 / ((K : ℝ) * (1 + dist (p i) (p j) ^ 2)) := by
              have hnz : (K : ℝ) * (1 + dist (p i) (p j) ^ 2) ≠ 0 := by positivity
              field_simp [hnz]
              ring
    have hsqrt : dist (q i) (q j) = Real.sqrt (dist (q i) (q j) ^ 2) :=
      (Real.sqrt_sq dist_nonneg).symm
    rw [hsqrt, hsq]
    rfl
  by_cases hp_li : LinearIndependent ℝ p
  · rcases linear_extend_of_linearIndependent p hp_li q with ⟨T, hT⟩
    exact ⟨T, fun i j hij => by rw [hT i, hT j, hq_dist i j hij]⟩
  · rw [Fintype.linearIndependent_iff] at hp_li
    push Not at hp_li
    rcases hp_li with ⟨c, hc_sum, i₀, hci₀⟩
    have hSc_ne : (∑ i : Fin K, c i) ≠ 0 := by
      intro hSc0
      let i_zero : Fin K := ⟨0, by omega⟩
      have h_vsub :
          ∑ j : {j : Fin K // j ≠ i_zero}, c j.1 • (p j.1 -ᵥ p i_zero) = 0 := by
        have hfull : ∑ j : Fin K, c j • (p j -ᵥ p i_zero) = 0 := by
          simp only [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, hc_sum, ← Finset.sum_smul,
            hSc0, zero_smul, sub_self]
        have hsub_eq :
            ∑ j ∈ Finset.univ.erase i_zero, c j • (p j -ᵥ p i_zero) =
              ∑ j : {j : Fin K // j ≠ i_zero}, c j.1 • (p j.1 -ᵥ p i_zero) :=
          Finset.sum_subtype (Finset.univ.erase i_zero)
            (fun j => by simp only [Finset.mem_erase, Finset.mem_univ, and_true])
            (fun j => c j • (p j -ᵥ p i_zero))
        have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin K))
          (fun j => c j • (p j -ᵥ p i_zero)) (Finset.mem_univ i_zero)
        rw [vsub_self, smul_zero, zero_add, hfull] at hadd
        exact hsub_eq.symm.trans hadd
      have hli_vsub := (affineIndependent_iff_linearIndependent_vsub ℝ p i_zero).mp hp
      rw [Fintype.linearIndependent_iff] at hli_vsub
      have hcz : ∀ j : {j : Fin K // j ≠ i_zero}, c j.1 = 0 := hli_vsub _ h_vsub
      by_cases hi0 : i₀ = i_zero
      · subst hi0
        have hrem : ∑ j ∈ Finset.univ.erase i_zero, c j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          exact hcz ⟨j, (Finset.mem_erase.mp hj).1⟩
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin K)) c (Finset.mem_univ i_zero)
        rw [hSc0, hrem, add_zero] at hsplit
        exact hci₀ hsplit
      · exact hci₀ (hcz ⟨i₀, hi0⟩)
    let S_c : ℝ := ∑ i : Fin K, c i
    let w : Fin K → ℝ := fun i => S_c⁻¹ * c i
    have hw_sum : ∑ i : Fin K, w i = 1 := by
      simp only [w, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hSc_ne
    have hwp : ∑ i : Fin K, w i • p i = 0 := by
      simp only [w, mul_smul, ← Finset.smul_sum, hc_sum, smul_zero]
    let c_q : Space M := ∑ i : Fin K, w i • q i
    let q' : Fin K → Space M := fun i => q i - c_q
    have hq'_sum : ∑ i : Fin K, w i • q' i = 0 := by
      simp only [q', smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
      exact sub_self c_q
    have hq'_dist : ∀ i j : Fin K, i ≠ j → dist (q' i) (q' j) = profile K (dist (p i) (p j)) := by
      intro i j hij
      have hd : dist (q' i) (q' j) = dist (q i) (q j) := by
        simp [q', dist_eq_norm]
      rw [hd, hq_dist i j hij]
    let i_zero : Fin K := ⟨0, by omega⟩
    have hli_vsub := (affineIndependent_iff_linearIndependent_vsub ℝ p i_zero).mp hp
    rcases linear_extend_of_linearIndependent
      (fun j : {j : Fin K // j ≠ i_zero} => p j.1 -ᵥ p i_zero) hli_vsub
      (fun j : {j : Fin K // j ≠ i_zero} => q' j.1 - q' i_zero) with ⟨T, hT⟩
    have hT_all : ∀ j : Fin K, T (p j) - q' j = T (p i_zero) - q' i_zero := by
      intro j
      by_cases hj : j = i_zero
      · subst hj; rfl
      · have hj' := hT ⟨j, hj⟩
        simp only [vsub_eq_sub, map_sub] at hj'
        have hadd := eq_add_of_sub_eq hj'
        rw [hadd]
        abel
    have hdiff_zero : T (p i_zero) - q' i_zero = 0 := by
      have hsum_eq : (∑ j : Fin K, w j) • (T (p i_zero) - q' i_zero) = 0 := by
        calc
          (∑ j : Fin K, w j) • (T (p i_zero) - q' i_zero)
              = ∑ j : Fin K, w j • (T (p i_zero) - q' i_zero) := by rw [Finset.sum_smul]
          _ = ∑ j : Fin K, w j • (T (p j) - q' j) :=
                Finset.sum_congr rfl fun j _ => by rw [hT_all j]
          _ = ∑ j : Fin K, (T (w j • p j) - w j • q' j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [smul_sub, map_smul]
          _ = T (∑ j : Fin K, w j • p j) - ∑ j : Fin K, w j • q' j := by
                rw [Finset.sum_sub_distrib, ← map_sum]
          _ = 0 := by rw [hwp, hq'_sum, map_zero, sub_zero]
      rwa [hw_sum, one_smul] at hsum_eq
    have hTp : ∀ j : Fin K, T (p j) = q' j := fun j => sub_eq_zero.mp (by rw [hT_all j, hdiff_zero])
    exact ⟨T, fun i j hij => by rw [hTp i, hTp j, hq'_dist i j hij]⟩

private lemma linearIndependent_iff_exists_det_ne_zero {N k : ℕ} (w : Fin k → Space N) :
    LinearIndependent ℝ w ↔
      ∃ f : Fin k ↪ Fin N, (Matrix.of (fun i j => w i (f j))).det ≠ 0 := by
  constructor
  · intro hw
    let cols : Fin N → (Fin k → ℝ) := fun j i => w i j
    let S := Submodule.span ℝ (Set.range cols)
    have hS : S = ⊤ := by
      by_contra hS_ne
      have hy : ∃ y : Fin k → ℝ, y ∉ S := by
        by_contra h
        push Not at h
        exact hS_ne (Submodule.eq_top_iff'.mpr h)
      rcases hy with ⟨y, hy⟩
      rcases Submodule.exists_isCompl S with ⟨S', hcompl⟩
      let pS' : (Fin k → ℝ) →ₗ[ℝ] S' := Submodule.projectionOnto S' S hcompl.symm
      let ψ : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := S'.subtype.comp pS'
      have hψ_S : ∀ s ∈ S, ψ s = 0 := by
        intro s hs
        have hp0 : pS' s = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨s, hs⟩
        simp [ψ, hp0]
      have hψ_y : ψ y ≠ 0 := by
        intro h0
        have hy_sup : y ∈ S ⊔ S' := by rw [hcompl.codisjoint.eq_top]; trivial
        rcases Submodule.mem_sup.mp hy_sup with ⟨s, hs, s', hs', hadd⟩
        have hp_s : pS' s = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨s, hs⟩
        have hp_s' : pS' s' = ⟨s', hs'⟩ :=
          Submodule.projectionOnto_apply_left hcompl.symm ⟨s', hs'⟩
        have hp_y : pS' y = ⟨s', hs'⟩ := by
          rw [← hadd, map_add, hp_s, hp_s', zero_add]
        have hs'_0 : s' = 0 := by
          have : (ψ y) = s' := by simp [ψ, hp_y]
          rw [h0] at this
          exact this.symm
        rw [hs'_0, add_zero] at hadd
        exact hy (hadd ▸ hs)
      have hi₀ : ∃ i₀ : Fin k, (ψ y) i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hψ_y (funext h)
      rcases hi₀ with ⟨i₀, hi₀⟩
      let φ : (Fin k → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i₀).comp ψ
      have hφ_y : φ y ≠ 0 := hi₀
      have hφ_cols : ∀ j : Fin N, φ (cols j) = 0 := fun j => by
        simp [φ, hψ_S (cols j) (Submodule.subset_span ⟨j, rfl⟩)]
      let c : Fin k → ℝ := fun i => φ (Pi.single i 1)
      have hc_ne : ∃ i : Fin k, c i ≠ 0 := by
        by_contra hc0
        push Not at hc0
        have hy_rep : y = ∑ i : Fin k, y i • Pi.single i (1 : ℝ) := by
          ext m
          simp [Finset.sum_apply, Pi.single_apply]
        have hφ0 : φ y = 0 := by
          rw [hy_rep, map_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_smul, smul_eq_mul, show φ (Pi.single i 1) = c i from rfl, hc0 i, mul_zero]
        exact hφ_y hφ0
      have hcomb : ∑ i : Fin k, c i • w i = 0 := by
        ext j
        have hcol_rep : cols j = ∑ i : Fin k, cols j i • Pi.single i (1 : ℝ) := by
          ext m
          simp [Finset.sum_apply, Pi.single_apply]
        have h0 := hφ_cols j
        rw [hcol_rep, map_sum] at h0
        change (∑ i : Fin k, c i • w i).ofLp j = 0
        rw [space_sum_apply]
        simp only [space_smul_apply]
        rw [← h0]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]
        change c i * cols j i = cols j i * c i
        ring
      rw [Fintype.linearIndependent_iff] at hw
      rcases hc_ne with ⟨i, hi⟩
      exact hi (hw c hcomb i)
    let Tset : Finset (Finset (Fin N)) :=
      Finset.univ.filter fun t => Submodule.span ℝ (cols '' (t : Set (Fin N))) = ⊤
    have hUniv : Finset.univ ∈ Tset := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [S] using hS
    rcases Finset.exists_min_image Tset Finset.card ⟨Finset.univ, hUniv⟩ with ⟨t, ht_mem, ht_min⟩
    have ht_span : Submodule.span ℝ (cols '' (t : Set (Fin N))) = ⊤ := (Finset.mem_filter.mp ht_mem).2
    have ht_li : LinearIndependent ℝ (fun j : t => cols j.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j₀
      by_contra hcj₀
      have hcol_mem : cols j₀.1 ∈ Submodule.span ℝ (cols '' ((t.erase j₀.1 : Finset (Fin N)) : Set (Fin N))) := by
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset t) (fun j => c j • cols j.1) (Finset.mem_univ j₀)
        rw [hc] at hsplit
        have heq : cols j₀.1 = ∑ j ∈ Finset.univ.erase j₀, (-(c j / c j₀)) • cols j.1 := by
          have hsm : c j₀ • cols j₀.1 = ∑ j ∈ Finset.univ.erase j₀, (-c j) • cols j.1 := by
            simp only [neg_smul, Finset.sum_neg_distrib]
            exact eq_neg_of_add_eq_zero_left hsplit
          calc
            cols j₀.1 = (c j₀)⁻¹ • (c j₀ • cols j₀.1) := by rw [smul_smul, inv_mul_cancel₀ hcj₀, one_smul]
            _ = (c j₀)⁻¹ • ∑ j ∈ Finset.univ.erase j₀, (-c j) • cols j.1 := by rw [hsm]
            _ = ∑ j ∈ Finset.univ.erase j₀, (-(c j / c j₀)) • cols j.1 := by
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [smul_smul]
                  congr 1
                  ring
        rw [heq]
        refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨j.1, ?_, rfl⟩
        exact Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hj).1, j.2⟩
      have hspan_erase : Submodule.span ℝ (cols '' ((t.erase j₀.1 : Finset (Fin N)) : Set (Fin N))) = ⊤ := by
        rw [← ht_span]
        refine le_antisymm (Submodule.span_mono (Set.image_mono (Finset.erase_subset _ _))) ?_
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        by_cases hxj : x = j₀.1
        · subst hxj; exact hcol_mem
        · exact Submodule.subset_span ⟨x, Finset.mem_erase.mpr ⟨hxj, hx⟩, rfl⟩
      have hmem_erase : t.erase j₀.1 ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspan_erase⟩
      have hlt : (t.erase j₀.1).card < t.card := Finset.card_erase_lt_of_mem j₀.2
      exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt (ht_min _ hmem_erase))
    have ht_span' : Submodule.span ℝ (Set.range (fun j : t => cols j.1)) = ⊤ := by
      convert ht_span using 2
      ext x
      simp
    let b : Module.Basis t ℝ (Fin k → ℝ) := Module.Basis.mk ht_li (le_of_eq ht_span'.symm)
    have hcard : Fintype.card t = k := by
      have h1 := Module.finrank_eq_card_basis b
      have h2 : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
      linarith
    let e : Fin k ≃ t := Fintype.equivFinOfCardEq (by simp [hcard]) |>.symm
    let f : Fin k ↪ Fin N := ⟨fun j => (e j).1, fun a b' hab => e.injective (Subtype.ext hab)⟩
    refine ⟨f, ?_⟩
    intro hdet
    let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun i j => w i (f j))
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨c, hc_ne, hAc⟩
    have hli_f : LinearIndependent ℝ (fun j : Fin k => cols (f j)) := ht_li.comp e e.injective
    rw [Fintype.linearIndependent_iff] at hli_f
    have hsum : ∑ j : Fin k, c j • cols (f j) = 0 := by
      ext i
      have hi := congrFun hAc i
      simpa [Matrix.mulVec, dotProduct, A, cols, mul_comm] using hi
    exact hc_ne (funext (hli_f c hsum))
  · rintro ⟨f, hdet⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun i j => w i (f j))
    have hvec : Matrix.vecMul c A = 0 := by
      ext j
      have hj := congrArg (fun x : Space N => x.ofLp (f j)) hc
      rw [space_sum_apply] at hj
      simpa [Matrix.vecMul, dotProduct, A, space_smul_apply] using hj
    have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
    have hc0 : c = 0 := by
      calc
        c = Matrix.vecMul c (1 : Matrix (Fin k) (Fin k) ℝ) := by simp
        _ = Matrix.vecMul c (A * A⁻¹) := by rw [hAinv]
        _ = Matrix.vecMul (Matrix.vecMul c A) A⁻¹ := (Matrix.vecMul_vecMul c A A⁻¹).symm
        _ = 0 := by rw [hvec, Matrix.zero_vecMul]
    exact fun i => congrFun hc0 i

private lemma isOpen_affineIndependent (N k : ℕ) :
    IsOpen {p : Fin k → Space N | AffineIndependent ℝ p} := by
  by_cases hk : k ≤ 1
  · have hsub : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.mpr hk
    have huniv : {p : Fin k → Space N | AffineIndependent ℝ p} = Set.univ := by
      ext p
      simp [affineIndependent_of_subsingleton]
    rw [huniv]
    exact isOpen_univ
  · have hk2 : 2 ≤ k := by omega
    let k' := k - 1
    let i_zero : Fin k := ⟨0, by omega⟩
    let e : Fin k' ≃ {j : Fin k // j ≠ i_zero} :=
      { toFun := fun i => ⟨⟨i.val + 1, by omega⟩, by
          intro h
          have hv := congrArg Fin.val h
          simp [i_zero] at hv⟩
        invFun := fun j => ⟨j.1.val - 1, by
          have hj0 : j.1.val ≠ 0 := fun h => j.2 (Fin.ext h)
          omega⟩
        left_inv := fun i => Fin.ext (by simp)
        right_inv := fun j => by
          apply Subtype.ext
          apply Fin.ext
          have hj0 : j.1.val ≠ 0 := fun h => j.2 (Fin.ext h)
          dsimp
          omega }
    have hchar : {p : Fin k → Space N | AffineIndependent ℝ p} =
        ⋃ (f : Fin k' ↪ Fin N),
          {p : Fin k → Space N |
            (Matrix.of (fun i j => (p ⟨i.val + 1, by omega⟩ - p i_zero) (f j))).det ≠ 0} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      rw [affineIndependent_iff_linearIndependent_vsub ℝ p i_zero]
      have heq : LinearIndependent ℝ (fun j : {j : Fin k // j ≠ i_zero} => p j.1 -ᵥ p i_zero) ↔
          LinearIndependent ℝ (fun i : Fin k' => p ⟨i.val + 1, by omega⟩ - p i_zero) := by
        constructor
        · intro h; exact h.comp e e.injective
        · intro h
          convert h.comp e.symm e.symm.injective using 1
          funext j
          have hj0 : j.1.val ≠ 0 := fun h0 => j.2 (Fin.ext h0)
          simp only [Function.comp_def, vsub_eq_sub, e]
          congr 2
          exact Fin.ext (by dsimp; omega)
      rw [heq]
      exact linearIndependent_iff_exists_det_ne_zero _
    rw [hchar]
    refine isOpen_iUnion fun f => ?_
    refine isOpen_ne.preimage ?_
    refine Continuous.matrix_det ?_
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hsub : Continuous fun p : Fin k → Space N => p ⟨i.val + 1, by omega⟩ - p i_zero :=
      (continuous_apply (⟨i.val + 1, by omega⟩ : Fin k)).sub (continuous_apply i_zero)
    exact (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) (f j)).comp hsub

private def toSpace {N K : ℕ} (p : Fin K → Fin N → ℝ) : Fin K → Space N :=
  fun i => WithLp.toLp 2 (p i)

private lemma continuous_toSpace {N K : ℕ} : Continuous (@toSpace N K) := by
  refine continuous_pi fun i => ?_
  let e : (Fin N → ℝ) →ₗ[ℝ] Space N := (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap
  exact e.continuous_of_finiteDimensional.comp (continuous_apply i)

private lemma affineIndependent_toSpace_iff {N K : ℕ} (p : Fin K → Fin N → ℝ) :
    AffineIndependent ℝ (toSpace p) ↔ AffineIndependent ℝ p := by
  let e : (Fin N → ℝ) ≃ᵃ[ℝ] Space N := (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toAffineEquiv
  exact e.affineIndependent_iff

private lemma affineSpan_ne_top_of_card_le {N k : ℕ} (hk : k ≤ N)
    (p : Fin k → Fin N → ℝ) : affineSpan ℝ (Set.range p) ≠ ⊤ := by
  intro htop
  by_cases hk0 : k = 0
  · subst hk0
    have hmem : (0 : Fin N → ℝ) ∈ affineSpan ℝ (Set.range p) := by rw [htop]; trivial
    rw [Set.range_eq_empty p] at hmem
    simp at hmem
    exact (Set.notMem_empty (0 : Fin N → ℝ)) hmem
  · let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
    have hdir_top : (affineSpan ℝ (Set.range p)).direction = ⊤ := by
      rw [htop]
      simp
    let gens : Fin (k - 1) → (Fin N → ℝ) := fun j => p ⟨j.val + 1, by omega⟩ - p i0
    let S_sub := Submodule.span ℝ (Set.range gens)
    have hdir_le : (affineSpan ℝ (Set.range p)).direction ≤ S_sub := by
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self i0)]
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      dsimp only
      rw [vsub_eq_sub]
      by_cases hj : j.val = 0
      · have : j = i0 := Fin.ext hj
        subst this
        rw [sub_self]
        exact S_sub.zero_mem
      · exact Submodule.subset_span ⟨⟨j.val - 1, by omega⟩, by
          dsimp [gens]
          congr 1
          exact congrArg p (Fin.ext (by dsimp; omega))⟩
    have hSub_top : S_sub = ⊤ := top_le_iff.mp (hdir_top ▸ hdir_le)
    have hrank_le : Module.finrank ℝ S_sub ≤ k - 1 := by
      have h1 : Module.finrank ℝ S_sub ≤ (Set.range gens).toFinset.card :=
        finrank_span_le_card (Set.range gens)
      have h2 : (Set.range gens).toFinset = Finset.univ.image gens := by ext x; simp
      have h3 : (Finset.univ.image gens).card ≤ (Finset.univ : Finset (Fin (k - 1))).card :=
        Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin] at h3
      rw [h2] at h1
      exact h1.trans h3
    have hrank_eq : Module.finrank ℝ S_sub = N := by
      rw [hSub_top, finrank_top]
      exact Module.finrank_fin_fun ℝ
    omega

private lemma ae_affineIndependent (N : ℕ) :
    ∀ k : ℕ, k ≤ N + 1 → ∀ᵐ p : Fin k → Fin N → ℝ, AffineIndependent ℝ p := by
  intro k
  induction k with
  | zero =>
    intro _
    exact Filter.Eventually.of_forall fun p => affineIndependent_of_subsingleton ℝ p
  | succ k ih =>
    intro hk1
    have hk : k ≤ N := by omega
    have h_open : IsOpen {p : Fin (k + 1) → Fin N → ℝ | AffineIndependent ℝ p} := by
      have hsp := isOpen_affineIndependent N (k + 1)
      have heq : {p : Fin (k + 1) → Fin N → ℝ | AffineIndependent ℝ p} =
          (@toSpace N (k + 1)) ⁻¹' {q : Fin (k + 1) → Space N | AffineIndependent ℝ q} := by
        ext p
        exact (affineIndependent_toSpace_iff p).symm
      rw [heq]
      exact hsp.preimage continuous_toSpace
    let S : Set (Fin (k + 1) → Fin N → ℝ) := {p | AffineIndependent ℝ p}
    have hS_meas : MeasurableSet S := h_open.measurableSet
    let idx : Fin (k + 1) := Fin.last k
    let ePi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin N → ℝ) idx
    have hePi : MeasurePreserving ePi volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Fin N → ℝ) idx
    let eSwap : (Fin N → ℝ) × (Fin k → Fin N → ℝ) ≃ᵐ (Fin k → Fin N → ℝ) × (Fin N → ℝ) :=
      MeasurableEquiv.prodComm
    have heSwap : MeasurePreserving eSwap volume volume := MeasureTheory.Measure.measurePreserving_swap
    let eFull : (Fin k → Fin N → ℝ) × (Fin N → ℝ) ≃ᵐ (Fin (k + 1) → Fin N → ℝ) :=
      eSwap.symm.trans ePi.symm
    have heFull : MeasurePreserving eFull volume volume := hePi.symm.comp heSwap.symm
    have h_ae_prod : ∀ᵐ z : (Fin k → Fin N → ℝ) × (Fin N → ℝ), eFull z ∈ S := by
      have h_ih := ih (by omega)
      have h_inner : ∀ᵐ p : Fin k → Fin N → ℝ, ∀ᵐ x : Fin N → ℝ, eFull (p, x) ∈ S := by
        refine h_ih.mono fun p hp => ?_
        let aff : AffineSubspace ℝ (Fin N → ℝ) := affineSpan ℝ (Set.range p)
        have h_ne_top : aff ≠ ⊤ := affineSpan_ne_top_of_card_le hk p
        have h_ae_not_mem : ∀ᵐ x : Fin N → ℝ, x ∉ (aff : Set (Fin N → ℝ)) := by
          rw [MeasureTheory.ae_iff]
          simpa using MeasureTheory.Measure.addHaar_affineSubspace volume aff h_ne_top
        refine h_ae_not_mem.mono fun x hx => ?_
        change AffineIndependent ℝ (Fin.insertNth (α := fun _ => Fin N → ℝ) idx x p)
        by_cases hk0 : k = 0
        · subst hk0
          have : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_iff_le_one.mpr (by decide)
          exact affineIndependent_of_subsingleton ℝ (Fin.insertNth (α := fun _ => Fin N → ℝ) idx x p)
        · let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
          let i0' : Fin (k + 1) := i0.castSucc
          let q : Fin (k + 1) → Fin N → ℝ := Fin.insertNth (α := fun _ => Fin N → ℝ) idx x p
          rw [affineIndependent_iff_linearIndependent_vsub ℝ q i0']
          rw [Fintype.linearIndependent_iff]
          intro c hc m
          let m_last : {j : Fin (k + 1) // j ≠ i0'} := ⟨idx, by
            intro h
            have hv := congrArg Fin.val h
            simp [idx, i0', i0] at hv
            omega⟩
          have hq_cast : ∀ j : Fin k, q j.castSucc = p j := fun j => by
            dsimp [q, idx]
            rw [← Fin.succAbove_last]
            exact Fin.insertNth_apply_succAbove (α := fun _ => Fin N → ℝ) (Fin.last k) x p j
          have hq_last : q idx = x :=
            Fin.insertNth_apply_same (α := fun _ => Fin N → ℝ) idx x p
          have h_split :
              c m_last • (x - p i0) +
                ∑ j : {j : Fin k // j ≠ i0},
                  c ⟨j.1.castSucc, fun h => j.2 (Fin.castSucc_inj.mp h)⟩ • (p j.1 - p i0) = 0 := by
            let e_sub : Option {j : Fin k // j ≠ i0} ≃ {j : Fin (k + 1) // j ≠ i0'} :=
              { toFun := fun o => match o with
                  | none => m_last
                  | some j => ⟨j.1.castSucc, fun h => j.2 (Fin.castSucc_inj.mp h)⟩
                invFun := fun r =>
                  if hr : r.1 = idx then none
                  else some ⟨⟨r.1.val, by have := r.1.isLt; have := Fin.val_ne_of_ne hr; simp [idx] at this; omega⟩,
                    fun h => by
                      have hv : r.1.val = i0.val := congrArg Fin.val h
                      exact r.2 (Fin.ext hv)⟩
                left_inv := fun o => by
                  cases o with
                  | none => simp [m_last]
                  | some j =>
                    have hne : j.1.castSucc ≠ idx := by
                      intro h
                      have := congrArg Fin.val h
                      simp [idx] at this
                      omega
                    simp [hne]
                right_inv := fun r => by
                  by_cases hr : r.1 = idx
                  · simp [hr]; exact Subtype.ext hr.symm
                  · simp [hr] }
            have hsum_eq := Fintype.sum_equiv e_sub
              (fun o => c (e_sub o) • (q (e_sub o).1 -ᵥ q i0'))
              (fun r => c r • (q r.1 -ᵥ q i0')) (fun _ => rfl)
            rw [← hc, ← hsum_eq, Fintype.sum_option]
            have h1 : q m_last.1 -ᵥ q i0' = x - p i0 := by
              simp [m_last, hq_last, i0', hq_cast i0, vsub_eq_sub]
            have h2 : ∀ j : {j : Fin k // j ≠ i0},
                q j.1.castSucc -ᵥ q i0' = p j.1 - p i0 := fun j => by
              simp [hq_cast j.1, i0', hq_cast i0, vsub_eq_sub]
            dsimp only [e_sub, Equiv.coe_fn_mk]
            rw [h1]
            simp only [h2]
          by_cases hclast : c m_last = 0
          · rw [hclast, zero_smul, zero_add] at h_split
            have hli_p := (affineIndependent_iff_linearIndependent_vsub ℝ p i0).mp hp
            rw [Fintype.linearIndependent_iff] at hli_p
            have hcz := hli_p (fun j => c ⟨j.1.castSucc, fun h => j.2 (Fin.castSucc_inj.mp h)⟩) (by
              simpa [vsub_eq_sub] using h_split)
            by_cases hm : m = m_last
            · rw [hm, hclast]
            · have hm_lt : m.1.val < k := by
                have hne : m.1 ≠ idx := fun h => hm (Subtype.ext h)
                have hval : m.1.val ≠ k := fun h => hne (Fin.ext h)
                have := m.1.isLt
                omega
              let j : Fin k := ⟨m.1.val, hm_lt⟩
              have hjne : j ≠ i0 := fun h => m.2 (Fin.ext (congrArg Fin.val h : j.val = i0'.val))
              have hmeq : m = ⟨j.castSucc, fun h => hjne (Fin.castSucc_inj.mp h)⟩ := by
                apply Subtype.ext; apply Fin.ext; rfl
              rw [hmeq]
              exact hcz ⟨j, hjne⟩
          · exfalso
            have hx_sub : x - p i0 ∈ aff.direction := by
              have heq : x - p i0 = ∑ j : {j : Fin k // j ≠ i0},
                  (-(c ⟨j.1.castSucc, fun h => j.2 (Fin.castSucc_inj.mp h)⟩ / c m_last)) •
                    (p j.1 - p i0) := by
                have hsm : c m_last • (x - p i0) =
                    ∑ j : {j : Fin k // j ≠ i0},
                      (-c ⟨j.1.castSucc, fun h => j.2 (Fin.castSucc_inj.mp h)⟩) • (p j.1 - p i0) := by
                  simp only [neg_smul, Finset.sum_neg_distrib]
                  exact eq_neg_of_add_eq_zero_left h_split
                calc
                  x - p i0 = (c m_last)⁻¹ • (c m_last • (x - p i0)) := by
                      rw [smul_smul, inv_mul_cancel₀ hclast, one_smul]
                  _ = (c m_last)⁻¹ • _ := by rw [hsm]
                  _ = _ := by
                      rw [Finset.smul_sum]
                      refine Finset.sum_congr rfl fun j _ => ?_
                      rw [smul_smul]
                      congr 1
                      ring
              rw [heq]
              refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
              exact AffineSubspace.vsub_mem_direction
                (subset_affineSpan ℝ (Set.range p) (Set.mem_range_self j.1))
                (subset_affineSpan ℝ (Set.range p) (Set.mem_range_self i0))
            have hx_mem : x ∈ aff := by
              have hadd := AffineSubspace.vadd_mem_of_mem_direction hx_sub
                (subset_affineSpan ℝ (Set.range p) (Set.mem_range_self i0))
              simpa using hadd
            exact hx hx_mem
      have hpre_meas : MeasurableSet (eFull ⁻¹' S)ᶜ := (hS_meas.preimage eFull.measurable).compl
      have hvol_zero : (volume : Measure ((Fin k → Fin N → ℝ) × (Fin N → ℝ))) (eFull ⁻¹' S)ᶜ = 0 := by
        change (volume.prod volume) (eFull ⁻¹' S)ᶜ = 0
        rw [MeasureTheory.Measure.prod_apply hpre_meas]
        have h_ae_zero : ∀ᵐ p : Fin k → Fin N → ℝ, volume (Prod.mk p ⁻¹' (eFull ⁻¹' S)ᶜ) = 0 := by
          refine h_inner.mono fun p hp => ?_
          have h_eq : Prod.mk p ⁻¹' (eFull ⁻¹' S)ᶜ = {x : Fin N → ℝ | ¬ (eFull (p, x) ∈ S)} := rfl
          rw [h_eq]
          exact MeasureTheory.ae_iff.mp hp
        calc
          ∫⁻ p, volume (Prod.mk p ⁻¹' (eFull ⁻¹' S)ᶜ) = ∫⁻ (_ : Fin k → Fin N → ℝ), (0 : ENNReal) :=
            lintegral_congr_ae h_ae_zero
          _ = 0 := lintegral_zero
      rw [MeasureTheory.ae_iff]
      rw [show {a | ¬ (eFull a ∈ S)} = (eFull ⁻¹' S)ᶜ from rfl]
      exact hvol_zero
    have hS_compl : volume Sᶜ = 0 := by
      have hpre_eq := heFull.measure_preimage hS_meas.compl.nullMeasurableSet
      have hpre_zero : volume (eFull ⁻¹' Sᶜ) = 0 := by
        rw [show eFull ⁻¹' Sᶜ = {a | ¬ (eFull a ∈ S)} from rfl]
        exact MeasureTheory.ae_iff.mp h_ae_prod
      exact hpre_eq.symm.trans hpre_zero
    rw [MeasureTheory.ae_iff]
    rw [show {a : Fin (k + 1) → Fin N → ℝ | ¬ AffineIndependent ℝ a} = Sᶜ from rfl]
    exact hS_compl

private lemma dense_affineIndependent (N K : ℕ) (hKN : K ≤ N + 1) :
    Dense {p : Fin K → Space N | AffineIndependent ℝ p} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  let U₀ : Set (Fin K → Fin N → ℝ) := (@toSpace N K) ⁻¹' U
  have hU₀_open : IsOpen U₀ := hU.preimage continuous_toSpace
  have hU₀_ne : U₀.Nonempty := by
    rcases hUne with ⟨q, hq⟩
    refine ⟨fun i => (q i).ofLp, ?_⟩
    have hinv : toSpace (fun i => (q i).ofLp) = q := by
      ext i m; rfl
    change toSpace (fun i => (q i).ofLp) ∈ U
    rw [hinv]
    exact hq
  have hpos : 0 < volume U₀ := hU₀_open.measure_pos volume hU₀_ne
  have hae := ae_affineIndependent N K hKN
  by_contra hdisj
  have hsub : U₀ ⊆ {p : Fin K → Fin N → ℝ | ¬ AffineIndependent ℝ p} := by
    intro p hp haff
    apply hdisj
    refine ⟨toSpace p, hp, ?_⟩
    exact (affineIndependent_toSpace_iff p).mpr haff
  have hzero : volume U₀ = 0 := measure_mono_null hsub (MeasureTheory.ae_iff.mp hae)
  exact hpos.ne' hzero

private lemma impossible_no_realizes {N M K : ℕ} (hN : 0 < N) (hNK : N + 2 ≤ K)
    (p : Fin K → Space N) (w : Fin (N + 1) → ℝ)
    (hw_pos : ∀ j : Fin (N + 1), 0 < w j) (hw_sum : ∑ j : Fin (N + 1), w j = 1)
    (hw_pt : ∑ j : Fin (N + 1), w j • p ⟨j.val, by omega⟩ = p ⟨N + 1, by omega⟩)
    (hp_dist : ∀ i j : Fin (N + 1), i ≠ j →
      dist (p ⟨N + 1, by omega⟩) (p ⟨i.val, by omega⟩) <
        dist (p ⟨i.val, by omega⟩) (p ⟨j.val, by omega⟩))
    (f : ℝ → ℝ) (hf : StrictAntiOn f (Ici 0)) : ¬ realizes M p f := by
  rintro ⟨T, hT⟩
  let uq : Fin (N + 1) → Space M := fun j => T (p ⟨j.val, by omega⟩) - T (p ⟨N + 1, by omega⟩)
  have hlin : ∑ j : Fin (N + 1), w j • (p ⟨j.val, by omega⟩ - p ⟨N + 1, by omega⟩) = 0 := by
    have hsub : ∑ j : Fin (N + 1), w j • (p ⟨j.val, by omega⟩ - p ⟨N + 1, by omega⟩) =
        (∑ j : Fin (N + 1), w j • p ⟨j.val, by omega⟩) -
          (∑ j : Fin (N + 1), w j) • p ⟨N + 1, by omega⟩ := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_smul]
    rw [hsub, hw_pt, hw_sum, one_smul, sub_self]
  have huq_sum : ∑ j : Fin (N + 1), w j • uq j = 0 := by
    have h0 := congrArg T hlin
    rw [map_sum, map_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [uq]
    rw [map_smul, map_sub]
  let j0 : Fin (N + 1) := ⟨0, by omega⟩
  let j1 : Fin (N + 1) := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := fun h => by
    have := congrArg Fin.val h
    simp [j0, j1] at this
  have hnorm_lt : ∀ j : Fin (N + 1), j ≠ j0 → ‖uq j0 - uq j‖ < ‖uq j0‖ := by
    intro j hj
    have hjne : (⟨j0.val, by omega⟩ : Fin K) ≠ ⟨j.val, by omega⟩ := by
      intro h
      have hv := congrArg (@Fin.val K) h
      dsimp at hv
      exact hj (Fin.ext hv.symm)
    have hj0N : (⟨j0.val, by omega⟩ : Fin K) ≠ ⟨N + 1, by omega⟩ := by
      intro h
      have hv := congrArg (@Fin.val K) h
      dsimp at hv
      change 0 = N + 1 at hv
      omega
    have hdiff_uq : uq j0 - uq j = T (p ⟨j0.val, by omega⟩) - T (p ⟨j.val, by omega⟩) := by
      dsimp [uq]
      abel
    have hL : ‖uq j0 - uq j‖ = f (dist (p ⟨j0.val, by omega⟩) (p ⟨j.val, by omega⟩)) := by
      rw [hdiff_uq, ← dist_eq_norm]
      exact hT ⟨j0.val, by omega⟩ ⟨j.val, by omega⟩ hjne
    have hR' : ‖uq j0‖ = f (dist (p ⟨N + 1, by omega⟩) (p ⟨j0.val, by omega⟩)) := by
      have h1 : ‖uq j0‖ = dist (T (p ⟨j0.val, by omega⟩)) (T (p ⟨N + 1, by omega⟩)) := by
        rw [dist_eq_norm]
      rw [h1, hT ⟨j0.val, by omega⟩ ⟨N + 1, by omega⟩ hj0N, dist_comm]
    rw [hL, hR']
    exact hf dist_nonneg dist_nonneg (hp_dist j0 j (Ne.symm hj))
  have huq0_pos : 0 < ‖uq j0‖ := by
    have hlt := hnorm_lt j1 (Ne.symm hj01)
    exact lt_of_le_of_lt (norm_nonneg _) hlt
  have hinner_pos : ∀ j : Fin (N + 1), 0 < inner ℝ (uq j0) (uq j) := by
    intro j
    by_cases hj : j = j0
    · subst hj
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos huq0_pos
    · have hlt := hnorm_lt j hj
      have hsq : ‖uq j0 - uq j‖ ^ 2 < ‖uq j0‖ ^ 2 := by nlinarith [norm_nonneg (uq j0 - uq j)]
      rw [norm_sub_sq_real] at hsq
      have hn : 0 ≤ ‖uq j‖ ^ 2 := sq_nonneg _
      linarith
  have hsum_pos : 0 < ∑ j : Fin (N + 1), w j * inner ℝ (uq j0) (uq j) := by
    refine Finset.sum_pos (fun j _ => mul_pos (hw_pos j) (hinner_pos j)) Finset.univ_nonempty
  have hsum_zero : ∑ j : Fin (N + 1), w j * inner ℝ (uq j0) (uq j) = 0 := by
    have h0 : inner ℝ (uq j0) (∑ j : Fin (N + 1), w j • uq j) = 0 := by
      rw [huq_sum, inner_zero_right]
    rw [inner_sum] at h0
    simp_rw [real_inner_smul_right] at h0
    exact h0
  linarith

private lemma impossible_regime {N M K : ℕ} (hN : 0 < N) (hNK : N + 2 ≤ K)
    (R : ℝ) (hR : 0 < R) :
    ∃ U : Set (Fin K → Space N),
      IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U, Function.Injective p ∧
        (∀ i, ‖p i‖ < R) ∧ ∀ f : ℝ → ℝ, StrictAntiOn f (Ici 0) → ¬ realizes M p f := by
  let e : Fin N → Space N := fun j => WithLp.toLp 2 (Pi.single j 1)
  have he_inner : ∀ j k : Fin N, inner ℝ (e j) (e k) = if j = k then 1 else 0 := by
    intro j k
    rw [inner_euclidean]
    by_cases hjk : j = k
    · subst hjk; simp [e, Pi.single_apply]
    · simp only [if_neg hjk]
      refine Finset.sum_eq_zero fun m _ => ?_
      change (e j).ofLp m * (e k).ofLp m = 0
      by_cases hm : m = j
      · subst hm
        simp [e, hjk]
      · simp [e, hm]
  let u : Space N := ∑ j : Fin N, e j
  have hu_sq : ‖u‖ ^ 2 = (N : ℝ) := by
    rw [norm_sq_euclidean]
    have hcoord : ∀ m : Fin N, u m = 1 := fun m => by
      change (∑ j : Fin N, e j).ofLp m = 1
      rw [space_sum_apply]
      simp [e, Pi.single_apply]
    simp [hcoord]
  have heu : ∀ j : Fin N, inner ℝ (e j) u = 1 := fun j => by
    simp only [u, inner_sum, he_inner]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  let t : ℝ := (1 + Real.sqrt ((N : ℝ) + 1)) / (N : ℝ)
  let α : ℝ := (t + 1) / ((N : ℝ) + 1)
  let β : ℝ := (N : ℝ) * α - 1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN10 : (N : ℝ) + 1 ≠ 0 := by positivity
  let v₀ : Fin (N + 1) → Space N := fun i =>
    if hi : i.val < N then e ⟨i.val, hi⟩ - α • u else β • u
  have hv₀_sum : ∑ i : Fin (N + 1), v₀ i = 0 := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin N, v₀ i.castSucc = ∑ i : Fin N, (e i - α • u) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [v₀, i.isLt]
    have h2 : v₀ (Fin.last N) = β • u := by
      simp [v₀]
    rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hcoeff : (1 : ℝ) - (N : ℝ) * α + β = 0 := by simp [β]
    change u - ((N : ℝ) * α) • u + β • u = 0
    have heq : u - ((N : ℝ) * α) • u + β • u = (1 - (N : ℝ) * α + β) • u := by module
    rw [heq, hcoeff, zero_smul]
  have hv₀_dist_sq : ∀ i j : Fin (N + 1), i ≠ j → dist (v₀ i) (v₀ j) ^ 2 = 2 := by
    have hsqrt_sq : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have ht_eq : (N : ℝ) * t ^ 2 - 2 * t + 1 = 2 := by
      dsimp [t]
      field_simp
      nlinarith [hsqrt_sq]
    have hab : α + β = t := by
      dsimp [α, β]
      field_simp
      ring
    intro i j hij
    rw [dist_eq_norm]
    by_cases hi : i.val < N <;> by_cases hj : j.val < N
    · have hvi : v₀ i = e ⟨i.val, hi⟩ - α • u := dif_pos hi
      have hvj : v₀ j = e ⟨j.val, hj⟩ - α • u := dif_pos hj
      have hne : (⟨i.val, hi⟩ : Fin N) ≠ ⟨j.val, hj⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
      rw [hvi, hvj, show (e ⟨i.val, hi⟩ - α • u) - (e ⟨j.val, hj⟩ - α • u) =
          e ⟨i.val, hi⟩ - e ⟨j.val, hj⟩ by module]
      rw [norm_sub_sq_real]
      have hn1 : ‖e ⟨i.val, hi⟩‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he_inner]; simp
      have hn2 : ‖e ⟨j.val, hj⟩‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he_inner]; simp
      rw [hn1, hn2, he_inner, if_neg hne]
      ring
    · have hvi : v₀ i = e ⟨i.val, hi⟩ - α • u := dif_pos hi
      have hvj : v₀ j = β • u := dif_neg hj
      rw [hvi, hvj, show (e ⟨i.val, hi⟩ - α • u) - β • u = e ⟨i.val, hi⟩ - (α + β) • u by module, hab]
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hn1 : ‖e ⟨i.val, hi⟩‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he_inner]; simp
      rw [hn1, heu, hu_sq]
      linarith
    · have hvi : v₀ i = β • u := dif_neg hi
      have hvj : v₀ j = e ⟨j.val, hj⟩ - α • u := dif_pos hj
      rw [hvi, hvj, show β • u - (e ⟨j.val, hj⟩ - α • u) = (α + β) • u - e ⟨j.val, hj⟩ by module, hab]
      rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hn2 : ‖e ⟨j.val, hj⟩‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he_inner]; simp
      have hue : inner ℝ u (e ⟨j.val, hj⟩) = 1 := by rw [real_inner_comm]; exact heu _
      rw [hn2, hue, hu_sq]
      linarith
    · exfalso
      have hiN : i.val = N := by omega
      have hjN : j.val = N := by omega
      exact hij (Fin.ext (hiN.trans hjN.symm))
  have hv₀_norm_sq : ∀ i : Fin (N + 1), ‖v₀ i‖ ^ 2 = (N : ℝ) / ((N : ℝ) + 1) := by
    have hsum_row : ∀ i : Fin (N + 1),
        ∑ k : Fin (N + 1), ‖v₀ i - v₀ k‖ ^ 2 =
          ((N : ℝ) + 1) * ‖v₀ i‖ ^ 2 + ∑ k : Fin (N + 1), ‖v₀ k‖ ^ 2 := by
      intro i
      have hterm : ∀ k : Fin (N + 1),
          ‖v₀ i - v₀ k‖ ^ 2 = ‖v₀ i‖ ^ 2 - 2 * inner ℝ (v₀ i) (v₀ k) + ‖v₀ k‖ ^ 2 :=
        fun k => norm_sub_sq_real (v₀ i) (v₀ k)
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [← Finset.mul_sum, ← inner_sum, hv₀_sum, inner_zero_right, mul_zero, sub_zero]
    have hsum_dist : ∀ i : Fin (N + 1),
        ∑ k : Fin (N + 1), ‖v₀ i - v₀ k‖ ^ 2 = 2 * (N : ℝ) := by
      intro i
      have heq : ∑ k : Fin (N + 1), ‖v₀ i - v₀ k‖ ^ 2 =
          ∑ k : Fin (N + 1), if k = i then (0 : ℝ) else 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with h
        · subst h; simp
        · exact hv₀_dist_sq i k (Ne.symm h)
      rw [heq, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    have htot : ∑ k : Fin (N + 1), ‖v₀ k‖ ^ 2 = (N : ℝ) := by
      have h1 : ∑ i : Fin (N + 1), ∑ k : Fin (N + 1), ‖v₀ i - v₀ k‖ ^ 2 =
          ∑ i : Fin (N + 1), (((N : ℝ) + 1) * ‖v₀ i‖ ^ 2 + ∑ k : Fin (N + 1), ‖v₀ k‖ ^ 2) :=
        Finset.sum_congr rfl fun i _ => hsum_row i
      have h2 : ∑ i : Fin (N + 1), ∑ k : Fin (N + 1), ‖v₀ i - v₀ k‖ ^ 2 =
          ∑ i : Fin (N + 1), (2 * (N : ℝ)) :=
        Finset.sum_congr rfl fun i _ => hsum_dist i
      rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one] at h1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h1
      have hmul : 2 * ((N : ℝ) + 1) * ∑ k : Fin (N + 1), ‖v₀ k‖ ^ 2 = 2 * ((N : ℝ) + 1) * (N : ℝ) := by
        linarith
      exact mul_left_cancel₀ (by positivity) hmul
    intro i
    have hi := hsum_row i
    rw [hsum_dist i, htot] at hi
    have heq : ((N : ℝ) + 1) * ‖v₀ i‖ ^ 2 = (N : ℝ) := by linarith
    exact eq_div_of_mul_eq hN10 (by linarith)
  let p₀ : Fin K → Space N := fun i =>
    if hi : i.val < N + 1 then (R / 4) • v₀ ⟨i.val, hi⟩
    else if i.val = N + 1 then 0
    else ((R / 16) / ((i.val : ℝ) + 1)) • e ⟨0, hN⟩
  let M_mat : (Fin K → Space N) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun p a j =>
    if ha : a.val < N then p ⟨j.val, by omega⟩ ⟨a.val, ha⟩ else 1
  let rhs : (Fin K → Space N) → Fin (N + 1) → ℝ := fun p a =>
    if ha : a.val < N then p ⟨N + 1, by omega⟩ ⟨a.val, ha⟩ else 1
  let U : Set (Fin K → Space N) :=
    {p | (∀ i j : Fin K, i ≠ j → p i ≠ p j) ∧
         (∀ i : Fin K, ‖p i‖ < R) ∧
         (M_mat p).det ≠ 0 ∧
         (∀ j : Fin (N + 1), 0 < (M_mat p).det * ((M_mat p).adjugate.mulVec (rhs p)) j) ∧
         (∀ i j : Fin (N + 1), i ≠ j →
           dist (p ⟨N + 1, by omega⟩) (p ⟨i.val, by omega⟩) <
             dist (p ⟨i.val, by omega⟩) (p ⟨j.val, by omega⟩))}
  refine ⟨U, ?_, ?_, ?_⟩
  · have h_open1 : IsOpen {p : Fin K → Space N | ∀ i j : Fin K, i ≠ j → p i ≠ p j} := by
      have heq : {p : Fin K → Space N | ∀ i j : Fin K, i ≠ j → p i ≠ p j} =
          ⋂ (i : Fin K) (j : Fin K), {p : Fin K → Space N | i ≠ j → p i ≠ p j} := by
        ext p; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      by_cases hij : i = j
      · have : {p : Fin K → Space N | i ≠ j → p i ≠ p j} = Set.univ := by ext p; simp [hij]
        rw [this]; exact isOpen_univ
      · have : {p : Fin K → Space N | i ≠ j → p i ≠ p j} = {p : Fin K → Space N | p i ≠ p j} := by
          ext p; simp [hij]
        rw [this]
        exact (isClosed_eq (continuous_apply i) (continuous_apply j)).isOpen_compl
    have h_open2 : IsOpen {p : Fin K → Space N | ∀ i : Fin K, ‖p i‖ < R} := by
      have heq : {p : Fin K → Space N | ∀ i : Fin K, ‖p i‖ < R} =
          ⋂ i : Fin K, {p : Fin K → Space N | ‖p i‖ < R} := by ext p; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_norm.comp (continuous_apply i)) continuous_const
    have hM_cont : Continuous M_mat := by
      refine continuous_pi fun a => continuous_pi fun j => ?_
      by_cases ha : a.val < N
      · simp only [M_mat, dif_pos ha]
        exact (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) ⟨a.val, ha⟩).comp
          (continuous_apply (⟨j.val, by omega⟩ : Fin K))
      · simp only [M_mat, dif_neg ha]
        exact continuous_const
    have hrhs_cont : ∀ a, Continuous fun p : Fin K → Space N => rhs p a := by
      intro a
      by_cases ha : a.val < N
      · simp only [rhs, dif_pos ha]
        exact (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) ⟨a.val, ha⟩).comp
          (continuous_apply (⟨N + 1, by omega⟩ : Fin K))
      · simp only [rhs, dif_neg ha]
        exact continuous_const
    have hdet_cont : Continuous fun p : Fin K → Space N => (M_mat p).det :=
      Continuous.matrix_det hM_cont
    have hadj_all : Continuous fun p : Fin K → Space N => (M_mat p).adjugate :=
      Continuous.matrix_adjugate hM_cont
    have hadj_cont : ∀ j a, Continuous fun p : Fin K → Space N => (M_mat p).adjugate j a :=
      fun j a => (continuous_apply a).comp ((continuous_apply j).comp hadj_all)
    have h_open3 : IsOpen {p : Fin K → Space N | (M_mat p).det ≠ 0} :=
      isOpen_ne.preimage hdet_cont
    have h_open4 : IsOpen {p : Fin K → Space N |
        ∀ j : Fin (N + 1), 0 < (M_mat p).det * ((M_mat p).adjugate.mulVec (rhs p)) j} := by
      have heq : {p : Fin K → Space N |
          ∀ j : Fin (N + 1), 0 < (M_mat p).det * ((M_mat p).adjugate.mulVec (rhs p)) j} =
          ⋂ j : Fin (N + 1), {p : Fin K → Space N |
            0 < (M_mat p).det * ((M_mat p).adjugate.mulVec (rhs p)) j} := by ext p; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_
      refine hdet_cont.mul ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun a _ => (hadj_cont j a).mul (hrhs_cont a)
    have h_open5 : IsOpen {p : Fin K → Space N | ∀ i j : Fin (N + 1), i ≠ j →
        dist (p ⟨N + 1, by omega⟩) (p ⟨i.val, by omega⟩) <
          dist (p ⟨i.val, by omega⟩) (p ⟨j.val, by omega⟩)} := by
      have heq : {p : Fin K → Space N | ∀ i j : Fin (N + 1), i ≠ j →
          dist (p ⟨N + 1, by omega⟩) (p ⟨i.val, by omega⟩) <
            dist (p ⟨i.val, by omega⟩) (p ⟨j.val, by omega⟩)} =
          ⋂ (i : Fin (N + 1)) (j : Fin (N + 1)), {p : Fin K → Space N | i ≠ j →
            dist (p ⟨N + 1, by omega⟩) (p ⟨i.val, by omega⟩) <
              dist (p ⟨i.val, by omega⟩) (p ⟨j.val, by omega⟩)} := by ext p; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      by_cases hij : i = j
      · have : {p : Fin K → Space N | i ≠ j →
            dist (p ⟨N + 1, by omega⟩) (p ⟨i.val, by omega⟩) <
              dist (p ⟨i.val, by omega⟩) (p ⟨j.val, by omega⟩)} = Set.univ := by ext p; simp [hij]
        rw [this]; exact isOpen_univ
      · have : {p : Fin K → Space N | i ≠ j →
            dist (p ⟨N + 1, by omega⟩) (p ⟨i.val, by omega⟩) <
              dist (p ⟨i.val, by omega⟩) (p ⟨j.val, by omega⟩)} =
            {p : Fin K → Space N |
              dist (p ⟨N + 1, by omega⟩) (p ⟨i.val, by omega⟩) <
                dist (p ⟨i.val, by omega⟩) (p ⟨j.val, by omega⟩)} := by ext p; simp [hij]
        rw [this]
        exact isOpen_lt
          ((continuous_apply (⟨N + 1, by omega⟩ : Fin K)).dist (continuous_apply (⟨i.val, by omega⟩ : Fin K)))
          ((continuous_apply (⟨i.val, by omega⟩ : Fin K)).dist (continuous_apply (⟨j.val, by omega⟩ : Fin K)))
    exact h_open1.inter (h_open2.inter (h_open3.inter (h_open4.inter h_open5)))
  · refine ⟨p₀, ?_⟩
    have he0_norm : ‖e ⟨0, hN⟩‖ = 1 := by
      have hsq : ‖e ⟨0, hN⟩‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he_inner]; simp
      nlinarith [norm_nonneg (e ⟨0, hN⟩)]
    have hp₀_lt_norm : ∀ i : Fin (N + 1), ‖p₀ ⟨i.val, by omega⟩‖ < R / 4 := by
      intro i
      have hpv : p₀ ⟨i.val, by omega⟩ = (R / 4) • v₀ i := dif_pos i.isLt
      rw [hpv, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hv1 : ‖v₀ i‖ < 1 := by
        have hsq : ‖v₀ i‖ ^ 2 < 1 ^ 2 := by
          rw [hv₀_norm_sq i]
          rw [one_pow, div_lt_one (by positivity)]
          linarith
        nlinarith [norm_nonneg (v₀ i)]
      nlinarith
    have hp₀_ge_norm : ∀ i : Fin (N + 1), (R / 4) ^ 2 / 2 ≤ ‖p₀ ⟨i.val, by omega⟩‖ ^ 2 := by
      intro i
      have hpv : p₀ ⟨i.val, by omega⟩ = (R / 4) • v₀ i := dif_pos i.isLt
      rw [hpv, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, hv₀_norm_sq i]
      have hhalf : (1 / 2 : ℝ) ≤ (N : ℝ) / ((N : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      nlinarith [sq_nonneg (R / 4)]
    have hp₀_inj : ∀ i j : Fin K, i ≠ j → p₀ i ≠ p₀ j := by
      intro i j hij hEq
      by_cases hi : i.val < N + 1 <;> by_cases hj : j.val < N + 1
      · have hvi : p₀ i = (R / 4) • v₀ ⟨i.val, hi⟩ := dif_pos hi
        have hvj : p₀ j = (R / 4) • v₀ ⟨j.val, hj⟩ := dif_pos hj
        have hne : (⟨i.val, hi⟩ : Fin (N + 1)) ≠ ⟨j.val, hj⟩ :=
          fun h => hij (Fin.ext (Fin.mk.inj h))
        have hdist : dist (p₀ i) (p₀ j) ^ 2 = (R / 4) ^ 2 * 2 := by
          rw [hvi, hvj, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity), mul_pow, ← dist_eq_norm, hv₀_dist_sq _ _ hne]
        rw [hEq, dist_self] at hdist
        have : (0 : ℝ) < (R / 4) ^ 2 * 2 := by positivity
        linarith
      · have hge := hp₀_ge_norm ⟨i.val, hi⟩
        have hlt : ‖p₀ j‖ ^ 2 < (R / 4) ^ 2 / 2 := by
          by_cases hj1 : j.val = N + 1
          · have : p₀ j = 0 := by dsimp [p₀]; rw [dif_neg hj, if_pos hj1]
            rw [this, norm_zero, zero_pow (by norm_num)]
            positivity
          · have hlt2 : ‖p₀ j‖ ≤ R / 16 := by
              have hdef : p₀ j = ((R / 16) / ((j.val : ℝ) + 1)) • e ⟨0, hN⟩ := by
                dsimp [p₀]; rw [dif_neg hj, if_neg hj1]
              rw [hdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0_norm, mul_one]
              exact div_le_self (by positivity) (by linarith)
            have : ‖p₀ j‖ ^ 2 ≤ (R / 16) ^ 2 := by nlinarith [norm_nonneg (p₀ j)]
            nlinarith
        rw [← hEq] at hlt
        linarith
      · have hge := hp₀_ge_norm ⟨j.val, hj⟩
        have hlt : ‖p₀ i‖ ^ 2 < (R / 4) ^ 2 / 2 := by
          by_cases hi1 : i.val = N + 1
          · have : p₀ i = 0 := by dsimp [p₀]; rw [dif_neg hi, if_pos hi1]
            rw [this, norm_zero, zero_pow (by norm_num)]
            positivity
          · have hlt2 : ‖p₀ i‖ ≤ R / 16 := by
              have hdef : p₀ i = ((R / 16) / ((i.val : ℝ) + 1)) • e ⟨0, hN⟩ := by
                dsimp [p₀]; rw [dif_neg hi, if_neg hi1]
              rw [hdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0_norm, mul_one]
              exact div_le_self (by positivity) (by linarith)
            have : ‖p₀ i‖ ^ 2 ≤ (R / 16) ^ 2 := by nlinarith [norm_nonneg (p₀ i)]
            nlinarith
        rw [hEq] at hlt
        linarith
      · by_cases hi1 : i.val = N + 1 <;> by_cases hj1 : j.val = N + 1
        · exact hij (Fin.ext (hi1.trans hj1.symm))
        · have hpi : p₀ i = 0 := by dsimp [p₀]; rw [dif_neg hi, if_pos hi1]
          have hpj : p₀ j = ((R / 16) / ((j.val : ℝ) + 1)) • e ⟨0, hN⟩ := by
            dsimp [p₀]; rw [dif_neg hj, if_neg hj1]
          have hnorm : 0 < ‖p₀ j‖ := by
            rw [hpj, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0_norm, mul_one]
            positivity
          rw [← hEq, hpi, norm_zero] at hnorm
          linarith
        · have hpj : p₀ j = 0 := by dsimp [p₀]; rw [dif_neg hj, if_pos hj1]
          have hpi : p₀ i = ((R / 16) / ((i.val : ℝ) + 1)) • e ⟨0, hN⟩ := by
            dsimp [p₀]; rw [dif_neg hi, if_neg hi1]
          have hnorm : 0 < ‖p₀ i‖ := by
            rw [hpi, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0_norm, mul_one]
            positivity
          rw [hEq, hpj, norm_zero] at hnorm
          linarith
        · have hpi : p₀ i = ((R / 16) / ((i.val : ℝ) + 1)) • e ⟨0, hN⟩ := by
            dsimp [p₀]; rw [dif_neg hi, if_neg hi1]
          have hpj : p₀ j = ((R / 16) / ((j.val : ℝ) + 1)) • e ⟨0, hN⟩ := by
            dsimp [p₀]; rw [dif_neg hj, if_neg hj1]
          have hn1 : ‖p₀ i‖ = (R / 16) / ((i.val : ℝ) + 1) := by
            rw [hpi, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0_norm, mul_one]
          have hn2 : ‖p₀ j‖ = (R / 16) / ((j.val : ℝ) + 1) := by
            rw [hpj, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0_norm, mul_one]
          have hni : ‖p₀ i‖ = ‖p₀ j‖ := congrArg norm hEq
          rw [hn1, hn2] at hni
          have hinv : ((i.val : ℝ) + 1)⁻¹ = ((j.val : ℝ) + 1)⁻¹ := by
            have hR16 : R / 16 ≠ 0 := by positivity
            have hdiv := congrArg (· / (R / 16)) hni
            field_simp [hR16] at hdiv ⊢
            linarith
          have hden : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 := inv_inj.mp hinv
          have hval : i.val = j.val := by exact_mod_cast (by linarith : (i.val : ℝ) = j.val)
          exact hij (Fin.ext hval)
    have hp₀_norm : ∀ i : Fin K, ‖p₀ i‖ < R := by
      intro i
      by_cases hi : i.val < N + 1
      · exact lt_trans (hp₀_lt_norm ⟨i.val, hi⟩) (by linarith)
      · by_cases hi1 : i.val = N + 1
        · have : p₀ i = 0 := by dsimp [p₀]; rw [dif_neg hi, if_pos hi1]
          rw [this, norm_zero]; exact hR
        · have hdef : p₀ i = ((R / 16) / ((i.val : ℝ) + 1)) • e ⟨0, hN⟩ := by
            dsimp [p₀]; rw [dif_neg hi, if_neg hi1]
          rw [hdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0_norm, mul_one]
          have hle : (R / 16) / ((i.val : ℝ) + 1) ≤ R / 16 := div_le_self (by positivity) (by linarith)
          linarith
    have hM_det : (M_mat p₀).det ≠ 0 := by
      intro hdet0
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨c, hc_ne, hMc⟩
      have hc_sum : ∑ j : Fin (N + 1), c j = 0 := by
        have hlast := congrFun hMc (Fin.last N)
        simpa [Matrix.mulVec, dotProduct, M_mat] using hlast
      have hc_vec : ∑ j : Fin (N + 1), c j • v₀ j = 0 := by
        have hsc : (R / 4) • ∑ j : Fin (N + 1), c j • v₀ j = 0 := by
          ext m
          have hm := congrFun hMc m.castSucc
          simp only [Matrix.mulVec, dotProduct, M_mat, Fin.val_castSucc] at hm
          have hdif : ∀ x : Fin (N + 1),
              (if h : m.val < N then (p₀ ⟨x.val, by omega⟩).ofLp ⟨m.val, h⟩ else 1) =
                (p₀ ⟨x.val, by omega⟩).ofLp m := fun _ => dif_pos m.isLt
          simp_rw [hdif] at hm
          have hpj : ∀ j : Fin (N + 1), (p₀ ⟨j.val, by omega⟩).ofLp m = (R / 4) * (v₀ j).ofLp m := fun j => by
            dsimp [p₀]
            split_ifs with hlt
            · rfl
            all_goals exact absurd j.isLt hlt
          rw [space_smul_apply, space_sum_apply]
          change (R / 4) * ∑ j : Fin (N + 1), c j * (v₀ j).ofLp m = 0
          calc
            (R / 4) * ∑ j : Fin (N + 1), c j * (v₀ j).ofLp m
                = ∑ j : Fin (N + 1), (R / 4) * (c j * (v₀ j).ofLp m) := Finset.mul_sum _ _ _
            _ = ∑ j : Fin (N + 1), c j * ((R / 4) * (v₀ j).ofLp m) := Finset.sum_congr rfl fun _ _ => by ring
            _ = ∑ j : Fin (N + 1), ((p₀ ⟨j.val, by omega⟩).ofLp m) * c j :=
                  Finset.sum_congr rfl fun j _ => by rw [hpj j]; ring
            _ = 0 := by simpa using hm
        exact (smul_eq_zero.mp hsc).resolve_left (by positivity)
      have hv_inner : ∀ i j : Fin (N + 1),
          inner ℝ (v₀ i) (v₀ j) = if i = j then (N : ℝ) / ((N : ℝ) + 1) else -1 / ((N : ℝ) + 1) := by
        intro i j
        split_ifs with hij
        · subst hij
          rw [real_inner_self_eq_norm_sq, hv₀_norm_sq i]
        · have hpol : 2 * inner ℝ (v₀ i) (v₀ j) = ‖v₀ i‖ ^ 2 + ‖v₀ j‖ ^ 2 - dist (v₀ i) (v₀ j) ^ 2 := by
            rw [dist_eq_norm, norm_sub_sq_real]
            ring
          rw [hv₀_norm_sq i, hv₀_norm_sq j, hv₀_dist_sq i j hij] at hpol
          field_simp at hpol ⊢
          linarith
      have hci : ∀ i : Fin (N + 1), c i = 0 := by
        intro i
        have h0 : inner ℝ (v₀ i) (∑ j : Fin (N + 1), c j • v₀ j) = 0 := by
          rw [hc_vec, inner_zero_right]
        rw [inner_sum] at h0
        simp only [real_inner_smul_right] at h0
        have h1 : ∑ j : Fin (N + 1), c j * inner ℝ (v₀ i) (v₀ j) =
            c i - (1 / ((N : ℝ) + 1)) * ∑ j : Fin (N + 1), c j := by
          have hterm : ∀ j : Fin (N + 1),
              c j * inner ℝ (v₀ i) (v₀ j) =
                (if j = i then c i else 0) - (1 / ((N : ℝ) + 1)) * c j := by
            intro j
            by_cases hji : j = i
            · subst hji
              rw [hv_inner j j, if_pos rfl, if_pos rfl]
              field_simp [hN10]
              ring
            · have hij : i ≠ j := Ne.symm hji
              rw [hv_inner i j, if_neg hij, if_neg hji]
              ring
          have hsub_sum :
              ∑ j : Fin (N + 1), ((if j = i then c i else 0) - (1 / ((N : ℝ) + 1)) * c j) =
                (∑ j : Fin (N + 1), if j = i then c i else 0) -
                  ∑ j : Fin (N + 1), (1 / ((N : ℝ) + 1)) * c j := by
            rw [Finset.sum_sub_distrib]
          calc
            ∑ j : Fin (N + 1), c j * inner ℝ (v₀ i) (v₀ j)
                = ∑ j : Fin (N + 1), ((if j = i then c i else 0) - (1 / ((N : ℝ) + 1)) * c j) :=
                  Finset.sum_congr rfl fun j _ => hterm j
            _ = (∑ j : Fin (N + 1), if j = i then c i else 0) -
                  ∑ j : Fin (N + 1), (1 / ((N : ℝ) + 1)) * c j := hsub_sum
            _ = c i - (1 / ((N : ℝ) + 1)) * ∑ j : Fin (N + 1), c j := by
                  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i), Finset.mul_sum]
        rw [h1, hc_sum, mul_zero, sub_zero] at h0
        exact h0
      exact hc_ne (funext hci)
    have hM_weights : ∀ j : Fin (N + 1),
        0 < (M_mat p₀).det * ((M_mat p₀).adjugate.mulVec (rhs p₀)) j := by
      let w₀ : Fin (N + 1) → ℝ := fun _ => 1 / ((N : ℝ) + 1)
      have hMw : (M_mat p₀).mulVec w₀ = rhs p₀ := by
        ext a
        by_cases ha : a.val < N
        · have hrhs : rhs p₀ a = 0 := by
            have hpN1 : p₀ ⟨N + 1, by omega⟩ = 0 := by
              dsimp [p₀]
              have h1 : ¬ (N + 1 < N + 1) := Nat.lt_irrefl _
              rw [dif_neg h1, if_pos rfl]
            simp [rhs, ha, hpN1]
          rw [hrhs]
          simp only [Matrix.mulVec, dotProduct, M_mat, w₀]
          have hdif : ∀ x : Fin (N + 1),
              (if h : a.val < N then (p₀ ⟨x.val, by omega⟩).ofLp ⟨a.val, h⟩ else 1) =
                (p₀ ⟨x.val, by omega⟩).ofLp ⟨a.val, ha⟩ := fun _ => dif_pos ha
          simp_rw [hdif]
          have hsum_v : ∑ j : Fin (N + 1), (v₀ j).ofLp ⟨a.val, ha⟩ = 0 := by
            have := congrArg (fun v : Space N => v.ofLp ⟨a.val, ha⟩) hv₀_sum
            rw [space_sum_apply] at this
            exact this
          calc
            ∑ j : Fin (N + 1), (p₀ ⟨j.val, by omega⟩).ofLp ⟨a.val, ha⟩ * (1 / ((N : ℝ) + 1))
                = ∑ j : Fin (N + 1), ((R / 4) * (v₀ j).ofLp ⟨a.val, ha⟩) * (1 / ((N : ℝ) + 1)) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    dsimp [p₀]; split_ifs with hlt
                    · rfl
                    all_goals exact absurd j.isLt hlt
            _ = (R / 4) * (1 / ((N : ℝ) + 1)) * ∑ j : Fin (N + 1), (v₀ j).ofLp ⟨a.val, ha⟩ := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = 0 := by rw [hsum_v, mul_zero]
        · simp [Matrix.mulVec, dotProduct, M_mat, rhs, ha, w₀, hN10]
      have hadj : (M_mat p₀).adjugate.mulVec (rhs p₀) = (M_mat p₀).det • w₀ := by
        rw [← hMw, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      intro j
      rw [hadj, Pi.smul_apply, smul_eq_mul]
      have hsq : 0 < (M_mat p₀).det ^ 2 := sq_pos_of_ne_zero hM_det
      dsimp [w₀]
      nlinarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
    have hp₀_dist : ∀ i j : Fin (N + 1), i ≠ j →
        dist (p₀ ⟨N + 1, by omega⟩) (p₀ ⟨i.val, by omega⟩) <
          dist (p₀ ⟨i.val, by omega⟩) (p₀ ⟨j.val, by omega⟩) := by
      intro i j hij
      have hzero : p₀ ⟨N + 1, by omega⟩ = 0 := by
        dsimp [p₀]
        have h1 : ¬ (N + 1 < N + 1) := Nat.lt_irrefl _
        rw [dif_neg h1, if_pos rfl]
      have hL : dist (p₀ ⟨N + 1, by omega⟩) (p₀ ⟨i.val, by omega⟩) < R / 4 := by
        rw [hzero, dist_zero_left]
        exact hp₀_lt_norm i
      have hR_ge : R / 4 ≤ dist (p₀ ⟨i.val, by omega⟩) (p₀ ⟨j.val, by omega⟩) := by
        have hvi : p₀ ⟨i.val, by omega⟩ = (R / 4) • v₀ i := dif_pos i.isLt
        have hvj : p₀ ⟨j.val, by omega⟩ = (R / 4) • v₀ j := dif_pos j.isLt
        have hsq : (R / 4) ^ 2 ≤ dist (p₀ ⟨i.val, by omega⟩) (p₀ ⟨j.val, by omega⟩) ^ 2 := by
          rw [hvi, hvj, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity), mul_pow, ← dist_eq_norm, hv₀_dist_sq i j hij]
          nlinarith [sq_nonneg (R / 4)]
        nlinarith [dist_nonneg (x := p₀ ⟨i.val, by omega⟩) (y := p₀ ⟨j.val, by omega⟩)]
      linarith
    exact ⟨hp₀_inj, hp₀_norm, hM_det, hM_weights, hp₀_dist⟩
  · rintro p ⟨hp_inj, hp_norm, hM_det, hM_weights, hp_dist⟩
    refine ⟨fun a b hab => by_contra fun hne => hp_inj a b hne hab, hp_norm, fun f hf => ?_⟩
    let w : Fin (N + 1) → ℝ := fun j => (M_mat p).det⁻¹ * ((M_mat p).adjugate.mulVec (rhs p)) j
    have hw_pos : ∀ j : Fin (N + 1), 0 < w j := fun j => by
      have hpos := hM_weights j
      have hinv_sq : 0 < (M_mat p).det⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hM_det)
      have heq : w j = (M_mat p).det⁻¹ ^ 2 * ((M_mat p).det * ((M_mat p).adjugate.mulVec (rhs p)) j) := by
        dsimp [w]
        field_simp
      rw [heq]
      exact mul_pos hinv_sq hpos
    have hMw : (M_mat p).mulVec w = rhs p := by
      have h1 : (M_mat p).mulVec ((M_mat p).adjugate.mulVec (rhs p)) = (M_mat p).det • rhs p := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hw_smul : w = (M_mat p).det⁻¹ • ((M_mat p).adjugate.mulVec (rhs p)) := rfl
      rw [hw_smul, Matrix.mulVec_smul, h1, smul_smul, inv_mul_cancel₀ hM_det, one_smul]
    have hw_sum : ∑ j : Fin (N + 1), w j = 1 := by
      have hlast := congrFun hMw (Fin.last N)
      simpa [Matrix.mulVec, dotProduct, M_mat, rhs] using hlast
    have hw_pt : ∑ j : Fin (N + 1), w j • p ⟨j.val, by omega⟩ = p ⟨N + 1, by omega⟩ := by
      ext m
      have hm := congrFun hMw m.castSucc
      simp only [Matrix.mulVec, dotProduct, M_mat, rhs, Fin.val_castSucc] at hm
      have hdif : ∀ x : Fin (N + 1),
          (if h : m.val < N then (p ⟨x.val, by omega⟩).ofLp ⟨m.val, h⟩ else 1) =
            (p ⟨x.val, by omega⟩).ofLp m := fun _ => dif_pos m.isLt
      simp_rw [hdif] at hm
      rw [dif_pos m.isLt] at hm
      rw [space_sum_apply, ← hm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [space_smul_apply, mul_comm]
    exact impossible_no_realizes hN hNK p w hw_pos hw_sum hw_pt hp_dist f hf

private lemma solution_aux : type_of% @OMA.S_mo_279670.main := by
  intro N M K hN hNM
  refine ⟨?_, ?_, ?_⟩
  · intro hK1 p f
    refine ⟨0, fun i j hij => ?_⟩
    exfalso
    exact hij (Fin.ext (by omega))
  · intro hK2 hKN
    refine ⟨profile_strictAntiOn K hK2, ?_, ?_, ?_, ?_⟩
    · exact fun p hp => affine_realizes_profile hNM hK2 hKN p hp
    · exact isOpen_affineIndependent N K
    · exact dense_affineIndependent N K hKN
    · have hae := ae_affineIndependent N K hKN
      exact hae.mono fun p hp => (affineIndependent_toSpace_iff p).mpr hp
  · exact fun hNK R hR => impossible_regime hN hNK R hR

end OMA.P_mo_279670

theorem OMA.solution : type_of% @OMA.S_mo_279670.main := OMA.P_mo_279670.solution_aux
