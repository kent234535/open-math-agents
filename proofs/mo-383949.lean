import OMAStatements.S_mo_383949
import Mathlib.Data.Int.Cast.Lemmas

namespace OMA.S_mo_383949.Proof

private lemma gysin_proportionality
    {R : Type} [CommRing R] {H : CohomGrading R}
    {S₁ S₂ S : Type} [CommRing S₁] [CommRing S₂] [CommRing S]
    {G₁ : GysinData H S₁} {G₂ : GysinData H S₂} {G : GysinData H S}
    (cov : GysinSumCover G₁ G₂ G) :
    ∃ c : R, H.deg c 0 ∧ G₁.euler * G₂.euler = c * G.euler := by
  have hdeg : H.deg (G₁.euler * G₂.euler) (2 * G.rank) := by
    rw [cov.rank_eq, Nat.mul_add]
    exact H.deg_mul G₁.euler_deg G₂.euler_deg
  have hpull : G.pull (G₁.euler * G₂.euler) = 0 := by
    rw [map_mul]
    apply cov.cup_vanish
    · rw [cov.res₁_comp, G₁.pull_euler]
    · rw [cov.res₂_comp, G₂.pull_euler]
  exact G.gysin_exact (G₁.euler * G₂.euler) hdeg hpull

private lemma gysin_section_vanish
    {R : Type} [CommRing R] {H : CohomGrading R}
    {S : Type} [CommRing S] (G : GysinData H S) (sec : S →+* R)
    (hsec : ∀ x, sec (G.pull x) = x) :
    G.euler = 0 := by
  calc
    G.euler = sec (G.pull G.euler) := (hsec G.euler).symm
    _ = sec 0 := by rw [G.pull_euler]
    _ = 0 := map_zero sec

private lemma whitney_sum_from_gysin
    {RB : Type} [CommRing RB] {HB : CohomGrading RB}
    {S₁ S₂ S : Type} [CommRing S₁] [CommRing S₂] [CommRing S]
    {G₁ : GysinData HB S₁} {G₂ : GysinData HB S₂} {G : GysinData HB S}
    (cov : GysinSumCover G₁ G₂ G)
    (hH0 : ∀ c : RB, HB.deg c 0 → ∃ k : ℤ, c = (k : RB))
    {RT : Type} [CommRing RT] (fStar : RB →+* RT)
    (htest : fStar G.euler = fStar G₁.euler * fStar G₂.euler)
    (htf : ∀ n : ℤ, (n : RT) * fStar G.euler = 0 → n = 0)
    {RX : Type} [CommRing RX] (gStar : RB →+* RX) :
    gStar G.euler = gStar G₁.euler * gStar G₂.euler := by
  rcases gysin_proportionality cov with ⟨c, hc0, hce⟩
  rcases hH0 c hc0 with ⟨k, rfl⟩
  have hfk : (k : RT) * fStar G.euler = fStar G.euler := by
    calc
      (k : RT) * fStar G.euler = fStar ((k : RB) * G.euler) := by
        rw [map_mul, map_intCast]
      _ = fStar (G₁.euler * G₂.euler) := by rw [← hce]
      _ = fStar G₁.euler * fStar G₂.euler := map_mul fStar _ _
      _ = fStar G.euler := htest.symm
  have hdiff : ((k - 1 : ℤ) : RT) * fStar G.euler = 0 := by
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, hfk, sub_self]
  have hk1 : k = 1 := Int.sub_eq_zero.mp (htf (k - 1) hdiff)
  have heq : G.euler = G₁.euler * G₂.euler := by
    rw [hce, hk1, Int.cast_one, one_mul]
  rw [heq, map_mul]

end OMA.S_mo_383949.Proof

theorem OMA.solution : type_of% @OMA.S_mo_383949.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ H S₁ S₂ S _ _ _ G₁ G₂ G cov
    exact OMA.S_mo_383949.Proof.gysin_proportionality cov
  · intro R _ H S _ G sec hsec
    exact OMA.S_mo_383949.Proof.gysin_section_vanish G sec hsec
  · intro RB _ HB S₁ S₂ S _ _ _ G₁ G₂ G cov hH0 RT _ fStar htest htf RX _ gStar
    exact OMA.S_mo_383949.Proof.whitney_sum_from_gysin cov hH0 fStar htest htf gStar
