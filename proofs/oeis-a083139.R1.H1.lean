import OMAReductions.R_oeis_a083139_R1

namespace OMA.P_oeis_a083139_R1_H1

open OMA.S_oeis_a083139

lemma digits_ten_pow (m : ℕ) : Nat.digits 10 (10 ^ m) = List.replicate m 0 ++ [1] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.digits_def' (by omega : 1 < 10) (by positivity)]
    have hmod : 10 ^ (m + 1) % 10 = 0 := by rw [pow_succ']; omega
    have hdiv : 10 ^ (m + 1) / 10 = 10 ^ m := by rw [pow_succ']; omega
    rw [hmod, hdiv, ih]
    simp [List.replicate_succ]

lemma palindrome_ten_pow_add_one (m : ℕ) : palindrome (10 ^ (m + 1) + 1) := by
  have hpos : 0 < 10 ^ (m + 1) + 1 := by positivity
  have hdig : Nat.digits 10 (10 ^ (m + 1) + 1) = 1 :: (List.replicate m 0 ++ [1]) := by
    rw [Nat.digits_def' (by omega : 1 < 10) hpos]
    have hmod : (10 ^ (m + 1) + 1) % 10 = 1 := by rw [pow_succ']; omega
    have hdiv : (10 ^ (m + 1) + 1) / 10 = 10 ^ m := by rw [pow_succ']; omega
    rw [hmod, hdiv, digits_ten_pow]
  simp only [palindrome, hdig, List.reverse_cons, List.reverse_append, List.reverse_replicate,
    List.reverse_nil, List.cons_append, List.nil_append]

lemma factor_two_five (M : ℕ) (hM : 0 < M) :
    ∃ u v M' : ℕ, 0 < M' ∧ M = 2 ^ u * 5 ^ v * M' ∧ M'.Coprime 10 := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases h2 : 2 ∣ M
    · obtain ⟨q, rfl⟩ := h2
      have hq : 0 < q := by omega
      have hlt : q < 2 * q := by omega
      obtain ⟨u, v, M', hM', hEq, hcop⟩ := ih q hlt hq
      exact ⟨u + 1, v, M', hM', by rw [hEq, pow_succ']; ring, hcop⟩
    · by_cases h5 : 5 ∣ M
      · obtain ⟨q, rfl⟩ := h5
        have hq : 0 < q := by omega
        have hlt : q < 5 * q := by omega
        obtain ⟨u, v, M', hM', hEq, hcop⟩ := ih q hlt hq
        exact ⟨u, v + 1, M', hM', by rw [hEq, pow_succ']; ring, hcop⟩
      · refine ⟨0, 0, M, hM, by ring, ?_⟩
        have hc2 : M.Coprime 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
        have hc5 : M.Coprime 5 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5 |>.symm
        simpa using hc2.mul_right hc5

lemma exists_palindrome_coprime (prev : List ℕ) (hpos : ∀ x ∈ prev, 0 < x) :
    ∃ p : ℕ, palindrome p ∧ ∀ x ∈ prev, x < p ∧ p.Coprime x := by
  set M := prev.prod
  have hM : 0 < M := List.prod_pos hpos
  obtain ⟨u, v, M', hM', hEq, hcop⟩ := factor_two_five M hM
  set B := prev.foldr max 0
  have hB : ∀ x ∈ prev, x ≤ B := by
    clear hM M u v M' hM' hEq hcop hpos
    intro x hx
    induction prev with
    | nil => simp at hx
    | cons a l ih =>
      simp only [B, List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hxl
      · exact le_max_left _ _
      · exact le_trans (ih hxl) (le_max_right _ _)
  have htot : 0 < M'.totient := Nat.totient_pos.mpr hM'
  set k := (B + 1) * M'.totient
  have hk : 1 ≤ k := Nat.mul_pos (by omega) htot
  have hk_gt : B < k := lt_of_lt_of_le (Nat.lt_succ_self B) (Nat.le_mul_of_pos_right _ htot)
  set p := 10 ^ k + 1
  have hpal : palindrome p := by
    dsimp [p]
    rw [show k = (k - 1) + 1 by omega]
    exact palindrome_ten_pow_add_one (k - 1)
  have hcop2 : p.Coprime 2 := by
    refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_ |>.symm
    intro h2p
    have h2pow : 2 ∣ 10 ^ k := dvd_trans ⟨5, by decide⟩ (dvd_pow_self 10 (by omega))
    have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp h2p
    omega
  have hcop5 : p.Coprime 5 := by
    refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr ?_ |>.symm
    intro h5p
    have h5pow : 5 ∣ 10 ^ k := dvd_trans ⟨2, by decide⟩ (dvd_pow_self 10 (by omega))
    have h51 : 5 ∣ 1 := (Nat.dvd_add_right h5pow).mp h5p
    omega
  have hcopM' : p.Coprime M' := by
    set g := Nat.gcd p M'
    have hgp : g ∣ p := Nat.gcd_dvd_left p M'
    have hgM' : g ∣ M' := Nat.gcd_dvd_right p M'
    have heuler : 10 ^ M'.totient ≡ 1 [MOD M'] := Nat.ModEq.pow_totient hcop.symm
    have hpow : (10 ^ M'.totient) ^ (B + 1) ≡ 1 ^ (B + 1) [MOD M'] := heuler.pow (B + 1)
    have hkmod : 10 ^ k ≡ 1 [MOD M'] := by
      simpa [k, pow_mul, Nat.mul_comm] using hpow
    have hpmod : p ≡ 2 [MOD M'] := hkmod.add_right 1
    have hpmodg : p ≡ 2 [MOD g] := hpmod.of_dvd hgM'
    have hgmod0 : p ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr hgp
    have hg2 : g ∣ 2 := Nat.modEq_zero_iff_dvd.mp (hpmodg.symm.trans hgmod0)
    have hg1 : g ∣ 1 := by
      have hc2M' : Nat.Coprime 2 M' := hcop.symm.coprime_dvd_left ⟨5, by decide⟩
      exact hc2M' ▸ Nat.dvd_gcd hg2 hgM'
    exact Nat.dvd_one.mp hg1
  have hcopM : p.Coprime M := by
    rw [hEq]
    exact ((hcop2.pow_right u).mul_right (hcop5.pow_right v)).mul_right hcopM'
  refine ⟨p, hpal, fun x hx => ⟨?_, ?_⟩⟩
  · have hxb : x ≤ B := hB x hx
    have hlt : k < 10 ^ k := Nat.lt_pow_self (by omega)
    dsimp [p]
    omega
  · exact hcopM.coprime_dvd_right (List.dvd_prod hx)

def eligibleList (prev : List ℕ) (p : ℕ) : Prop :=
  palindrome p ∧ ∀ x ∈ prev, x < p ∧ p.Coprime x

noncomputable def nextTerm (prev : List ℕ) : ℕ :=
  open Classical in
  if h : ∃ p, eligibleList prev p then Nat.find h else 0

noncomputable def seqList : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => seqList n ++ [nextTerm (seqList n)]

lemma seqList_length (n : ℕ) : (seqList n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seqList, ih]

open Classical in
lemma seqList_pos (n : ℕ) : ∀ x ∈ seqList n, 0 < x := by
  induction n with
  | zero =>
    intro x hx
    simp only [seqList, List.mem_singleton] at hx
    omega
  | succ n ih =>
    intro x hx
    simp only [seqList, List.mem_append, List.mem_singleton] at hx
    rcases hx with hxn | rfl
    · exact ih x hxn
    · have hex : ∃ p, eligibleList (seqList n) p := exists_palindrome_coprime (seqList n) ih
      simp only [nextTerm, dif_pos hex]
      have hspec := Nat.find_spec hex
      have hmem1 : 1 ∈ seqList n := by
        clear ih hspec hex
        induction n with
        | zero => simp [seqList]
        | succ k ihk => simp [seqList, ihk]
      have := (hspec.2 1 hmem1).1
      omega

lemma seqList_getElem_prefix {m n : ℕ} (hmn : m ≤ n) (i : ℕ) (hi : i < m + 1) :
    (seqList n)[i]'(by rw [seqList_length]; omega) =
    (seqList m)[i]'(by rw [seqList_length]; omega) := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hlt' : m ≤ k := by omega
      have hlen : i < (seqList k).length := by rw [seqList_length]; omega
      simp only [seqList, List.getElem_append_left hlen]
      exact ih hlt'

noncomputable def aSeq (n : ℕ) : ℕ :=
  (seqList n)[n]'(by rw [seqList_length]; omega)

lemma mem_seqList_iff (n x : ℕ) : x ∈ seqList n ↔ ∃ i ≤ n, aSeq i = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < n + 1 := by rwa [seqList_length] at hi
    refine ⟨i, by omega, ?_⟩
    change (seqList i)[i]'(by rw [seqList_length]; omega) = (seqList n)[i]'hi
    exact (seqList_getElem_prefix (by omega : i ≤ n) i (by omega)).symm
  · rintro ⟨i, hin, rfl⟩
    have hi' : i < (seqList n).length := by rw [seqList_length]; omega
    refine ⟨i, hi', ?_⟩
    change (seqList n)[i]'hi' = (seqList i)[i]'(by rw [seqList_length]; omega)
    exact seqList_getElem_prefix hin i (by omega)

end OMA.P_oeis_a083139_R1_H1

open Classical in
theorem OMA.solution : OMA.R_oeis_a083139_R1.H1 := by
  refine ⟨OMA.P_oeis_a083139_R1_H1.aSeq, rfl, fun n => ?_⟩
  have helig : ∀ p, OMA.S_oeis_a083139.eligible OMA.P_oeis_a083139_R1_H1.aSeq n p ↔
      OMA.P_oeis_a083139_R1_H1.eligibleList (OMA.P_oeis_a083139_R1_H1.seqList n) p := by
    intro p
    simp only [OMA.S_oeis_a083139.eligible, OMA.P_oeis_a083139_R1_H1.eligibleList,
      OMA.P_oeis_a083139_R1_H1.mem_seqList_iff]
    constructor
    · rintro ⟨hp, hall⟩
      refine ⟨hp, ?_⟩
      rintro x ⟨i, hi, rfl⟩
      exact hall i hi
    · rintro ⟨hp, hall⟩
      exact ⟨hp, fun i hi => hall (OMA.P_oeis_a083139_R1_H1.aSeq i) ⟨i, hi, rfl⟩⟩
  have hex : ∃ p, OMA.P_oeis_a083139_R1_H1.eligibleList (OMA.P_oeis_a083139_R1_H1.seqList n) p :=
    OMA.P_oeis_a083139_R1_H1.exists_palindrome_coprime _
      (OMA.P_oeis_a083139_R1_H1.seqList_pos n)
  have ha_eq : OMA.P_oeis_a083139_R1_H1.aSeq (n + 1) =
      @Nat.find _ (Classical.decPred _) hex := by
    simp only [OMA.P_oeis_a083139_R1_H1.aSeq, OMA.P_oeis_a083139_R1_H1.seqList,
      OMA.P_oeis_a083139_R1_H1.nextTerm, dif_pos hex]
    have hlen : (OMA.P_oeis_a083139_R1_H1.seqList n).length = n + 1 :=
      OMA.P_oeis_a083139_R1_H1.seqList_length n
    simp [List.getElem_append_right (by omega : (OMA.P_oeis_a083139_R1_H1.seqList n).length ≤ n + 1),
      hlen]
  rw [ha_eq]
  refine ⟨(helig _).mpr (@Nat.find_spec _ (Classical.decPred _) hex), ?_⟩
  intro p hp
  exact @Nat.find_min' _ (Classical.decPred _) hex p ((helig p).mp hp)
