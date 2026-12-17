import OMAStatements.S_mo_262667

/-!
# Proof of `OMA.S_mo_262667.main`

We prove all three parts of `OMA.S_mo_262667.main`:
1. For any abelian group `A` with `HasTorsionFreeCoords A`, `p ≥ 2`, and any Kummer
   system `(H, τ, κ)`, any non-torsion `x : A` and nonzero `m : ℤ` have a nonzero
   coordinate `f (m • x) ≠ 0` under some `f : A →+ ℤ`; taking `n = |f (m • x)| + 1`
   gives `p ^ n > |f (m • x)| > 0`, which prevents `m • x` from lying in `p ^ n • A`,
   hence `m • κ n x ≠ 0`.
2. Given a compatible inverse-system morphism `ψ_n : H_n →+ G_n` whose inverse-limit
   kernel `lim_n ker(ψ_n)` is torsion, if `m • ψ n (κ n x) = 0` for all `n`, then
   `c n = m • κ n x` is a compatible element of `lim_n ker(ψ_n)`, so some nonzero `k`
   annihilates `(k * m) • κ n x`, contradicting Part 1.
3. For every `p ≥ 2`, taking `A = ℤ`, `x = 1`, `H n = Fin (p ^ n)` (cyclic group of
   order `p ^ n`), and `G n = PUnit` with `ψ n = 0` yields a Kummer system where
   `(κ n 1)_n` is non-torsion in `lim_n H_n` while `ψ n (κ n 1) = 0` for all `n`.
-/

namespace OMA.S_mo_262667.Proof

open OMA.S_mo_262667

private lemma lt_pow_self_of_two_le {p : ℕ} (hp : 2 ≤ p) : ∀ n : ℕ, n < p ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := lt_pow_self_of_two_le hp n
    have h1 : 2 * (n + 1) ≤ p * p ^ n := by
      have hmul : 2 * (n + 1) ≤ 2 * p ^ n := Nat.mul_le_mul_left 2 ih
      have hmul2 : 2 * p ^ n ≤ p * p ^ n := Nat.mul_le_mul_right (p ^ n) hp
      exact Nat.le_trans hmul hmul2
    have hpow : p ^ (n + 1) = p ^ n * p := Nat.pow_succ p n
    rw [hpow, Nat.mul_comm]
    omega

private lemma nontorsion_zsmul {A : Type*} [AddCommGroup A] {x : A}
    (hx : IsNonTorsion x) {m : ℤ} (hm : m ≠ 0) :
    IsNonTorsion (m • x) := by
  intro k hk hzero
  have hkm : k * m ≠ 0 := Int.mul_ne_zero hk hm
  rw [← mul_zsmul] at hzero
  exact hx (k * m) hkm hzero

private lemma kummer_flat_nontorsion {A : Type*} [AddCommGroup A] {p : ℕ}
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    {τ : ∀ n, H (n + 1) →+ H n} {κ : ∀ n, A →+ H n}
    (hp : 2 ≤ p) (hcoord : HasTorsionFreeCoords A) (hkum : IsKummerSystem p H τ κ)
    {x : A} (hx : IsNonTorsion x) {m : ℤ} (hm : m ≠ 0) :
    ∃ n : ℕ, m • κ n x ≠ 0 := by
  rcases hcoord (m • x) (nontorsion_zsmul hx hm) with ⟨f, hf⟩
  let n : ℕ := (f (m • x)).natAbs + 1
  refine ⟨n, ?_⟩
  intro hzero
  have hκ0 : κ n (m • x) = 0 := by
    rw [map_zsmul]
    exact hzero
  rcases (hkum.1 n (m • x)).mp hκ0 with ⟨b, hb⟩
  have hfeq : ((p ^ n : ℕ) : ℤ) * f b = f (m • x) := by
    have h1 := congrArg f hb
    rw [map_zsmul] at h1
    exact h1
  have habs : p ^ n * (f b).natAbs = (f (m • x)).natAbs := by
    have h1 := congrArg Int.natAbs hfeq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  have hpos : 0 < (f (m • x)).natAbs := Int.natAbs_pos.mpr hf
  have hfb_pos : 1 ≤ (f b).natAbs := by
    by_contra h0
    have hzb : (f b).natAbs = 0 := by omega
    rw [hzb, Nat.mul_zero] at habs
    omega
  have hle : p ^ n ≤ (f (m • x)).natAbs := by
    calc
      p ^ n = p ^ n * 1 := (Nat.mul_one _).symm
      _ ≤ p ^ n * (f b).natAbs := Nat.mul_le_mul_left (p ^ n) hfb_pos
      _ = (f (m • x)).natAbs := habs
  have hlt : (f (m • x)).natAbs < p ^ n := by
    have h1 : n < p ^ n := lt_pow_self_of_two_le hp n
    omega
  omega

private lemma kummer_etale_of_torsion_kernel {A : Type*} [AddCommGroup A] {p : ℕ}
    {H G : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, AddCommGroup (G n)]
    {τ : ∀ n, H (n + 1) →+ H n}
    {κ : ∀ n, A →+ H n} {ψ : ∀ n, H n →+ G n}
    (hp : 2 ≤ p) (hcoord : HasTorsionFreeCoords A) (hkum : IsKummerSystem p H τ κ)
    (htors : ∀ c : ∀ n, H n,
      (∀ n : ℕ, τ n (c (n + 1)) = c n) →
      (∀ n : ℕ, ψ n (c n) = 0) →
      ∃ k : ℤ, k ≠ 0 ∧ ∀ n : ℕ, k • c n = 0)
    {x : A} (hx : IsNonTorsion x) {m : ℤ} (hm : m ≠ 0) :
    ∃ n : ℕ, m • ψ n (κ n x) ≠ 0 := by
  by_contra hall
  have hzero : ∀ n : ℕ, m • ψ n (κ n x) = 0 := by
    intro n
    by_contra hne
    exact hall ⟨n, hne⟩
  let c : ∀ n, H n := fun n => m • κ n x
  have hcompat : ∀ n : ℕ, τ n (c (n + 1)) = c n := by
    intro n
    simp only [c, map_zsmul, hkum.2 n x]
  have hker : ∀ n : ℕ, ψ n (c n) = 0 := by
    intro n
    simp only [c, map_zsmul, hzero n]
  rcases htors c hcompat hker with ⟨k, hk, hkc⟩
  have hkm : k * m ≠ 0 := Int.mul_ne_zero hk hm
  rcases kummer_flat_nontorsion hp hcoord hkum hx hkm with ⟨n, hn⟩
  apply hn
  rw [mul_zsmul]
  exact hkc n

private lemma int_mod_toNat_lt {M : ℕ} (hM : 0 < M) (a : ℤ) :
    (a % (M : ℤ)).toNat < M := by
  have hpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hne : (M : ℤ) ≠ 0 := by omega
  have hge : 0 ≤ a % (M : ℤ) := Int.emod_nonneg a hne
  have hlt : a % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos a hpos
  omega

private lemma nat_cast_mod {r M : ℕ} (hM : 0 < M) :
    ((r % M : ℕ) : ℤ) = (r : ℤ) % (M : ℤ) := by
  have hdiv : M * (r / M) + r % M = r := Nat.div_add_mod r M
  have hdivZ : (M : ℤ) * ((r / M : ℕ) : ℤ) + ((r % M : ℕ) : ℤ) = (r : ℤ) := by
    exact_mod_cast hdiv
  have hmod_lt : r % M < M := Nat.mod_lt r hM
  have hlt : ((r % M : ℕ) : ℤ) < (M : ℤ) := by omega
  have hnn : (0 : ℤ) ≤ ((r % M : ℕ) : ℤ) := by omega
  rw [← hdivZ, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hnn hlt]

private lemma counterexample_zero_etale {p : ℕ} (hp : 2 ≤ p) :
    ∃ (A : Type) (_ : AddCommGroup A) (x : A)
      (H G : ℕ → Type) (_ : ∀ n, AddCommGroup (H n)) (_ : ∀ n, AddCommGroup (G n))
      (τ : ∀ n, H (n + 1) →+ H n) (σ : ∀ n, G (n + 1) →+ G n)
      (κ : ∀ n, A →+ H n) (ψ : ∀ n, H n →+ G n),
      HasTorsionFreeCoords A ∧
      IsNonTorsion x ∧
      IsKummerSystem p H τ κ ∧
      (∀ n : ℕ, ∀ h : H (n + 1), σ n (ψ (n + 1) h) = ψ n (τ n h)) ∧
      (∀ m : ℤ, m ≠ 0 → ∃ n : ℕ, m • κ n x ≠ 0) ∧
      (∀ n : ℕ, ψ n (κ n x) = 0) := by
  have hp_pos : ∀ n : ℕ, 0 < p ^ n := fun n => Nat.pow_pos (by omega)
  let H : ℕ → Type := fun n => Fin (p ^ n)
  let _ : ∀ n, AddCommGroup (H n) := fun n =>
    let M := p ^ n
    let hM : 0 < M := hp_pos n
    { add := fun a b => ⟨(a.val + b.val) % M, Nat.mod_lt _ hM⟩
      zero := ⟨0, hM⟩
      neg := fun a => ⟨(M - a.val % M) % M, Nat.mod_lt _ hM⟩
      sub := fun a b => ⟨(a.val + (M - b.val % M) % M) % M, Nat.mod_lt _ hM⟩
      nsmul := fun k a => ⟨(k * a.val) % M, Nat.mod_lt _ hM⟩
      zsmul := fun k a =>
        match k with
        | Int.ofNat m => ⟨(m * a.val) % M, Nat.mod_lt _ hM⟩
        | Int.negSucc m => ⟨(M - ((m + 1) * a.val) % M) % M, Nat.mod_lt _ hM⟩
      add_assoc := fun a b c => by
        apply Fin.ext
        change ((a.val + b.val) % M + c.val) % M = (a.val + (b.val + c.val) % M) % M
        rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
      zero_add := fun a => by
        apply Fin.ext
        change (0 + a.val) % M = a.val
        rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
      add_zero := fun a => by
        apply Fin.ext
        change (a.val + 0) % M = a.val
        rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
      add_comm := fun a b => by
        apply Fin.ext
        change (a.val + b.val) % M = (b.val + a.val) % M
        rw [Nat.add_comm]
      neg_add_cancel := fun a => by
        apply Fin.ext
        change ((M - a.val % M) % M + a.val) % M = 0
        rw [Nat.mod_add_mod, Nat.mod_eq_of_lt a.isLt]
        have hle : a.val ≤ M := Nat.le_of_lt a.isLt
        rw [Nat.sub_add_cancel hle, Nat.mod_self]
      sub_eq_add_neg := fun _ _ => rfl
      nsmul_zero := fun a => by
        apply Fin.ext
        change (0 * a.val) % M = 0
        simp
      nsmul_succ := fun k a => by
        apply Fin.ext
        change ((k + 1) * a.val) % M = ((k * a.val) % M + a.val) % M
        rw [Nat.add_mul, Nat.one_mul, Nat.mod_add_mod]
      zsmul_zero' := fun a => by
        apply Fin.ext
        change (0 * a.val) % M = 0
        simp
      zsmul_succ' := fun k a => by
        apply Fin.ext
        change ((k + 1) * a.val) % M = ((k * a.val) % M + a.val) % M
        rw [Nat.add_mul, Nat.one_mul, Nat.mod_add_mod]
      zsmul_neg' := fun k a => by
        apply Fin.ext
        change (M - ((k + 1) * a.val) % M) % M = (M - (((k + 1) * a.val) % M) % M) % M
        rw [Nat.mod_mod] }
  let _ : AddCommGroup PUnit :=
    { add := fun _ _ => PUnit.unit
      zero := PUnit.unit
      neg := fun _ => PUnit.unit
      sub := fun _ _ => PUnit.unit
      nsmul := fun _ _ => PUnit.unit
      zsmul := fun _ _ => PUnit.unit
      add_assoc := fun _ _ _ => rfl
      zero_add := fun _ => rfl
      add_zero := fun _ => rfl
      add_comm := fun _ _ => rfl
      neg_add_cancel := fun _ => rfl
      sub_eq_add_neg := fun _ _ => rfl
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl }
  let G : ℕ → Type := fun _ => PUnit
  let τ : ∀ n, H (n + 1) →+ H n := fun n =>
    { toFun := fun a => ⟨a.val % p ^ n, Nat.mod_lt _ (hp_pos n)⟩
      map_zero' := by
        apply Fin.ext
        exact Nat.zero_mod (p ^ n)
      map_add' := fun a b => by
        apply Fin.ext
        have hdvd : p ^ n ∣ p ^ (n + 1) := ⟨p, Nat.pow_succ p n⟩
        change ((a.val + b.val) % p ^ (n + 1)) % p ^ n =
          (a.val % p ^ n + b.val % p ^ n) % p ^ n
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod] }
  let σ : ∀ n, G (n + 1) →+ G n := fun _ =>
    { toFun := fun _ => PUnit.unit
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let κ : ∀ n, ℤ →+ H n := fun n =>
    let M : ℕ := p ^ n
    { toFun := fun a => ⟨(a % (M : ℤ)).toNat, int_mod_toNat_lt (hp_pos n) a⟩
      map_zero' := by
        apply Fin.ext
        change ((0 : ℤ) % (M : ℤ)).toNat = 0
        simp
      map_add' := fun a b => by
        apply Fin.ext
        change ((a + b) % (M : ℤ)).toNat =
          ((a % (M : ℤ)).toNat + (b % (M : ℤ)).toNat) % M
        have hpos : 0 < M := hp_pos n
        have hne : (M : ℤ) ≠ 0 := by omega
        have ha : 0 ≤ a % (M : ℤ) := Int.emod_nonneg a hne
        have hb : 0 ≤ b % (M : ℤ) := Int.emod_nonneg b hne
        have hEqZ : ((a + b) % (M : ℤ)) =
            ((((a % (M : ℤ)).toNat + (b % (M : ℤ)).toNat) % M : ℕ) : ℤ) := by
          rw [nat_cast_mod hpos, Int.natCast_add, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb,
            Int.add_emod]
        rw [hEqZ, Int.toNat_natCast] }
  let ψ : ∀ n, H n →+ G n := fun _ =>
    { toFun := fun _ => PUnit.unit
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hcoord : HasTorsionFreeCoords ℤ := by
    intro y hy
    refine ⟨AddMonoidHom.id ℤ, ?_⟩
    have h1 := hy 1 (by decide)
    simpa using h1
  have hx : IsNonTorsion (1 : ℤ) := by
    intro m hm
    simpa using hm
  have hkum : IsKummerSystem p H τ κ := by
    refine ⟨?_, ?_⟩
    · intro n a
      let M : ℕ := p ^ n
      have hpos : 0 < M := hp_pos n
      have hne : (M : ℤ) ≠ 0 := by omega
      have ha : 0 ≤ a % (M : ℤ) := Int.emod_nonneg a hne
      constructor
      · intro h0
        have htoNat : (a % (M : ℤ)).toNat = 0 := congrArg Fin.val h0
        have hmod0 : a % (M : ℤ) = 0 := by omega
        rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨b, hb⟩
        refine ⟨b, ?_⟩
        change (M : ℤ) * b = a
        exact hb.symm
      · rintro ⟨b, rfl⟩
        apply Fin.ext
        change (((M : ℤ) * b) % (M : ℤ)).toNat = 0
        rw [Int.mul_emod_right]
        rfl
    · intro n a
      let M0 : ℕ := p ^ n
      let M1 : ℕ := p ^ (n + 1)
      apply Fin.ext
      change ((a % (M1 : ℤ)).toNat) % M0 = (a % (M0 : ℤ)).toNat
      have hpos1 : 0 < M1 := hp_pos (n + 1)
      have hne1 : (M1 : ℤ) ≠ 0 := by omega
      have ha1 : 0 ≤ a % (M1 : ℤ) := Int.emod_nonneg a hne1
      have hdvd : (M0 : ℤ) ∣ (M1 : ℤ) := by
        refine ⟨(p : ℤ), ?_⟩
        have hnat : M1 = M0 * p := Nat.pow_succ p n
        exact_mod_cast hnat
      have hmodZ : (a % (M1 : ℤ)) % (M0 : ℤ) = a % (M0 : ℤ) :=
        Int.emod_emod_of_dvd a hdvd
      have hpos0 : 0 < M0 := hp_pos n
      have hcast : (((a % (M1 : ℤ)).toNat % M0 : ℕ) : ℤ) = a % (M0 : ℤ) := by
        rw [nat_cast_mod hpos0, Int.toNat_of_nonneg ha1, hmodZ]
      have hne0 : (M0 : ℤ) ≠ 0 := by omega
      have ha0 : 0 ≤ a % (M0 : ℤ) := Int.emod_nonneg a hne0
      omega
  refine ⟨ℤ, inferInstance, (1 : ℤ), H, G, inferInstance, (fun _ => inferInstance), τ, σ, κ, ψ,
    hcoord, hx, hkum, ?_, ?_, ?_⟩
  · intro _ _
    rfl
  · intro m hm
    exact kummer_flat_nontorsion hp hcoord hkum hx hm
  · intro _
    rfl

end OMA.S_mo_262667.Proof

theorem OMA.solution : type_of% @OMA.S_mo_262667.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ p H _ τ κ hp hcoord hkum x hx m hm
    exact OMA.S_mo_262667.Proof.kummer_flat_nontorsion hp hcoord hkum hx hm
  · intro A _ p H G _ _ τ _ κ ψ hp hcoord hkum _ htors x hx m hm
    exact OMA.S_mo_262667.Proof.kummer_etale_of_torsion_kernel hp hcoord hkum htors hx hm
  · intro p hp
    exact OMA.S_mo_262667.Proof.counterexample_zero_etale hp
