import OMAStatements.S_mo_230725

namespace OMA.S_mo_230725

open Finset

/-- Uniform bounds on the three residues for moduli in the selected interval. -/
private theorem window_bounds {m a x : ℕ} (hm : 100 ≤ m)
    (ha₁ : (m^2)^16 ≤ a) (ha₂ : a ≤ 2*(m^2)^16) (hx : InWindow a x) :
    (m^2)^8 < x % a ∧ x % a < (m^2)^9 := by
  let t : ℝ := (m : ℝ)^2
  have hm' : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have htpos : 0 < t := by dsimp [t]; positivity
  have ha₁' : t^16 ≤ (a : ℝ) := by dsimp [t]; exact_mod_cast ha₁
  have ha₂' : (a : ℝ) ≤ 2*t^16 := by dsimp [t]; exact_mod_cast ha₂
  have hapos : 0 < (a : ℝ) := (by positivity : 0 < t^16).trans_le ha₁'
  have hsq₁ : t^8 ≤ Real.sqrt (a : ℝ) := by
    calc
      t^8 = Real.sqrt ((t^8)^2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (a : ℝ) := Real.sqrt_le_sqrt (by
        rw [← pow_mul, show (8:ℕ)*2 = 16 by decide]
        exact ha₁')
  have hsq₂ : Real.sqrt (a : ℝ) ≤ 2*t^8 := by
    calc
      Real.sqrt (a : ℝ) ≤ Real.sqrt ((2*t^8)^2) := by
        apply Real.sqrt_le_sqrt
        have hp : (2*t^8)^2 = 4*t^16 := by ring
        rw [hp]
        exact ha₂'.trans (by nlinarith [pow_nonneg htpos.le 16])
      _ = 2*t^8 := Real.sqrt_sq (by positivity)
  have hlgt : Real.log t = 2*Real.log (m : ℝ) := by
    dsimp [t]
    rw [Real.log_pow] <;> norm_num
  have hlog : Real.log (a : ℝ) ≤ t/2 := by
    have h₁ := Real.log_le_log hapos ha₂'
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hlgt] at h₁
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    have h₃ := Real.log_le_sub_one_of_pos hmpos
    have hlin : Real.log (a : ℝ) ≤ 32*(m : ℝ) := by
      norm_num at h₁ h₂
      linarith only [h₁,h₂,h₃]
    have hh := mul_le_mul_of_nonneg_right hm' hmpos.le
    have hs : 100*(m : ℝ) ≤ (m : ℝ)^2 := by nlinarith only [hh]
    change Real.log (a : ℝ) ≤ (m : ℝ)^2 / 2
    linarith only [hlin,hs,hmpos]
  have hlog₀ : 0 ≤ Real.log (a : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ a by exact Nat.succ_le_of_lt (by exact_mod_cast hapos))
  have hUpper : Real.sqrt (a : ℝ) * Real.log (a : ℝ) ≤ t^9 := by
    calc
      _ ≤ (2*t^8)*(t/2) := mul_le_mul hsq₂ hlog hlog₀ (by positivity)
      _ = _ := by ring
  dsimp [t] at hsq₁ hUpper
  exact ⟨by exact_mod_cast (hsq₁.trans_lt hx.1), by exact_mod_cast (hx.2.trans_le hUpper)⟩

private abbrev Key (t : ℕ) :=
  Fin (t^9+1) × Fin (t^2+1) × Fin (t^2+1) × Fin (t+1)

private def gridOrigin (b q r : ℕ) : ℕ := r*b^2 / (q*b+r)

private def modulusFromKey {t : ℕ} (key : Key t) : ℕ :=
  let (b,q,r,d) := key
  (b.val^2 - (gridOrigin b.val q.val r.val + d.val)) / q.val

/-- The residue equations determine the modulus from four bounded integers. -/
private theorem has_key {m a b : ℕ} (hm : 100 ≤ m)
    (ha₁ : (m^2)^16 ≤ a) (ha₂ : a ≤ 2*(m^2)^16)
    (hba : b < a) (h1 : InWindow a b) (h2 : InWindow a (b^2)) (h3 : InWindow a (b^3)) :
    ∃ key : Key (m^2), modulusFromKey key = a := by
  let t := m^2
  let y := b^2 % a
  let z := b^3 % a
  let q := b^2 / a
  let r := (b*y) / a
  let den := q*b+r
  let M := r*b^2
  let base := gridOrigin b q r
  have ht : 0 < t := by dsimp [t]; positivity
  have hapos : 0 < a := (Nat.pow_pos ht).trans_le ha₁
  have hbWindow := window_bounds hm ha₁ ha₂ h1
  rw [Nat.mod_eq_of_lt hba] at hbWindow
  have hyWindow := window_bounds hm ha₁ ha₂ h2
  have hzWindow := window_bounds hm ha₁ ha₂ h3
  have hb₀ : t^8 < b := hbWindow.1
  have hb₁ : b < t^9 := hbWindow.2
  have hy₁ : y < t^9 := hyWindow.2
  have hz₁ : z < t^9 := hzWindow.2
  have hwb : Real.sqrt (a : ℝ) < (b : ℝ) := by
    have hx := h1.1
    rwa [Nat.mod_eq_of_lt hba] at hx
  have hba₂ : a < b^2 := by
    have hpos : 0 < (b : ℝ) := (Real.sqrt_nonneg _).trans_lt hwb
    have hp := mul_pos (sub_pos.mpr hwb) (add_pos_of_pos_of_nonneg hpos (Real.sqrt_nonneg (a : ℝ)))
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ (a:ℝ) by positivity)
    exact_mod_cast (show (a : ℝ) < (b : ℝ)^2 by nlinarith)
  have hqpos : 0 < q := by
    have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hapos).mpr (by simpa using hba₂.le)
    omega
  have hden : 0 < den := by
    have hb : 0 < b := by omega
    dsimp [den]
    positivity
  have div_bound {x : ℕ} (hx : x ≤ t^9*t^9) :
      x / a ≤ t^2 := by
    have hl : t^9*t^9 = t^16*t^2 := by ring
    have hu : x ≤ a*t^2 := by
      rw [hl] at hx
      exact hx.trans (Nat.mul_le_mul_right _ ha₁)
    exact (Nat.div_le_div_right hu).trans_eq (Nat.mul_div_cancel_left _ hapos)
  have hqBound : q ≤ t^2 := div_bound (by
    rw [pow_two]
    exact Nat.mul_le_mul hb₁.le hb₁.le)
  have hrBound : r ≤ t^2 := div_bound (Nat.mul_le_mul hb₁.le hy₁.le)
  have hba' : y + a*q = b^2 := Nat.mod_add_div (b^2) a
  have hza : z = (b*y) % a := by
    dsimp [z,y]
    rw [show b^3 = b * b^2 by ring, Nat.mul_mod b (b^2) a]
    rw [Nat.mul_mod b (b^2 % a) a, Nat.mod_mod]
  have hab' : z + a*r = b*y := by
    rw [hza]
    exact Nat.mod_add_div (b*y) a
  have hlin : den*y = M + q*z := by
    dsimp only [den,M]
    calc
      (q*b+r)*y = q*(b*y) + r*y := by ring
      _ = q*(z+a*r) + r*y := by rw [← hab']
      _ = r*(y+a*q) + q*z := by ring
      _ = r*b^2 + q*z := by rw [hba']
  have hM : M % den + den*base = M := Nat.mod_add_div M den
  have hmod := Nat.mod_lt M hden
  have hlo : base ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ hden
    omega
  have hzt : z ≤ b*t := by
    have he : t^9=t^8*t := by ring
    rw [he] at hz₁
    exact hz₁.le.trans (Nat.mul_le_mul_right _ hb₀.le)
  have hzt' : q*z ≤ den*t := by
    calc
      _ ≤ q*(b*t) := Nat.mul_le_mul_left _ hzt
      _ = (q*b)*t := by ring
      _ ≤ den*t := Nat.mul_le_mul_right t (Nat.le_add_right (q*b) r)
  have hhi : y ≤ base+t := by
    have hx : den*y < den*(base+t+1) := by
      rw [Nat.mul_add,Nat.mul_add,mul_one]
      omega
    have := Nat.lt_of_mul_lt_mul_left hx
    omega
  let d := y - base
  let K : Key t := (⟨b,by omega⟩,⟨q,by omega⟩,⟨r,by omega⟩,⟨d,by dsimp [d]; omega⟩)
  refine ⟨K,?_⟩
  change (b^2-(base+d))/q = a
  have hsub : b^2-(base+d)=q*a := by
    rw [mul_comm q a]
    dsimp [d]
    omega
  rw [hsub,Nat.mul_div_cancel_left _ hqpos]

private theorem key_count {t : ℕ} (ht : 4 ≤ t) : Fintype.card (Key t) ≤ t^16 := by
  simp only [Key,Fintype.card_prod,Fintype.card_fin]
  have ht₀ : 1 ≤ t := by omega
  have ht₂ : 1 ≤ t^2 := Nat.one_le_pow _ _ (by omega)
  have ht₉ : 1 ≤ t^9 := Nat.one_le_pow _ _ (by omega)
  calc
    (t^9+1)*((t^2+1)*((t^2+1)*(t+1))) ≤
        (2*t^9)*((2*t^2)*((2*t^2)*(2*t))) := by gcongr <;> omega
    _ = 16*t^14 := by ring
    _ ≤ t^2*t^14 := by
      apply Nat.mul_le_mul_right
      exact (show (4:ℕ)^2 = 16 by decide) ▸ Nat.pow_le_pow_left ht 2
    _ = t^16 := by ring

end OMA.S_mo_230725

set_option maxHeartbeats 1000000 in
open Finset OMA.S_mo_230725 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230725.main) := by
  classical
  intro h
  obtain ⟨a₀,hall⟩ := h 3
  let m := a₀+100
  let t := m^2
  let D := Icc (t^16) (2*t^16)
  have hm : 100 ≤ m := by dsimp [m]; omega
  have ht : 4 ≤ t := by
    dsimp [t]
    have hmono := Nat.pow_le_pow_left hm 2
    norm_num at hmono
    omega
  have hapow : a₀ < t^16 := by
    have h₁ : m ≤ t := by
      change m ≤ m^2
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 1≤2)
    have h₂ : t ≤ t^16 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 1≤16)
    have hmA : a₀ < m := by dsimp [m]; omega
    exact (hmA.trans_le h₁).trans_le h₂
  have hkeys (a : D) : ∃ key : Key t, modulusFromKey key = (a : ℕ) := by
    obtain ⟨hla,hua⟩ := mem_Icc.mp a.property
    obtain ⟨b,c,_,hbc,hca,hwin⟩ := hall a.val (hapow.trans_le hla)
    have hwin₁ : InWindow a.val b := by simpa using (hwin 1 (by decide)).1
    exact has_key hm hla hua (hbc.trans hca) hwin₁ (hwin 2 (by decide)).1 (hwin 3 (by decide)).1
  choose f hf using hkeys
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact (hf a).symm.trans ((congrArg modulusFromKey hab).trans (hf b))
  have hcard := (Fintype.card_le_of_injective f hinj).trans (key_count ht)
  rw [Fintype.card_coe] at hcard
  change (Icc (t^16) (2*t^16)).card ≤ t^16 at hcard
  rw [Nat.card_Icc] at hcard
  omega
