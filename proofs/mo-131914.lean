import OMAStatements.S_mo_131914

namespace OMA.P_mo_131914

open OMA.S_mo_131914

private lemma finSumQ_zero : ∀ (n : ℕ) (f : Fin n → ℚ),
    (∀ i, f i = 0) → finSumQ n f = 0
  | 0, _, _ => rfl
  | n + 1, f, hf => by
      unfold finSumQ
      rw [hf 0, finSumQ_zero n (fun i => f i.succ) (fun i => hf i.succ)]
      ring

private lemma finSumQ_congr {n : ℕ} {f g : Fin n → ℚ} (h : ∀ i, f i = g i) :
    finSumQ n f = finSumQ n g := by
  have heq : f = g := funext h
  rw [heq]

private lemma finSumQ_add : ∀ (n : ℕ) (f g : Fin n → ℚ),
    finSumQ n (fun i => f i + g i) = finSumQ n f + finSumQ n g
  | 0, _, _ => by unfold finSumQ; ring
  | n + 1, f, g => by
      unfold finSumQ
      rw [finSumQ_add n (fun i => f i.succ) (fun i => g i.succ)]
      ring

private lemma finSumQ_sub : ∀ (n : ℕ) (f g : Fin n → ℚ),
    finSumQ n (fun i => f i - g i) = finSumQ n f - finSumQ n g
  | 0, _, _ => by unfold finSumQ; ring
  | n + 1, f, g => by
      unfold finSumQ
      rw [finSumQ_sub n (fun i => f i.succ) (fun i => g i.succ)]
      ring

private lemma finSumQ_mul_left : ∀ (n : ℕ) (c : ℚ) (f : Fin n → ℚ),
    finSumQ n (fun i => c * f i) = c * finSumQ n f
  | 0, _, _ => by unfold finSumQ; ring
  | n + 1, c, f => by
      unfold finSumQ
      rw [finSumQ_mul_left n c (fun i => f i.succ)]
      ring

private lemma finSumQ_mul_right : ∀ (n : ℕ) (f : Fin n → ℚ) (c : ℚ),
    finSumQ n (fun i => f i * c) = finSumQ n f * c
  | 0, _, _ => by unfold finSumQ; ring
  | n + 1, f, c => by
      unfold finSumQ
      rw [finSumQ_mul_right n (fun i => f i.succ) c]
      ring

private lemma finSumQ_comm : ∀ (m n : ℕ) (F : Fin m → Fin n → ℚ),
    finSumQ m (fun i => finSumQ n (fun j => F i j)) =
      finSumQ n (fun j => finSumQ m (fun i => F i j))
  | 0, n, _ => by
      change 0 = finSumQ n (fun _ => 0)
      exact (finSumQ_zero n (fun _ => 0) (fun _ => rfl)).symm
  | m + 1, n, F => by
      change finSumQ n (fun j => F 0 j) +
          finSumQ m (fun i => finSumQ n (fun j => F i.succ j)) =
        finSumQ n (fun j => F 0 j + finSumQ m (fun i => F i.succ j))
      rw [finSumQ_comm m n (fun i j => F i.succ j), ← finSumQ_add]

private lemma finSumQ_kronecker_left : ∀ (n : ℕ) (i : Fin n) (f : Fin n → ℚ),
    finSumQ n (fun k => kronecker i k * f k) = f i
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, f => by
      unfold finSumQ
      dsimp only
      refine Fin.cases ?_ ?_ i
      · have h0 : kronecker (0 : Fin (n + 1)) 0 = 1 := by unfold kronecker; simp
        have htail : finSumQ n (fun k => kronecker (0 : Fin (n + 1)) k.succ * f k.succ) = 0 := by
          apply finSumQ_zero
          intro k
          have hne : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
          unfold kronecker; simp [hne]
        rw [h0, htail]; ring
      · intro i'
        have h0 : kronecker i'.succ (0 : Fin (n + 1)) = 0 := by
          unfold kronecker; simp [Fin.succ_ne_zero i']
        have hsucc : (fun k : Fin n => kronecker i'.succ k.succ * f k.succ) =
            (fun k : Fin n => kronecker i' k * f k.succ) := by
          funext k
          unfold kronecker
          by_cases h : i' = k
          · subst h; simp
          · have h' : i'.succ ≠ k.succ := fun hs => h (Fin.succ_inj.mp hs)
            simp [h, h']
        rw [h0, hsucc, finSumQ_kronecker_left n i' (fun k => f k.succ)]
        ring

private lemma kronecker_symm {n : ℕ} (i j : Fin n) : kronecker i j = kronecker j i := by
  unfold kronecker
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma finSumQ_kronecker_right {n : ℕ} (j : Fin n) (f : Fin n → ℚ) :
    finSumQ n (fun k => kronecker k j * f k) = f j := by
  have h : (fun k => kronecker k j * f k) = (fun k => kronecker j k * f k) := by
    funext k; rw [kronecker_symm]
  rw [h, finSumQ_kronecker_left]

private lemma christoffel_scale {n : ℕ} (c : ℚ) (hc : c ≠ 0)
    (ginv : Fin n → Fin n → ℚ) (dg : Fin n → Fin n → Fin n → ℚ) :
    christoffel (fun a b => c⁻¹ * ginv a b) (fun r a b => c * dg r a b) =
      christoffel ginv dg := by
  funext k i j
  unfold christoffel
  congr 1
  apply finSumQ_congr
  intro m
  have hinv : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  calc c⁻¹ * ginv k m * (c * dg i j m + c * dg j i m - c * dg m i j)
      = (c⁻¹ * c) * (ginv k m * (dg i j m + dg j i m - dg m i j)) := by ring
    _ = 1 * (ginv k m * (dg i j m + dg j i m - dg m i j)) := by rw [hinv]
    _ = ginv k m * (dg i j m + dg j i m - dg m i j) := by ring

private lemma part1_proof :
    ∀ (n : ℕ) (c : ℚ)
      (ginv : Fin n → Fin n → ℚ)
      (dg : Fin n → Fin n → Fin n → ℚ)
      (dgamma : Fin n → Fin n → Fin n → Fin n → ℚ),
      c ≠ 0 →
      (∀ k i j,
        christoffel (fun a b => c⁻¹ * ginv a b) (fun r a b => c * dg r a b) k i j =
          christoffel ginv dg k i j) ∧
      (∀ l i j k,
        riemannTensor (christoffel (fun a b => c⁻¹ * ginv a b) (fun r a b => c * dg r a b))
          dgamma l i j k =
        riemannTensor (christoffel ginv dg) dgamma l i j k) ∧
      (∀ i k,
        ricciTensor (christoffel (fun a b => c⁻¹ * ginv a b) (fun r a b => c * dg r a b))
          dgamma i k =
        ricciTensor (christoffel ginv dg) dgamma i k) ∧
      scalarCurv (fun a b => c⁻¹ * ginv a b)
        (ricciTensor (christoffel (fun a b => c⁻¹ * ginv a b) (fun r a b => c * dg r a b)) dgamma) =
      c⁻¹ * scalarCurv ginv (ricciTensor (christoffel ginv dg) dgamma) := by
  intro n c ginv dg dgamma hc
  have hchr := christoffel_scale c hc ginv dg
  refine ⟨fun k i j => by rw [hchr], fun l i j k => by rw [hchr],
    fun i k => by rw [hchr], ?_⟩
  rw [hchr]
  unfold scalarCurv
  rw [← finSumQ_mul_left]
  apply finSumQ_congr
  intro i
  rw [← finSumQ_mul_left]
  apply finSumQ_congr
  intro k
  ring

private lemma part2_proof :
    ∀ (n : ℕ) (c a : ℚ)
      (gDot ric : Fin n → Fin n → ℚ),
      c ≠ 0 →
      (∀ i j, gDot i j = -2 * ric i j) →
      (∀ i j, c * (c⁻¹ * gDot i j) = -2 * ric i j) ∧
      ((∃ i j, ric i j ≠ 0) →
        (∀ i j, c * (a * gDot i j) = -2 * ric i j) → a = c⁻¹) := by
  intro n c a gDot ric hc hflow
  have hcinv : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  constructor
  · intro i j
    calc c * (c⁻¹ * gDot i j) = (c * c⁻¹) * gDot i j := by ring
      _ = 1 * gDot i j := by rw [hcinv]
      _ = gDot i j := by ring
      _ = -2 * ric i j := hflow i j
  · rintro ⟨i, j, hric⟩ hscaled
    have h1 := hscaled i j
    rw [hflow i j] at h1
    have hca1 : (c * a - 1) * (-2 * ric i j) = 0 := by
      calc (c * a - 1) * (-2 * ric i j)
          = c * (a * (-2 * ric i j)) - (-2 * ric i j) := by ring
        _ = (-2 * ric i j) - (-2 * ric i j) := by rw [h1]
        _ = 0 := by ring
    have hne : (-2 : ℚ) * ric i j ≠ 0 := by
      intro h0
      have : ric i j = 0 := by
        calc ric i j = (-1 / 2 : ℚ) * (-2 * ric i j) := by ring
          _ = (-1 / 2 : ℚ) * 0 := by rw [h0]
          _ = 0 := by ring
      exact hric this
    have hca : c * a = 1 := by
      have hz := (mul_eq_zero.mp hca1).resolve_right hne
      calc c * a = (c * a - 1) + 1 := by ring
        _ = 0 + 1 := by rw [hz]
        _ = 1 := by ring
    calc a = (c⁻¹ * c) * a := by rw [inv_mul_cancel₀ hc]; ring
      _ = c⁻¹ * (c * a) := by ring
      _ = c⁻¹ * 1 := by rw [hca]
      _ = c⁻¹ := by ring

private lemma pull_matMul_inv {n : ℕ} (P Q g ginv : Fin n → Fin n → ℚ)
    (hPQ : ∀ i j, matMul P Q i j = kronecker i j)
    (hQP : ∀ i j, matMul Q P i j = kronecker i j)
    (hgg : ∀ i j, matMul g ginv i j = kronecker i j)
    (i j : Fin n) :
    matMul (pullTensor02 P g) (pullTensor20 Q ginv) i j = kronecker i j := by
  unfold matMul pullTensor02 pullTensor20
  -- Expand product of sums over k into nested sums
  have step1 :
      finSumQ n (fun k =>
        finSumQ n (fun a => finSumQ n (fun b => P a i * P b k * g a b)) *
        finSumQ n (fun c => finSumQ n (fun d => Q k c * Q j d * ginv c d))) =
      finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c => finSumQ n (fun d =>
        P a i * Q j d * g a b * ginv c d * finSumQ n (fun k => P b k * Q k c))))) := by
    have hinner : ∀ k,
        finSumQ n (fun a => finSumQ n (fun b => P a i * P b k * g a b)) *
        finSumQ n (fun c => finSumQ n (fun d => Q k c * Q j d * ginv c d)) =
        finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c => finSumQ n (fun d =>
          P a i * Q j d * g a b * ginv c d * (P b k * Q k c))))) := by
      intro k
      rw [← finSumQ_mul_right]
      apply finSumQ_congr; intro a
      rw [← finSumQ_mul_right]
      apply finSumQ_congr; intro b
      rw [← finSumQ_mul_left]
      apply finSumQ_congr; intro c
      rw [← finSumQ_mul_left]
      apply finSumQ_congr; intro d
      ring
    rw [finSumQ_congr hinner]
    rw [finSumQ_comm]
    apply finSumQ_congr; intro a
    rw [finSumQ_comm]
    apply finSumQ_congr; intro b
    rw [finSumQ_comm]
    apply finSumQ_congr; intro c
    rw [finSumQ_comm]
    apply finSumQ_congr; intro d
    rw [finSumQ_mul_left]
  rw [step1]
  -- Contract k using P Q = I
  have step2 :
      finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c => finSumQ n (fun d =>
        P a i * Q j d * g a b * ginv c d * finSumQ n (fun k => P b k * Q k c))))) =
      finSumQ n (fun a => finSumQ n (fun d =>
        P a i * Q j d * finSumQ n (fun b => g a b * ginv b d))) := by
    apply finSumQ_congr; intro a
    rw [finSumQ_comm]
    -- First contract c against kronecker b c
    have hc : ∀ b,
        finSumQ n (fun c => finSumQ n (fun d =>
          P a i * Q j d * g a b * ginv c d * finSumQ n (fun k => P b k * Q k c))) =
        finSumQ n (fun d => P a i * Q j d * (g a b * ginv b d)) := by
      intro b
      rw [finSumQ_comm]
      apply finSumQ_congr; intro d
      have hterm : (fun c => P a i * Q j d * g a b * ginv c d * finSumQ n (fun k => P b k * Q k c)) =
          (fun c => kronecker b c * (P a i * Q j d * (g a b * ginv c d))) := by
        funext c
        have hpq : finSumQ n (fun k => P b k * Q k c) = kronecker b c := hPQ b c
        rw [hpq]; ring
      rw [hterm, finSumQ_kronecker_left]
    rw [← finSumQ_comm]
    rw [finSumQ_congr hc, finSumQ_comm]
    apply finSumQ_congr; intro d
    rw [finSumQ_mul_left]
  rw [step2]
  -- Contract b using g ginv = I, then contract d against kronecker a d, then Q P = I
  have step3 :
      finSumQ n (fun a => finSumQ n (fun d =>
        P a i * Q j d * finSumQ n (fun b => g a b * ginv b d))) =
      finSumQ n (fun a => Q j a * P a i) := by
    apply finSumQ_congr; intro a
    have hterm : (fun d => P a i * Q j d * finSumQ n (fun b => g a b * ginv b d)) =
        (fun d => kronecker a d * (Q j d * P a i)) := by
      funext d
      have hgi : finSumQ n (fun b => g a b * ginv b d) = kronecker a d := hgg a d
      rw [hgi]; ring
    rw [hterm, finSumQ_kronecker_left]
  rw [step3]
  have hqp : finSumQ n (fun a => Q j a * P a i) = kronecker j i := hQP j i
  rw [hqp, kronecker_symm]

private lemma pullDG_combo {n : ℕ} (P : Fin n → Fin n → ℚ)
    (dg : Fin n → Fin n → Fin n → ℚ) (i j m : Fin n) :
    pullDG P dg i j m + pullDG P dg j i m - pullDG P dg m i j =
      finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c =>
        P a i * P b j * P c m * (dg a b c + dg b a c - dg c a b)))) := by
  unfold pullDG
  have h2 :
      finSumQ n (fun c => finSumQ n (fun a => finSumQ n (fun b =>
        P c j * P a i * P b m * dg c a b))) =
      finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c =>
        P a i * P b j * P c m * dg b a c))) := by
    rw [finSumQ_comm]
    apply finSumQ_congr; intro a
    apply finSumQ_congr; intro b
    apply finSumQ_congr; intro c
    ring
  have h3 :
      finSumQ n (fun c => finSumQ n (fun a => finSumQ n (fun b =>
        P c m * P a i * P b j * dg c a b))) =
      finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c =>
        P a i * P b j * P c m * dg c a b))) := by
    rw [finSumQ_comm]
    apply finSumQ_congr; intro a
    rw [finSumQ_comm]
    apply finSumQ_congr; intro b
    apply finSumQ_congr; intro c
    ring
  rw [h2, h3, ← finSumQ_add, ← finSumQ_sub]
  apply finSumQ_congr; intro a
  rw [← finSumQ_add, ← finSumQ_sub]
  apply finSumQ_congr; intro b
  rw [← finSumQ_add, ← finSumQ_sub]
  apply finSumQ_congr; intro c
  ring

private lemma pull_christoffel {n : ℕ} (P Q ginv : Fin n → Fin n → ℚ)
    (dg : Fin n → Fin n → Fin n → ℚ)
    (hPQ : ∀ i j, matMul P Q i j = kronecker i j)
    (k i j : Fin n) :
    christoffel (pullTensor20 Q ginv) (pullDG P dg) k i j =
      pullTensor12 P Q (christoffel ginv dg) k i j := by
  unfold christoffel pullTensor20 pullTensor12
  have h1 :
      finSumQ n (fun m =>
        finSumQ n (fun r => finSumQ n (fun s => Q k r * Q m s * ginv r s)) *
        (pullDG P dg i j m + pullDG P dg j i m - pullDG P dg m i j)) =
      finSumQ n (fun r => finSumQ n (fun a => finSumQ n (fun b =>
        Q k r * P a i * P b j *
          finSumQ n (fun c => ginv r c * (dg a b c + dg b a c - dg c a b))))) := by
    have hinner : ∀ m,
        finSumQ n (fun r => finSumQ n (fun s => Q k r * Q m s * ginv r s)) *
        (pullDG P dg i j m + pullDG P dg j i m - pullDG P dg m i j) =
        finSumQ n (fun r => finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c =>
          finSumQ n (fun s =>
            Q k r * P a i * P b j * ginv r s * (dg a b c + dg b a c - dg c a b) *
              (P c m * Q m s)))))) := by
      intro m
      rw [pullDG_combo]
      rw [← finSumQ_mul_right]
      apply finSumQ_congr; intro r
      rw [← finSumQ_mul_right]
      have hs : ∀ s,
          Q k r * Q m s * ginv r s *
            finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c =>
              P a i * P b j * P c m * (dg a b c + dg b a c - dg c a b)))) =
          finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c =>
            Q k r * P a i * P b j * ginv r s * (dg a b c + dg b a c - dg c a b) *
              (P c m * Q m s)))) := by
        intro s
        rw [← finSumQ_mul_left]; apply finSumQ_congr; intro a
        rw [← finSumQ_mul_left]; apply finSumQ_congr; intro b
        rw [← finSumQ_mul_left]; apply finSumQ_congr; intro c
        ring
      rw [finSumQ_congr hs]
      rw [finSumQ_comm]; apply finSumQ_congr; intro a
      rw [finSumQ_comm]; apply finSumQ_congr; intro b
      rw [finSumQ_comm]
    rw [finSumQ_congr hinner]
    rw [finSumQ_comm]; apply finSumQ_congr; intro r
    rw [finSumQ_comm]; apply finSumQ_congr; intro a
    rw [finSumQ_comm]; apply finSumQ_congr; intro b
    rw [finSumQ_comm]
    rw [← finSumQ_mul_left]
    apply finSumQ_congr; intro c
    rw [finSumQ_comm]
    have hterm : (fun s => finSumQ n (fun m =>
        Q k r * P a i * P b j * ginv r s * (dg a b c + dg b a c - dg c a b) * (P c m * Q m s))) =
        (fun s => kronecker c s * (Q k r * P a i * P b j * (ginv r s * (dg a b c + dg b a c - dg c a b)))) := by
      funext s
      rw [finSumQ_mul_left]
      have hpq : finSumQ n (fun m => P c m * Q m s) = kronecker c s := hPQ c s
      rw [hpq]; ring
    rw [hterm, finSumQ_kronecker_left]
  rw [h1]
  rw [← finSumQ_mul_left]; apply finSumQ_congr; intro r
  rw [← finSumQ_mul_left]; apply finSumQ_congr; intro a
  rw [← finSumQ_mul_left]; apply finSumQ_congr; intro b
  ring

private lemma pull_gamma_prod {n : ℕ} (P Q : Fin n → Fin n → ℚ)
    (G : Fin n → Fin n → Fin n → ℚ)
    (hPQ : ∀ i j, matMul P Q i j = kronecker i j)
    (l i j k : Fin n) :
    finSumQ n (fun m => pullTensor12 P Q G l j m * pullTensor12 P Q G m i k) =
      finSumQ n (fun r => finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c =>
        Q l r * P a i * P b j * P c k * finSumQ n (fun d => G r b d * G d a c))))) := by
  unfold pullTensor12
  have hinner : ∀ m,
      finSumQ n (fun r => finSumQ n (fun b => finSumQ n (fun d => Q l r * P b j * P d m * G r b d))) *
      finSumQ n (fun e => finSumQ n (fun a => finSumQ n (fun c => Q m e * P a i * P c k * G e a c))) =
      finSumQ n (fun r => finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c =>
        finSumQ n (fun d => finSumQ n (fun e =>
          Q l r * P a i * P b j * P c k * G r b d * G e a c * (P d m * Q m e))))))) := by
    intro m
    rw [← finSumQ_mul_right]
    apply finSumQ_congr; intro r
    rw [← finSumQ_mul_right]
    have hb : ∀ b,
        finSumQ n (fun d => Q l r * P b j * P d m * G r b d) *
        finSumQ n (fun e => finSumQ n (fun a => finSumQ n (fun c => Q m e * P a i * P c k * G e a c))) =
        finSumQ n (fun a => finSumQ n (fun c => finSumQ n (fun d => finSumQ n (fun e =>
          Q l r * P a i * P b j * P c k * G r b d * G e a c * (P d m * Q m e))))) := by
      intro b
      rw [← finSumQ_mul_right]
      have hd : ∀ d,
          Q l r * P b j * P d m * G r b d *
          finSumQ n (fun e => finSumQ n (fun a => finSumQ n (fun c => Q m e * P a i * P c k * G e a c))) =
          finSumQ n (fun a => finSumQ n (fun c => finSumQ n (fun e =>
            Q l r * P a i * P b j * P c k * G r b d * G e a c * (P d m * Q m e)))) := by
        intro d
        have he :
            Q l r * P b j * P d m * G r b d *
            finSumQ n (fun e => finSumQ n (fun a => finSumQ n (fun c => Q m e * P a i * P c k * G e a c))) =
            finSumQ n (fun e => finSumQ n (fun a => finSumQ n (fun c =>
              Q l r * P a i * P b j * P c k * G r b d * G e a c * (P d m * Q m e)))) := by
          rw [← finSumQ_mul_left]; apply finSumQ_congr; intro e
          rw [← finSumQ_mul_left]; apply finSumQ_congr; intro a
          rw [← finSumQ_mul_left]; apply finSumQ_congr; intro c
          ring
        rw [he, finSumQ_comm]
        apply finSumQ_congr; intro a
        rw [finSumQ_comm]
      rw [finSumQ_congr hd, finSumQ_comm]
      apply finSumQ_congr; intro a
      rw [finSumQ_comm]
    rw [finSumQ_congr hb, finSumQ_comm]
  rw [finSumQ_congr hinner]
  rw [finSumQ_comm]; apply finSumQ_congr; intro r
  rw [finSumQ_comm]; apply finSumQ_congr; intro a
  rw [finSumQ_comm]; apply finSumQ_congr; intro b
  rw [finSumQ_comm]; apply finSumQ_congr; intro c
  rw [finSumQ_comm]
  rw [← finSumQ_mul_left]
  apply finSumQ_congr; intro d
  rw [finSumQ_comm]
  have hterm : (fun e => finSumQ n (fun m =>
      Q l r * P a i * P b j * P c k * G r b d * G e a c * (P d m * Q m e))) =
      (fun e => kronecker d e * (Q l r * P a i * P b j * P c k * (G r b d * G e a c))) := by
    funext e
    rw [finSumQ_mul_left]
    have hpq : finSumQ n (fun m => P d m * Q m e) = kronecker d e := hPQ d e
    rw [hpq]; ring
  rw [hterm, finSumQ_kronecker_left]

private lemma pull_riemann {n : ℕ} (P Q : Fin n → Fin n → ℚ)
    (G : Fin n → Fin n → Fin n → ℚ)
    (dgamma : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hPQ : ∀ i j, matMul P Q i j = kronecker i j)
    (l i j k : Fin n) :
    riemannTensor (pullTensor12 P Q G)
      (fun d r a b => pullTensor13 P Q (fun r' a' b' c' => dgamma b' r' a' c') r a d b)
      l i j k =
    pullTensor13 P Q (riemannTensor G dgamma) l i j k := by
  unfold riemannTensor pullTensor13
  dsimp only
  rw [finSumQ_sub]
  rw [pull_gamma_prod P Q G hPQ l i j k, pull_gamma_prod P Q G hPQ l i k j]
  -- Swap b and c in the two (j, k)-swapped terms
  have hdg2 :
      finSumQ n (fun r => finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c =>
        Q l r * P a i * P b k * P c j * dgamma b r a c)))) =
      finSumQ n (fun r => finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c =>
        Q l r * P a i * P b j * P c k * dgamma c r a b)))) := by
    apply finSumQ_congr; intro r
    apply finSumQ_congr; intro a
    rw [finSumQ_comm]
    apply finSumQ_congr; intro b
    apply finSumQ_congr; intro c
    ring
  have hgg2 :
      finSumQ n (fun r => finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c =>
        Q l r * P a i * P b k * P c j * finSumQ n (fun d => G r b d * G d a c))))) =
      finSumQ n (fun r => finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c =>
        Q l r * P a i * P b j * P c k * finSumQ n (fun d => G r c d * G d a b))))) := by
    apply finSumQ_congr; intro r
    apply finSumQ_congr; intro a
    rw [finSumQ_comm]
    apply finSumQ_congr; intro b
    apply finSumQ_congr; intro c
    ring
  rw [hdg2, hgg2]
  rw [← finSumQ_sub, ← finSumQ_sub, ← finSumQ_add]
  apply finSumQ_congr; intro r
  rw [← finSumQ_sub, ← finSumQ_sub, ← finSumQ_add]
  apply finSumQ_congr; intro a
  rw [← finSumQ_sub, ← finSumQ_sub, ← finSumQ_add]
  apply finSumQ_congr; intro b
  rw [← finSumQ_sub, ← finSumQ_sub, ← finSumQ_add]
  apply finSumQ_congr; intro c
  rw [finSumQ_sub]
  ring

private lemma pull_ricci {n : ℕ} (P Q : Fin n → Fin n → ℚ)
    (G : Fin n → Fin n → Fin n → ℚ)
    (dgamma : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hPQ : ∀ i j, matMul P Q i j = kronecker i j)
    (i k : Fin n) :
    ricciTensor (pullTensor12 P Q G)
      (fun d r a b => pullTensor13 P Q (fun r' a' b' c' => dgamma b' r' a' c') r a d b)
      i k =
    pullTensor02 P (ricciTensor G dgamma) i k := by
  unfold ricciTensor
  have hstep : ∀ l,
      riemannTensor (pullTensor12 P Q G)
        (fun d r a b => pullTensor13 P Q (fun r' a' b' c' => dgamma b' r' a' c') r a d b)
        l i l k =
      pullTensor13 P Q (riemannTensor G dgamma) l i l k :=
    fun l => pull_riemann P Q G dgamma hPQ l i l k
  rw [finSumQ_congr hstep]
  unfold pullTensor13 pullTensor02
  rw [finSumQ_comm] -- r, l, a, b, c
  have hmove : ∀ r,
      finSumQ n (fun l => finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c =>
        Q l r * P a i * P b l * P c k * riemannTensor G dgamma r a b c)))) =
      finSumQ n (fun a => finSumQ n (fun c =>
        P a i * P c k * riemannTensor G dgamma r a r c)) := by
    intro r
    rw [finSumQ_comm]
    apply finSumQ_congr; intro a
    rw [finSumQ_comm] -- b, l, c
    have hbc : ∀ b,
        finSumQ n (fun l => finSumQ n (fun c =>
          Q l r * P a i * P b l * P c k * riemannTensor G dgamma r a b c)) =
        finSumQ n (fun c =>
          kronecker b r * (P a i * P c k * riemannTensor G dgamma r a b c)) := by
      intro b
      rw [finSumQ_comm]
      apply finSumQ_congr; intro c
      have hterm : (fun l => Q l r * P a i * P b l * P c k * riemannTensor G dgamma r a b c) =
          (fun l => (P a i * P c k * riemannTensor G dgamma r a b c) * (P b l * Q l r)) := by
        funext l; ring
      rw [hterm, finSumQ_mul_left]
      have hpq : finSumQ n (fun l => P b l * Q l r) = kronecker b r := hPQ b r
      rw [hpq]; ring
    rw [finSumQ_congr hbc, finSumQ_comm]
    apply finSumQ_congr; intro c
    exact finSumQ_kronecker_right r (fun b => P a i * P c k * riemannTensor G dgamma r a b c)
  rw [finSumQ_congr hmove]
  rw [finSumQ_comm]
  apply finSumQ_congr; intro a
  rw [finSumQ_comm]
  apply finSumQ_congr; intro c
  rw [finSumQ_mul_left]

private lemma part3_proof :
    ∀ (n : ℕ) (P Q : Fin n → Fin n → ℚ)
      (g ginv : Fin n → Fin n → ℚ)
      (dg : Fin n → Fin n → Fin n → ℚ)
      (dgamma : Fin n → Fin n → Fin n → Fin n → ℚ),
      (∀ i j, matMul P Q i j = kronecker i j) →
      (∀ i j, matMul Q P i j = kronecker i j) →
      ((∀ i j, matMul g ginv i j = kronecker i j) →
        ∀ i j, matMul (pullTensor02 P g) (pullTensor20 Q ginv) i j = kronecker i j) ∧
      (∀ k i j,
        christoffel (pullTensor20 Q ginv) (pullDG P dg) k i j =
          pullTensor12 P Q (christoffel ginv dg) k i j) ∧
      (∀ l i j k,
        riemannTensor (pullTensor12 P Q (christoffel ginv dg))
          (fun d r a b => pullTensor13 P Q (fun r' a' b' c' => dgamma b' r' a' c') r a d b)
          l i j k =
        pullTensor13 P Q (riemannTensor (christoffel ginv dg) dgamma) l i j k) ∧
      (∀ i k,
        ricciTensor (pullTensor12 P Q (christoffel ginv dg))
          (fun d r a b => pullTensor13 P Q (fun r' a' b' c' => dgamma b' r' a' c') r a d b)
          i k =
        pullTensor02 P (ricciTensor (christoffel ginv dg) dgamma) i k) := by
  intro n P Q g ginv dg dgamma hPQ hQP
  refine ⟨fun hgg i j => pull_matMul_inv P Q g ginv hPQ hQP hgg i j,
    fun k i j => pull_christoffel P Q ginv dg hPQ k i j,
    fun l i j k => pull_riemann P Q (christoffel ginv dg) dgamma hPQ l i j k,
    fun i k => pull_ricci P Q (christoffel ginv dg) dgamma hPQ i k⟩

private lemma part4_proof :
    ∀ (n : ℕ) (c lam : ℚ) (g0 : Fin n → Fin n → ℚ),
      let gFlow : Fin n → Fin n → ℕ → ℚ :=
        fun i j k =>
          if k = 0 then c * g0 i j
          else if k = 1 then -2 * lam * g0 i j
          else 0
      ∀ i j k,
        dtPoly (gFlow i j) k =
          if k = 0 then -2 * (lam * g0 i j) else 0 := by
  intro n c lam g0 gFlow i j k
  unfold dtPoly
  cases k with
  | zero =>
    dsimp only [gFlow]
    simp only [↓reduceIte]
    have h10 : ¬ (1 : ℕ) = 0 := by decide
    simp only [h10, ↓reduceIte]
    push_cast
    ring
  | succ k' =>
    dsimp only [gFlow]
    have hne0 : ¬ (k' + 1 + 1 : ℕ) = 0 := by omega
    have hne1 : ¬ (k' + 1 + 1 : ℕ) = 1 := by omega
    have hne0' : ¬ (k' + 1 : ℕ) = 0 := by omega
    simp only [hne0, hne1, hne0', ↓reduceIte]
    ring

end OMA.P_mo_131914

theorem OMA.solution : type_of% @OMA.S_mo_131914.main :=
  ⟨OMA.P_mo_131914.part1_proof, OMA.P_mo_131914.part2_proof,
   OMA.P_mo_131914.part3_proof, OMA.P_mo_131914.part4_proof⟩
