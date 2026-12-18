import OMAStatements.S_mo_444915
import Mathlib.Init

open OMA.S_mo_444915

namespace OMA.P_mo_444915

/-! ## Section 1: Finite Group Lemmas, Orbit-Stabilizer, and Pigeonhole Order Bound -/

private theorem finGrp_mul_left_cancel (G : FinGrp) (a b c : Fin G.card)
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (fun z => G.mul (G.inv a) z) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem finGrp_mul_right_cancel (G : FinGrp) (a b c : Fin G.card)
    (h : G.mul b a = G.mul c a) : b = c := by
  have h1 := congrArg (fun z => G.mul z (G.inv a)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

private theorem finGrp_inv_one (G : FinGrp) : G.inv G.one = G.one := by
  have h : G.mul (G.inv G.one) G.one = G.mul G.one G.one := by
    rw [G.inv_mul, G.one_mul]
  exact finGrp_mul_right_cancel G G.one _ _ h

private theorem finGrp_inv_inv (G : FinGrp) (a : Fin G.card) : G.inv (G.inv a) = a := by
  have h : G.mul (G.inv (G.inv a)) (G.inv a) = G.mul a (G.inv a) := by
    rw [G.inv_mul, G.mul_inv]
  exact finGrp_mul_right_cancel G (G.inv a) _ _ h

private theorem finGrp_inv_mul_rev (G : FinGrp) (a b : Fin G.card) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h : G.mul (G.inv (G.mul a b)) (G.mul a b) =
      G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) := by
    rw [G.inv_mul, G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.inv_mul, G.one_mul, G.inv_mul]
  exact finGrp_mul_right_cancel G (G.mul a b) _ _ h

private theorem finGrp_conj_one_left (G : FinGrp) (g : Fin G.card) :
    G.conj G.one g = g := by
  simp only [FinGrp.conj, G.one_mul, finGrp_inv_one, G.mul_one]

private theorem finGrp_conj_one_right (G : FinGrp) (h : Fin G.card) :
    G.conj h G.one = G.one := by
  simp only [FinGrp.conj, G.mul_one, G.mul_inv]

private theorem finGrp_conj_mul (G : FinGrp) (h₁ h₂ g : Fin G.card) :
    G.conj (G.mul h₁ h₂) g = G.conj h₁ (G.conj h₂ g) := by
  simp only [FinGrp.conj, finGrp_inv_mul_rev, G.mul_assoc]

private theorem finGrp_conj_eq_iff (G : FinGrp) (h g x : Fin G.card) :
    G.conj h g = x ↔ G.conj (G.inv h) x = g := by
  constructor
  · intro heq
    rw [← heq, ← finGrp_conj_mul, G.inv_mul, finGrp_conj_one_left]
  · intro heq
    rw [← heq, ← finGrp_conj_mul, G.mul_inv, finGrp_conj_one_left]

private def finGrpPow (G : FinGrp) (g : Fin G.card) : Nat → Fin G.card
  | 0 => G.one
  | r + 1 => G.mul g (finGrpPow G g r)

private theorem finGrpPow_add (G : FinGrp) (g : Fin G.card) (a b : Nat) :
    finGrpPow G g (a + b) = G.mul (finGrpPow G g a) (finGrpPow G g b) := by
  induction a with
  | zero => simp [finGrpPow, G.one_mul]
  | succ a' ih =>
    rw [Nat.succ_add]
    simp only [finGrpPow, ih, G.mul_assoc]

private theorem finGrpPow_mul (G : FinGrp) (g : Fin G.card) (a b : Nat) :
    finGrpPow G g (a * b) = finGrpPow G (finGrpPow G g a) b := by
  have hcomm : ∀ k, G.mul (finGrpPow G g k) g = G.mul g (finGrpPow G g k) := by
    intro k
    induction k with
    | zero => simp [finGrpPow, G.one_mul, G.mul_one]
    | succ k' ihk =>
      simp only [finGrpPow, G.mul_assoc, ihk]
  have hcomm2 : ∀ k m, G.mul (finGrpPow G g k) (finGrpPow G g m) =
      G.mul (finGrpPow G g m) (finGrpPow G g k) := by
    intro k m
    induction m with
    | zero => simp [finGrpPow, G.one_mul, G.mul_one]
    | succ m' ihm =>
      rw [finGrpPow, ← G.mul_assoc, hcomm, G.mul_assoc, ihm, ← G.mul_assoc]
  induction b with
  | zero => simp [finGrpPow]
  | succ b' ih =>
    rw [Nat.mul_succ, finGrpPow_add, hcomm2 (a * b') a, ih, finGrpPow]

private theorem finGrpPow_conj_self (G : FinGrp) (g : Fin G.card) (k : Nat) :
    G.conj (finGrpPow G g k) g = g := by
  have hcomm : G.mul (finGrpPow G g k) g = G.mul g (finGrpPow G g k) := by
    induction k with
    | zero => simp [finGrpPow, G.one_mul, G.mul_one]
    | succ k' ih => simp only [finGrpPow, G.mul_assoc, ih]
  simp only [FinGrp.conj, hcomm, G.mul_assoc, G.mul_inv, G.mul_one]

private theorem finGrpPow_eq_one_of_dvd (G : FinGrp) (g : Fin G.card) (r m : Nat)
    (hr : finGrpPow G g r = G.one) (hdvd : r ∣ m) : finGrpPow G g m = G.one := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [finGrpPow_mul, hr]
  induction q with
  | zero => rfl
  | succ q' ih => simp [finGrpPow, ih, G.one_mul]

private theorem dvd_fact (r C : Nat) (hr1 : 1 ≤ r) (hrC : r ≤ C) : r ∣ fact C := by
  induction C with
  | zero => omega
  | succ C' ih =>
    simp only [fact]
    by_cases heq : r = C' + 1
    · subst heq; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

private theorem list_nodup_sublist_length {α : Type} [DecidableEq α] (l₁ l₂ : List α)
    (hnd : l₁.Nodup) (hsub : ∀ x, x ∈ l₁ → x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have hnd_a : a ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    have hsub' : ∀ x, x ∈ xs → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd_a (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have := ih (l₂.erase a) hnd_xs hsub'
    simp only [List.length_cons]
    omega

private theorem list_nodup_map_of_inj_on {α β : Type} (l : List α) (f : α → β)
    (hnd : l.Nodup) (hinj : ∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons]
    have hnd_a := (List.nodup_cons.mp hnd).1
    have hnd_xs := (List.nodup_cons.mp hnd).2
    refine ⟨?_, ih hnd_xs (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
    have hxa := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) hfx
    exact hnd_a (hxa ▸ hx)

private theorem list_filter_bijection {α β : Type} [DecidableEq α] [DecidableEq β]
    (l₁ : List α) (l₂ : List β) (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (f : α → β) (g : β → α)
    (hf_mem : ∀ x, x ∈ l₁ → f x ∈ l₂)
    (hg_mem : ∀ y, y ∈ l₂ → g y ∈ l₁)
    (hgf : ∀ x, x ∈ l₁ → g (f x) = x)
    (hfg : ∀ y, y ∈ l₂ → f (g y) = y) :
    l₁.length = l₂.length := by
  have h1 : l₁.length ≤ l₂.length := by
    have hmap_nd : (l₁.map f).Nodup := list_nodup_map_of_inj_on l₁ f hnd₁ (fun x hx y hy hxy => by
      have := congrArg g hxy
      rw [hgf x hx, hgf y hy] at this
      exact this)
    have hsub : ∀ z, z ∈ l₁.map f → z ∈ l₂ := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact hf_mem x hx
    have hle := list_nodup_sublist_length (l₁.map f) l₂ hmap_nd hsub
    simpa [List.length_map] using hle
  have h2 : l₂.length ≤ l₁.length := by
    have hmap_nd : (l₂.map g).Nodup := list_nodup_map_of_inj_on l₂ g hnd₂ (fun x hx y hy hxy => by
      have := congrArg f hxy
      rw [hfg x hx, hfg y hy] at this
      exact this)
    have hsub : ∀ z, z ∈ l₂.map g → z ∈ l₁ := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact hg_mem y hy
    have hle := list_nodup_sublist_length (l₂.map g) l₁ hmap_nd hsub
    simpa [List.length_map] using hle
  omega

private theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem partition_length_eq_sum {α β : Type} [DecidableEq β]
    (l : List α) (B : List β) (f : α → β) (hndB : B.Nodup)
    (hf : ∀ x, x ∈ l → f x ∈ B) :
    l.length = (B.map fun b => (l.filter fun x => decide (f x = b)).length).sum := by
  induction l with
  | nil =>
    have hz : ∀ (ys : List β), (ys.map fun _ => 0).sum = 0 := by
      intro ys; induction ys with
      | nil => rfl
      | cons _ ts iht => simp [iht]
    simp [hz]
  | cons a xs ih =>
    have hxs : ∀ x, x ∈ xs → f x ∈ B := fun x hx => hf x (List.mem_cons_of_mem a hx)
    have ha : f a ∈ B := hf a (List.mem_cons_self ..)
    simp only [List.length_cons, ih hxs, List.filter_cons]
    have hinc : ∀ (ys : List β), ys.Nodup → f a ∈ ys →
        (ys.map fun b =>
          (if decide (f a = b) = true then a :: xs.filter (fun x => decide (f x = b))
           else xs.filter (fun x => decide (f x = b))).length).sum =
        (ys.map fun b => (xs.filter fun x => decide (f x = b)).length).sum + 1 := by
      intro ys hnd hmem
      induction ys with
      | nil => simp at hmem
      | cons b bs ihb =>
        have hnot : b ∉ bs := (List.nodup_cons.mp hnd).1
        have hnd' : bs.Nodup := (List.nodup_cons.mp hnd).2
        simp only [List.map_cons, List.sum_cons]
        by_cases hba : f a = b
        · subst hba
          have htail : (bs.map fun b' =>
              (if decide (f a = b') = true then a :: xs.filter (fun x => decide (f x = b'))
               else xs.filter (fun x => decide (f x = b'))).length).sum =
              (bs.map fun b' => (xs.filter fun x => decide (f x = b')).length).sum := by
            congr 1
            apply List.map_congr_left
            intro b' hb'
            have hne : f a ≠ b' := fun heq => hnot (heq ▸ hb')
            simp [hne]
          simp only [decide_true, ↓reduceIte, List.length_cons, htail]
          omega
        · have hmem' : f a ∈ bs := by
            rcases List.mem_cons.mp hmem with rfl | h'
            · exact absurd rfl hba
            · exact h'
          have hdec : (decide (f a = b) = true) ↔ False := by simp [hba]
          simp only [hdec, ↓reduceIte]
          rw [ihb hnd' hmem']
          omega
    exact (hinc B hndB ha).symm

private def finGrpConjClassPred (G : FinGrp) (g x : Fin G.card) : Bool :=
  (List.finRange G.card).any fun h => decide (G.conj h g = x)

private def finGrpConjClassCard (G : FinGrp) (g : Fin G.card) : Nat :=
  ((List.finRange G.card).filter (finGrpConjClassPred G g)).length

private theorem orbit_stabilizer (G : FinGrp) (g : Fin G.card) :
    G.card = finGrpConjClassCard G g * G.centCard g := by
  let B := (List.finRange G.card).filter (finGrpConjClassPred G g)
  have hndB : B.Nodup := (List.nodup_finRange G.card).filter _
  have hf : ∀ h, h ∈ List.finRange G.card → G.conj h g ∈ B := by
    intro h hh
    rw [List.mem_filter]
    refine ⟨List.mem_finRange _, ?_⟩
    simp only [finGrpConjClassPred, List.any_eq_true]
    exact ⟨h, hh, by simp⟩
  have hpart := partition_length_eq_sum (List.finRange G.card) B (fun h => G.conj h g) hndB hf
  rw [List.length_finRange] at hpart
  have hfib : ∀ x, x ∈ B →
      ((List.finRange G.card).filter fun h => decide (G.conj h g = x)).length = G.centCard g := by
    intro x hx
    rw [List.mem_filter] at hx
    simp only [finGrpConjClassPred, List.any_eq_true, decide_eq_true_eq] at hx
    obtain ⟨_, h₀, _, hh₀⟩ := hx
    apply list_filter_bijection _ _
      ((List.nodup_finRange G.card).filter _) ((List.nodup_finRange G.card).filter _)
      (fun h => G.mul (G.inv h₀) h) (fun c => G.mul h₀ c)
    · intro h hh
      rw [List.mem_filter] at hh ⊢
      refine ⟨List.mem_finRange _, ?_⟩
      simp only [decide_eq_true_eq] at hh ⊢
      rw [finGrp_conj_mul, hh.2, ← hh₀, ← finGrp_conj_mul, G.inv_mul, finGrp_conj_one_left]
    · intro c hc
      rw [List.mem_filter] at hc ⊢
      refine ⟨List.mem_finRange _, ?_⟩
      simp only [decide_eq_true_eq] at hc ⊢
      rw [finGrp_conj_mul, hc.2, hh₀]
    · intro h _
      rw [← G.mul_assoc, G.mul_inv, G.one_mul]
    · intro c _
      rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  have hmap : B.map (fun b => ((List.finRange G.card).filter fun h => decide (G.conj h g = b)).length) =
      B.map (fun _ => G.centCard g) :=
    List.map_congr_left hfib
  rw [hmap, sum_map_const] at hpart
  exact hpart

private theorem surj_hom_preimage_card (G H : FinGrp) (φ : Fin G.card → Fin H.card)
    (hφ_mul : ∀ a b, φ (G.mul a b) = H.mul (φ a) (φ b))
    (hφ_surj : ∀ y, ∃ x, φ x = y)
    (Q : Fin H.card → Bool) :
    ((List.finRange G.card).filter fun x => Q (φ x)).length * H.card =
      G.card * ((List.finRange H.card).filter Q).length := by
  have hφ_one : φ G.one = H.one := by
    have h1 : H.mul (φ G.one) (φ G.one) = H.mul H.one (φ G.one) := by
      rw [← hφ_mul, G.one_mul, H.one_mul]
    exact finGrp_mul_right_cancel H (φ G.one) _ _ h1
  have hφ_inv : ∀ a, φ (G.inv a) = H.inv (φ a) := by
    intro a
    have h1 : H.mul (φ (G.inv a)) (φ a) = H.mul (H.inv (φ a)) (φ a) := by
      rw [← hφ_mul, G.inv_mul, hφ_one, H.inv_mul]
    exact finGrp_mul_right_cancel H (φ a) _ _ h1
  let K := ((List.finRange G.card).filter fun x => decide (φ x = H.one)).length
  have hfib : ∀ y : Fin H.card,
      ((List.finRange G.card).filter fun x => decide (φ x = y)).length = K := by
    intro y
    obtain ⟨x₀, hx₀⟩ := hφ_surj y
    apply list_filter_bijection _ _
      ((List.nodup_finRange G.card).filter _) ((List.nodup_finRange G.card).filter _)
      (fun x => G.mul (G.inv x₀) x) (fun k => G.mul x₀ k)
    · intro x hx
      rw [List.mem_filter] at hx ⊢
      refine ⟨List.mem_finRange _, ?_⟩
      simp only [decide_eq_true_eq] at hx ⊢
      rw [hφ_mul, hφ_inv, hx₀, hx.2, H.inv_mul]
    · intro k hk
      rw [List.mem_filter] at hk ⊢
      refine ⟨List.mem_finRange _, ?_⟩
      simp only [decide_eq_true_eq] at hk ⊢
      rw [hφ_mul, hx₀, hk.2, H.mul_one]
    · intro x _
      rw [← G.mul_assoc, G.mul_inv, G.one_mul]
    · intro k _
      rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  have hG : G.card = H.card * K := by
    have hpart := partition_length_eq_sum (List.finRange G.card) (List.finRange H.card) φ
      (List.nodup_finRange H.card) (fun _ _ => List.mem_finRange _)
    rw [List.length_finRange] at hpart
    have hmap : (List.finRange H.card).map
        (fun b => ((List.finRange G.card).filter fun x => decide (φ x = b)).length) =
        (List.finRange H.card).map (fun _ => K) :=
      List.map_congr_left (fun y _ => hfib y)
    rw [hmap, sum_map_const, List.length_finRange] at hpart
    exact hpart
  have hP : ((List.finRange G.card).filter fun x => Q (φ x)).length =
      ((List.finRange H.card).filter Q).length * K := by
    let B := (List.finRange H.card).filter Q
    let L := (List.finRange G.card).filter fun x => Q (φ x)
    have hpart := partition_length_eq_sum L B φ ((List.nodup_finRange H.card).filter Q)
      (fun x hx => by
        rw [List.mem_filter] at hx ⊢
        exact ⟨List.mem_finRange _, hx.2⟩)
    have hmap : B.map (fun b => (L.filter fun x => decide (φ x = b)).length) =
        B.map (fun _ => K) := by
      apply List.map_congr_left
      intro b hb
      rw [List.mem_filter] at hb
      have hfilt : L.filter (fun x => decide (φ x = b)) =
          (List.finRange G.card).filter (fun x => decide (φ x = b)) := by
        dsimp only [L]
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases heq : φ x = b
        · simp [heq, hb.2]
        · simp [heq]
      rw [hfilt, hfib b]
    rw [hmap, sum_map_const] at hpart
    exact hpart
  rw [hP, hG]
  have hcomm : ((List.finRange H.card).filter Q).length * K * H.card =
      H.card * K * ((List.finRange H.card).filter Q).length := by
    rw [Nat.mul_assoc, Nat.mul_comm K H.card, ← Nat.mul_assoc, Nat.mul_comm _ H.card,
      Nat.mul_assoc, Nat.mul_comm ((List.finRange H.card).filter Q).length K, ← Nat.mul_assoc]
  exact hcomm

private theorem nodup_finRange_pow_pigeonhole (G : FinGrp) (g : Fin G.card) (C : Nat)
    (hC : G.centCard g ≤ C) :
    ∃ i j : Nat, i < j ∧ j ≤ C ∧ finGrpPow G g i = finGrpPow G g j := by
  let L := (List.range (C + 1)).map (finGrpPow G g)
  have hlen : L.length = C + 1 := by simp [L]
  have hsub : ∀ x, x ∈ L → x ∈ (List.finRange G.card).filter fun h => decide (G.conj h g = g) := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_filter]
    exact ⟨List.mem_finRange _, by simp [finGrpPow_conj_self]⟩
  have hnot_nd : ¬ L.Nodup := by
    intro hnd
    have hle := list_nodup_sublist_length L _ hnd hsub
    rw [hlen] at hle
    change C + 1 ≤ G.centCard g at hle
    omega
  have hdup : ∀ (m : Nat), ¬ ((List.range m).map (finGrpPow G g)).Nodup →
      ∃ i j, i < j ∧ j < m ∧ finGrpPow G g i = finGrpPow G g j := by
    intro m
    induction m with
    | zero => intro h; exact absurd List.nodup_nil h
    | succ m' ih =>
      intro hnd
      rw [List.range_succ, List.map_append, List.map_singleton] at hnd
      by_cases hprev : ((List.range m').map (finGrpPow G g)).Nodup
      · have hmem : finGrpPow G g m' ∈ (List.range m').map (finGrpPow G g) := by
          by_cases hm : finGrpPow G g m' ∈ (List.range m').map (finGrpPow G g)
          · exact hm
          · exfalso; apply hnd
            rw [List.nodup_append]
            refine ⟨hprev, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
            intro a ha b hb heq
            simp only [List.mem_singleton] at hb
            subst hb; subst heq
            exact hm ha
        obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmem
        rw [List.mem_range] at hi
        exact ⟨i, m', hi, by omega, heq⟩
      · obtain ⟨i, j, hij, hjm, heq⟩ := ih hprev
        exact ⟨i, j, hij, by omega, heq⟩
  obtain ⟨i, j, hij, hj, heq⟩ := hdup (C + 1) hnot_nd
  exact ⟨i, j, hij, by omega, heq⟩

private theorem finGrpPow_fact_eq_one_of_centCard_le (G : FinGrp) (g : Fin G.card) (C : Nat)
    (hC : G.centCard g ≤ C) : finGrpPow G g (fact C) = G.one := by
  obtain ⟨i, j, hij, hjC, heq⟩ := nodup_finRange_pow_pigeonhole G g C hC
  have hdiff : j = i + (j - i) := by omega
  rw [hdiff, finGrpPow_add] at heq
  have h1 : G.mul (finGrpPow G g i) G.one = G.mul (finGrpPow G g i) (finGrpPow G g (j - i)) := by
    rw [G.mul_one]; exact heq
  have hr : finGrpPow G g (j - i) = G.one := (finGrp_mul_left_cancel G _ _ _ h1).symm
  exact finGrpPow_eq_one_of_dvd G g (j - i) (fact C) hr (dvd_fact (j - i) C (by omega) (by omega))

/-! ## Section 2: Profinite System Infrastructure, Lifting, and König's Lemma -/

private theorem elem_ext (S : ProfiniteSys) (x y : Elem S)
    (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x; cases y
  congr
  funext n
  exact h n

private theorem elemPow_val (S : ProfiniteSys) (x : Elem S) (r n : Nat) :
    (elemPow S x r).val n = finGrpPow (S.grp n) (x.val n) r := by
  induction r with
  | zero => rfl
  | succ r' ih =>
    simp only [elemPow, elemMul, finGrpPow, ih]

private def projIterAux (S : ProfiniteSys) (m : Nat) :
    ∀ d : Nat, Fin (S.grp (m + d)).card → Fin (S.grp m).card
  | 0, x => x
  | d + 1, x => projIterAux S m d (S.proj (m + d) x)

private def projIter (S : ProfiniteSys) (m k : Nat) (h : m ≤ k)
    (x : Fin (S.grp k).card) : Fin (S.grp m).card :=
  projIterAux S m (k - m) (Fin.cast (congrArg (fun t => (S.grp t).card) (by omega)) x)

private theorem projIterAux_cast (S : ProfiniteSys) (m d1 d2 : Nat) (hd : d1 = d2)
    (x : Fin (S.grp (m + d2)).card) :
    projIterAux S m d1 (Fin.cast (congrArg (fun t => (S.grp t).card) (by omega)) x) =
      projIterAux S m d2 x := by
  subst hd
  rfl

private theorem projIter_eq_aux (S : ProfiniteSys) (m d : Nat) (h : m ≤ m + d)
    (x : Fin (S.grp (m + d)).card) :
    projIter S m (m + d) h x = projIterAux S m d x :=
  projIterAux_cast S m (m + d - m) d (Nat.add_sub_cancel_left m d) x

private theorem projIterAux_mul (S : ProfiniteSys) (m d : Nat)
    (a b : Fin (S.grp (m + d)).card) :
    projIterAux S m d ((S.grp (m + d)).mul a b) =
      (S.grp m).mul (projIterAux S m d a) (projIterAux S m d b) := by
  induction d with
  | zero => rfl
  | succ d' ih =>
    exact (congrArg (projIterAux S m d') (S.proj_mul (m + d') a b)).trans (ih _ _)

private theorem projIter_mul (S : ProfiniteSys) (m k : Nat) (h : m ≤ k)
    (a b : Fin (S.grp k).card) :
    projIter S m k h ((S.grp k).mul a b) =
      (S.grp m).mul (projIter S m k h a) (projIter S m k h b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [projIter_eq_aux]
  exact projIterAux_mul S m d a b

private theorem projIterAux_surj (S : ProfiniteSys) (m d : Nat)
    (y : Fin (S.grp m).card) : ∃ x, projIterAux S m d x = y := by
  induction d with
  | zero => exact ⟨y, rfl⟩
  | succ d' ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨x, hx⟩ := S.proj_surj (m + d') z
    exact ⟨x, by simp only [projIterAux, hx, hz]⟩

private theorem projIter_surj (S : ProfiniteSys) (m k : Nat) (h : m ≤ k)
    (y : Fin (S.grp m).card) : ∃ x, projIter S m k h x = y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨x, hx⟩ := projIterAux_surj S m d y
  exact ⟨x, by rw [projIter_eq_aux]; exact hx⟩

private theorem projIterAux_elem (S : ProfiniteSys) (x : Elem S) (m d : Nat) :
    projIterAux S m d (x.val (m + d)) = x.val m := by
  induction d with
  | zero => rfl
  | succ d' ih =>
    exact (congrArg (projIterAux S m d') (x.compat (m + d'))).trans ih

private theorem projIter_elem (S : ProfiniteSys) (x : Elem S) (m k : Nat) (h : m ≤ k) :
    projIter S m k h (x.val k) = x.val m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [projIter_eq_aux]
  exact projIterAux_elem S x m d

private theorem projIter_self (S : ProfiniteSys) (m : Nat) (x : Fin (S.grp m).card) :
    projIter S m m (Nat.le_refl m) x = x :=
  projIter_eq_aux S m 0 (Nat.le_refl m) x

private theorem projIter_proj (S : ProfiniteSys) (m k : Nat) (h : m ≤ k)
    (x : Fin (S.grp (k + 1)).card) :
    projIter S m (k + 1) (by omega) x = projIter S m k h (S.proj k x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  change projIter S m (m + (d + 1)) (by omega) x = projIter S m (m + d) h (S.proj (m + d) x)
  rw [projIter_eq_aux S m (d + 1), projIter_eq_aux S m d]
  rfl

private theorem projIter_trans (S : ProfiniteSys) (m k r : Nat) (h1 : m ≤ k) (h2 : k ≤ r)
    (x : Fin (S.grp r).card) :
    projIter S m r (Nat.le_trans h1 h2) x = projIter S m k h1 (projIter S k r h2 x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
  induction d with
  | zero =>
    simp only [Nat.add_zero, projIter_self]
  | succ d' ih =>
    change projIter S m ((k + d') + 1) (by omega) x =
      projIter S m k h1 (projIter S k ((k + d') + 1) (by omega) x)
    rw [projIter_proj S m (k + d') (by omega), projIter_proj S k (k + d') (by omega)]
    exact ih (by omega) (S.proj (k + d') x)

/-- Deterministically pick the least preimage under `S.proj n` (zero `Classical.choice`). -/
private def pickPreimage (S : ProfiniteSys) (n : Nat) (y : Fin (S.grp n).card) :
    { x : Fin (S.grp (n + 1)).card // S.proj n x = y } :=
  match hfind : (List.finRange (S.grp (n + 1)).card).find? fun x => decide (S.proj n x = y) with
  | some x =>
    ⟨x, by
      have hp := List.find?_some hfind
      exact of_decide_eq_true hp⟩
  | none =>
    False.elim (by
      obtain ⟨x, hx⟩ := S.proj_surj n y
      have hnone := List.find?_eq_none.mp hfind x (List.mem_finRange x)
      simp [hx] at hnone)

/-- Lift an element at level `k` upwards by choosing preimages deterministically. -/
private def liftUp (S : ProfiniteSys) (k : Nat) (y : Fin (S.grp k).card) :
    ∀ d : Nat, Fin (S.grp (k + d)).card
  | 0 => y
  | d + 1 => (pickPreimage S (k + d) (liftUp S k y d)).1

private theorem liftUp_compat (S : ProfiniteSys) (k : Nat) (y : Fin (S.grp k).card) (d : Nat) :
    S.proj (k + d) (liftUp S k y (d + 1)) = liftUp S k y d :=
  (pickPreimage S (k + d) (liftUp S k y d)).2

private theorem liftUp_cast_compat (S : ProfiniteSys) (k : Nat) (y : Fin (S.grp k).card)
    (n d1 d2 : Nat) (hd1 : d1 = d2 + 1) (heq1 : k + d1 = n + 1) (heq2 : k + d2 = n) :
    S.proj n (Fin.cast (congrArg (fun t => (S.grp t).card) heq1) (liftUp S k y d1)) =
      Fin.cast (congrArg (fun t => (S.grp t).card) heq2) (liftUp S k y d2) := by
  subst hd1
  subst heq2
  exact liftUp_compat S k y d2

/-- Lift an element `y ∈ G_k` to a full compatible element of `Elem S`. -/
private def liftFrom (S : ProfiniteSys) (k : Nat) (y : Fin (S.grp k).card) : Elem S where
  val := fun n =>
    if h : n ≤ k then projIter S n k h y
    else Fin.cast (congrArg (fun t => (S.grp t).card) (by omega)) (liftUp S k y (n - k))
  compat := fun n => by
    by_cases h1 : n + 1 ≤ k
    · have h2 : n ≤ k := by omega
      simp only [h1, h2, ↓reduceDIte]
      have htr := projIter_trans S n (n + 1) k (by omega) h1 y
      rw [htr]
      have hs : projIter S n (n + 1) (by omega) (projIter S (n + 1) k h1 y) =
          S.proj n (projIter S (n + 1) k h1 y) := by
        rw [projIter_proj S n n (Nat.le_refl n), projIter_self]
      exact hs.symm
    · by_cases h2 : n ≤ k
      · have hnk : n = k := by omega
        subst hnk
        simp only [h1, Nat.le_refl, ↓reduceDIte, projIter_self]
        exact liftUp_cast_compat S n y n (n + 1 - n) 0 (by omega) (by omega) (by omega)
      · simp only [h1, h2, ↓reduceDIte]
        exact liftUp_cast_compat S k y n (n + 1 - k) (n - k) (by omega) (by omega) (by omega)

private theorem liftFrom_val (S : ProfiniteSys) (k : Nat) (y : Fin (S.grp k).card) :
    (liftFrom S k y).val k = y := by
  simp only [liftFrom, Nat.le_refl, ↓reduceDIte, projIter_self]

/-- König's lemma for finite inverse systems: a compatible sequence of nonempty subsets has a limit. -/
private theorem konig_elem (S : ProfiniteSys) (P : ∀ n, Fin (S.grp n).card → Prop)
    (hne : ∀ n, ∃ x, P n x)
    (hcompat : ∀ n x, P (n + 1) x → P n (S.proj n x)) :
    ∃ h : Elem S, ∀ n, P n (h.val n) := by
  have hcompatIter : ∀ m k (h : m ≤ k) (y : Fin (S.grp k).card),
      P k y → P m (projIter S m k h y) := by
    intro m k h y hy
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => simpa [projIter_self] using hy
    | succ d' ih =>
      change P m (projIter S m ((m + d') + 1) (by omega) y)
      rw [projIter_proj S m (m + d') (by omega)]
      exact ih (by omega) (S.proj (m + d') y) (hcompat (m + d') y hy)
  let HasDesc (n : Nat) (x : Fin (S.grp n).card) : Prop :=
    ∀ k (h : n ≤ k), ∃ y, P k y ∧ projIter S n k h y = x
  -- Every finite list where for every k there is an element with a descendant at level k
  -- contains an element with descendants at all levels.
  have hlist_pigeon : ∀ (n : Nat) (xs : List (Fin (S.grp n).card)),
      (∀ k (h : n ≤ k), ∃ x ∈ xs, ∃ y, P k y ∧ projIter S n k h y = x) →
      ∃ x ∈ xs, HasDesc n x := by
    intro n xs
    induction xs with
    | nil =>
      intro hall
      obtain ⟨x, hx, _⟩ := hall n (Nat.le_refl n)
      simp at hx
    | cons a as ih =>
      intro hall
      by_cases ha : HasDesc n a
      · exact ⟨a, List.mem_cons_self .., ha⟩
      · have hnot : ∃ k₀, ∃ h₀ : n ≤ k₀, ¬ ∃ y, P k₀ y ∧ projIter S n k₀ h₀ y = a := by
          exact Classical.not_forall.mp (by
            intro h
            apply ha
            intro k hnk
            exact h k hnk) |> fun ⟨k₀, hk₀⟩ =>
            ⟨k₀, Classical.not_forall.mp hk₀⟩
        obtain ⟨k₀, h₀, hnoa⟩ := hnot
        have hall_as : ∀ k (h : n ≤ k), ∃ x ∈ as, ∃ y, P k y ∧ projIter S n k h y = x := by
          intro k hnk
          let K := max k k₀
          obtain ⟨x, hx, y, hyP, hyx⟩ := hall K (by omega)
          have hne_a : x ≠ a := by
            intro hxa
            subst hxa
            apply hnoa
            refine ⟨projIter S k₀ K (by omega) y, hcompatIter k₀ K (by omega) y hyP, ?_⟩
            rw [← projIter_trans S n k₀ K h₀ (by omega) y]
            exact hyx
          have hx_as : x ∈ as := by
            rcases List.mem_cons.mp hx with rfl | h'
            · exact absurd rfl hne_a
            · exact h'
          refine ⟨x, hx_as, projIter S k K (by omega) y, hcompatIter k K (by omega) y hyP, ?_⟩
          rw [← projIter_trans S n k K hnk (by omega) y]
          exact hyx
        obtain ⟨x, hx, hdesc⟩ := ih hall_as
        exact ⟨x, List.mem_cons_of_mem a hx, hdesc⟩
  have hex0 : ∃ x, HasDesc 0 x := by
    obtain ⟨x, _, hdesc⟩ := hlist_pigeon 0 (List.finRange (S.grp 0).card) (fun k hk => by
      obtain ⟨y, hy⟩ := hne k
      exact ⟨projIter S 0 k hk y, List.mem_finRange _, y, hy, rfl⟩)
    exact ⟨x, hdesc⟩
  have hstep : ∀ n x, HasDesc n x → ∃ y, S.proj n y = x ∧ HasDesc (n + 1) y := by
    intro n x hx
    let fib := (List.finRange (S.grp (n + 1)).card).filter fun y => decide (S.proj n y = x)
    obtain ⟨y, hyfib, hdesc⟩ := hlist_pigeon (n + 1) fib (fun k hk => by
      obtain ⟨z, hzP, hzx⟩ := hx k (by omega)
      let y := projIter S (n + 1) k hk z
      have hyx : S.proj n y = x := by
        have h1 : projIter S n (n + 1) (by omega) y = x := by
          rw [← projIter_trans S n (n + 1) k (by omega) hk z]
          exact hzx
        rw [projIter_proj S n n (Nat.le_refl n), projIter_self] at h1
        exact h1
      refine ⟨y, ?_, z, hzP, rfl⟩
      rw [List.mem_filter]
      exact ⟨List.mem_finRange _, by simp [hyx]⟩)
    rw [List.mem_filter] at hyfib
    exact ⟨y, of_decide_eq_true hyfib.2, hdesc⟩
  let build : (n : Nat) → { x : Fin (S.grp n).card // HasDesc n x } :=
    Nat.rec ⟨Classical.choose hex0, Classical.choose_spec hex0⟩
      (fun n prev =>
        let ex := hstep n prev.1 prev.2
        ⟨Classical.choose ex, (Classical.choose_spec ex).2⟩)
  refine ⟨⟨fun n => (build n).1, fun n => ?_⟩, fun n => ?_⟩
  · exact (Classical.choose_spec (hstep n (build n).1 (build n).2)).1
  · obtain ⟨y, hyP, hyx⟩ := (build n).2 n (Nat.le_refl n)
    rw [projIter_self] at hyx
    dsimp only
    rw [← hyx]
    exact hyP

private theorem not_elemConj_imp_level (S : ProfiniteSys) (y g : Elem S)
    (hnot : ¬ ElemConj S y g) :
    ∃ k : Nat, ∀ h : Fin (S.grp k).card, (S.grp k).conj h (g.val k) ≠ y.val k := by
  by_cases hex : ∃ k : Nat, ∀ h : Fin (S.grp k).card, (S.grp k).conj h (g.val k) ≠ y.val k
  · exact hex
  · exfalso
    have hall : ∀ k : Nat, ∃ h : Fin (S.grp k).card, (S.grp k).conj h (g.val k) = y.val k := by
      intro k
      by_cases hk : ∃ h : Fin (S.grp k).card, (S.grp k).conj h (g.val k) = y.val k
      · exact hk
      · exfalso
        apply hex
        exact ⟨k, fun h heq => hk ⟨h, heq⟩⟩
    obtain ⟨h, hh⟩ := konig_elem S (fun n u => (S.grp n).conj u (g.val n) = y.val n) hall
      (fun n u hu => by
        have h1 := congrArg (S.proj n) hu
        have hinv : S.proj n ((S.grp (n + 1)).inv u) = (S.grp n).inv (S.proj n u) := by
          have h2 : (S.grp n).mul (S.proj n ((S.grp (n + 1)).inv u)) (S.proj n u) =
              (S.grp n).mul ((S.grp n).inv (S.proj n u)) (S.proj n u) := by
            rw [← S.proj_mul, (S.grp (n + 1)).inv_mul, (S.grp n).inv_mul]
            exact (elemOne S).compat n
          exact finGrp_mul_right_cancel (S.grp n) _ _ _ h2
        simp only [FinGrp.conj, S.proj_mul, hinv, g.compat n, y.compat n] at h1
        exact h1)
    apply hnot
    refine ⟨h, elem_ext S _ _ (fun n => hh n)⟩

/-! ## Section 3: Pillar 1 — Open Conjugacy Class Rigidity & Torsion-Free Obstruction -/

private theorem open_conj_rigidity (S : ProfiniteSys) (g : Elem S) (m : Nat)
    (hopen : HasOpenConjClass S g m) :
    (∀ k : Nat, m ≤ k → (S.grp k).centCard (g.val k) = (S.grp m).centCard (g.val m)) ∧
    elemPow S g (fact ((S.grp m).centCard (g.val m))) = elemOne S := by
  have hcent : ∀ k : Nat, m ≤ k → (S.grp k).centCard (g.val k) = (S.grp m).centCard (g.val m) := by
    intro k hmk
    have hpred : ∀ x : Fin (S.grp k).card,
        finGrpConjClassPred (S.grp k) (g.val k) x =
          finGrpConjClassPred (S.grp m) (g.val m) (projIter S m k hmk x) := by
      intro x
      have hiff : finGrpConjClassPred (S.grp k) (g.val k) x = true ↔
          finGrpConjClassPred (S.grp m) (g.val m) (projIter S m k hmk x) = true := by
        simp only [finGrpConjClassPred, List.any_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨h, _, hh⟩
          refine ⟨projIter S m k hmk h, List.mem_finRange _, ?_⟩
          have hinv : projIter S m k hmk ((S.grp k).inv h) =
              (S.grp m).inv (projIter S m k hmk h) := by
            have h1 : (S.grp m).mul (projIter S m k hmk ((S.grp k).inv h)) (projIter S m k hmk h) =
                (S.grp m).mul ((S.grp m).inv (projIter S m k hmk h)) (projIter S m k hmk h) := by
              rw [← projIter_mul, (S.grp k).inv_mul, (S.grp m).inv_mul]
              exact projIter_elem S (elemOne S) m k hmk
            exact finGrp_mul_right_cancel (S.grp m) _ _ _ h1
          have h2 := congrArg (projIter S m k hmk) hh
          simp only [FinGrp.conj, projIter_mul, hinv, projIter_elem] at h2
          exact h2
        · rintro ⟨u, _, hu⟩
          obtain ⟨v, hv⟩ := projIter_surj S m k hmk u
          let z := (S.grp k).conj ((S.grp k).inv v) x
          have hz_proj : projIter S m k hmk z = g.val m := by
            have hinv : projIter S m k hmk ((S.grp k).inv v) =
                (S.grp m).inv (projIter S m k hmk v) := by
              have h1 : (S.grp m).mul (projIter S m k hmk ((S.grp k).inv v)) (projIter S m k hmk v) =
                  (S.grp m).mul ((S.grp m).inv (projIter S m k hmk v)) (projIter S m k hmk v) := by
                rw [← projIter_mul, (S.grp k).inv_mul, (S.grp m).inv_mul]
                exact projIter_elem S (elemOne S) m k hmk
              exact finGrp_mul_right_cancel (S.grp m) _ _ _ h1
            have hinv2 : projIter S m k hmk ((S.grp k).inv ((S.grp k).inv v)) =
                (S.grp m).inv ((S.grp m).inv (projIter S m k hmk v)) := by
              rw [finGrp_inv_inv, finGrp_inv_inv]
            dsimp only [z, FinGrp.conj]
            rw [projIter_mul, projIter_mul, hinv, hinv2, hv]
            exact (finGrp_conj_eq_iff (S.grp m) u (g.val m) (projIter S m k hmk x)).mp hu
          let lz := liftFrom S k z
          have hcoset : InCoset S m g lz := by
            dsimp only [InCoset]
            rw [← projIter_elem S lz m k hmk, liftFrom_val, hz_proj]
          obtain ⟨w, hw⟩ := hopen lz hcoset
          have hwk : (S.grp k).conj (w.val k) (g.val k) = z := by
            have h1 := congrArg (fun e => e.val k) hw
            simpa only [elemConj, elemMul, elemInv, FinGrp.conj, lz, liftFrom_val] using h1
          refine ⟨(S.grp k).mul v (w.val k), List.mem_finRange _, ?_⟩
          rw [finGrp_conj_mul, hwk]
          exact (finGrp_conj_eq_iff (S.grp k) v z x).mpr rfl
      cases hl : finGrpConjClassPred (S.grp k) (g.val k) x <;>
        cases hr : finGrpConjClassPred (S.grp m) (g.val m) (projIter S m k hmk x)
      · rfl
      · exact absurd (hiff.mpr hr) (by simp [hl])
      · exact absurd (hiff.mp hl) (by simp [hr])
      · rfl
    have hpre := surj_hom_preimage_card (S.grp k) (S.grp m) (projIter S m k hmk)
      (projIter_mul S m k hmk) (projIter_surj S m k hmk) (finGrpConjClassPred (S.grp m) (g.val m))
    have hfilt : ((List.finRange (S.grp k).card).filter fun x =>
          finGrpConjClassPred (S.grp m) (g.val m) (projIter S m k hmk x)) =
        ((List.finRange (S.grp k).card).filter (finGrpConjClassPred (S.grp k) (g.val k))) :=
      List.filter_congr (fun x _ => (hpred x).symm)
    rw [hfilt] at hpre
    change finGrpConjClassCard (S.grp k) (g.val k) * (S.grp m).card =
      (S.grp k).card * finGrpConjClassCard (S.grp m) (g.val m) at hpre
    have hos_k := orbit_stabilizer (S.grp k) (g.val k)
    have hos_m := orbit_stabilizer (S.grp m) (g.val m)
    have hck_pos : 0 < finGrpConjClassCard (S.grp k) (g.val k) := by
      have hpos := (S.grp k).card_pos
      rw [hos_k] at hpos
      exact Nat.pos_of_mul_pos_right hpos
    have hcm_pos : 0 < finGrpConjClassCard (S.grp m) (g.val m) := by
      have hpos := (S.grp m).card_pos
      rw [hos_m] at hpos
      exact Nat.pos_of_mul_pos_right hpos
    rw [hos_m, hos_k] at hpre
    have heq1 : (finGrpConjClassCard (S.grp k) (g.val k) * finGrpConjClassCard (S.grp m) (g.val m)) *
          (S.grp m).centCard (g.val m) =
        (finGrpConjClassCard (S.grp k) (g.val k) * finGrpConjClassCard (S.grp m) (g.val m)) *
          (S.grp k).centCard (g.val k) := by
      have hL : finGrpConjClassCard (S.grp k) (g.val k) *
            (finGrpConjClassCard (S.grp m) (g.val m) * (S.grp m).centCard (g.val m)) =
          (finGrpConjClassCard (S.grp k) (g.val k) * finGrpConjClassCard (S.grp m) (g.val m)) *
            (S.grp m).centCard (g.val m) := (Nat.mul_assoc _ _ _).symm
      have hR : finGrpConjClassCard (S.grp k) (g.val k) * (S.grp k).centCard (g.val k) *
            finGrpConjClassCard (S.grp m) (g.val m) =
          (finGrpConjClassCard (S.grp k) (g.val k) * finGrpConjClassCard (S.grp m) (g.val m)) *
            (S.grp k).centCard (g.val k) := by
        rw [Nat.mul_assoc, Nat.mul_comm ((S.grp k).centCard (g.val k)), ← Nat.mul_assoc]
      rw [← hL, ← hR]
      exact hpre
    exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hck_pos hcm_pos) heq1).symm
  refine ⟨hcent, elem_ext S _ _ (fun n => ?_)⟩
  rw [elemPow_val]
  by_cases hmn : m ≤ n
  · exact finGrpPow_fact_eq_one_of_centCard_le (S.grp n) (g.val n)
      ((S.grp m).centCard (g.val m)) (Nat.le_of_eq (hcent n hmn))
  · have hnm : n ≤ m := by omega
    have hm_eq : finGrpPow (S.grp m) (g.val m) (fact ((S.grp m).centCard (g.val m))) = (S.grp m).one :=
      finGrpPow_fact_eq_one_of_centCard_le (S.grp m) (g.val m) _ (Nat.le_refl _)
    have h1 := projIter_elem S (elemPow S g (fact ((S.grp m).centCard (g.val m)))) n m hnm
    rw [elemPow_val, elemPow_val, hm_eq] at h1
    rw [← h1]
    exact projIter_elem S (elemOne S) n m hnm

private theorem elemConj_symm (S : ProfiniteSys) (x y : Elem S) (h : ElemConj S x y) :
    ElemConj S y x := by
  obtain ⟨u, hu⟩ := h
  refine ⟨elemInv S u, elem_ext S _ _ (fun n => ?_)⟩
  have hn := congrArg (fun e => e.val n) hu
  exact (finGrp_conj_eq_iff (S.grp n) (u.val n) (y.val n) (x.val n)).mp hn

private theorem elemConj_trans (S : ProfiniteSys) (x y z : Elem S)
    (h1 : ElemConj S x y) (h2 : ElemConj S y z) : ElemConj S x z := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨elemMul S u v, elem_ext S _ _ (fun n => ?_)⟩
  have h1n : (S.grp n).conj (u.val n) (y.val n) = x.val n := congrArg (fun e => e.val n) hu
  have h2n : (S.grp n).conj (v.val n) (z.val n) = y.val n := congrArg (fun e => e.val n) hv
  change (S.grp n).conj ((S.grp n).mul (u.val n) (v.val n)) (z.val n) = x.val n
  rw [finGrp_conj_mul, h2n, h1n]

private theorem elemPow_conj (S : ProfiniteSys) (h g : Elem S) (r : Nat) :
    elemPow S (elemConj S h g) r = elemConj S h (elemPow S g r) := by
  apply elem_ext S
  intro n
  rw [elemPow_val]
  induction r with
  | zero =>
    simp only [finGrpPow, elemPow, elemConj, elemMul, elemInv]
    exact (finGrp_conj_one_right (S.grp n) (h.val n)).symm
  | succ r' ih =>
    simp only [finGrpPow, ih]
    change (S.grp n).mul ((S.grp n).conj (h.val n) (g.val n))
        ((S.grp n).conj (h.val n) ((elemPow S g r').val n)) =
      (S.grp n).conj (h.val n) ((S.grp n).mul (g.val n) ((elemPow S g r').val n))
    simp only [FinGrp.conj, (S.grp n).mul_assoc, ← (S.grp n).mul_assoc ((S.grp n).inv (h.val n)),
      (S.grp n).inv_mul, (S.grp n).one_mul]

private theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => decide
  | succ n' ih =>
    simp only [fact]
    have hmul := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n')) ih
    omega

private theorem infinite_strict_level (S : ProfiniteSys) (hinf : IsInfiniteSys S) (m : Nat) :
    ∃ k, m < k ∧ (S.grp m).card < (S.grp k).card := by
  obtain ⟨k, hk⟩ := hinf m
  by_cases hmk : m < k
  · exact ⟨k, hmk, hk⟩
  · exfalso
    have hkm : k ≤ m := by omega
    have hsurj := projIter_surj S k m hkm
    have hle : (S.grp k).card ≤ (S.grp m).card := by
      have hfib_pos : 1 ≤ ((List.finRange (S.grp m).card).filter fun x =>
          decide (projIter S k m hkm x = (S.grp k).one)).length := by
        obtain ⟨x, hx⟩ := hsurj (S.grp k).one
        have hmem : x ∈ (List.finRange (S.grp m).card).filter fun x =>
            decide (projIter S k m hkm x = (S.grp k).one) := by
          rw [List.mem_filter]; exact ⟨List.mem_finRange _, by simp [hx]⟩
        exact List.length_pos_of_mem hmem
      have h1 : 1 * (S.grp k).card ≤ ((List.finRange (S.grp m).card).filter fun x =>
          decide (projIter S k m hkm x = (S.grp k).one)).length * (S.grp k).card :=
        Nat.mul_le_mul_right _ hfib_pos
      have h2 := surj_hom_preimage_card (S.grp m) (S.grp k) (projIter S k m hkm)
        (projIter_mul S k m hkm) hsurj (fun y => decide (y = (S.grp k).one))
      have hunit : ((List.finRange (S.grp k).card).filter fun y => decide (y = (S.grp k).one)).length = 1 := by
        have hsub : ((List.finRange (S.grp k).card).filter fun y => decide (y = (S.grp k).one)).length ≤ 1 := by
          have hnd := (List.nodup_finRange (S.grp k).card).filter (fun y => decide (y = (S.grp k).one))
          exact list_nodup_sublist_length _ [(S.grp k).one] hnd (fun y hy => by
            rw [List.mem_filter] at hy
            simp only [List.mem_singleton]
            exact of_decide_eq_true hy.2)
        have hpos : 0 < ((List.finRange (S.grp k).card).filter fun y => decide (y = (S.grp k).one)).length :=
          List.length_pos_of_mem (a := (S.grp k).one)
            (by rw [List.mem_filter]; exact ⟨List.mem_finRange _, by simp only [decide_true]⟩)
        omega
      rw [hunit, Nat.mul_one] at h2
      omega
    omega

private theorem surj_strict_card_has_two_preimages (S : ProfiniteSys) (m k : Nat)
    (hmk : m ≤ k) (hcard : (S.grp m).card < (S.grp k).card) (y : Fin (S.grp m).card) :
    ∃ x₁ x₂ : Fin (S.grp k).card,
      projIter S m k hmk x₁ = y ∧ projIter S m k hmk x₂ = y ∧ x₁ ≠ x₂ := by
  let fib := (List.finRange (S.grp k).card).filter fun x => decide (projIter S m k hmk x = y)
  have hpre := surj_hom_preimage_card (S.grp k) (S.grp m) (projIter S m k hmk)
    (projIter_mul S m k hmk) (projIter_surj S m k hmk) (fun z => decide (z = y))
  have hunit : ((List.finRange (S.grp m).card).filter fun z => decide (z = y)).length = 1 := by
    have hle : ((List.finRange (S.grp m).card).filter fun z => decide (z = y)).length ≤ 1 :=
      list_nodup_sublist_length _ [y] ((List.nodup_finRange _).filter _) (fun z hz => by
        rw [List.mem_filter] at hz; simp [of_decide_eq_true hz.2])
    have hpos : 0 < ((List.finRange (S.grp m).card).filter fun z => decide (z = y)).length :=
      List.length_pos_of_mem (a := y)
        (by rw [List.mem_filter]; exact ⟨List.mem_finRange _, by simp only [decide_true]⟩)
    omega
  rw [hunit, Nat.mul_one] at hpre
  have hfib_ge2 : 2 ≤ fib.length := by
    by_cases h : 2 ≤ fib.length
    · exact h
    · have hle : fib.length ≤ 1 := by omega
      have hmul : fib.length * (S.grp m).card ≤ 1 * (S.grp m).card :=
        Nat.mul_le_mul_right _ hle
      change fib.length * (S.grp m).card = (S.grp k).card at hpre
      omega
  have hnd : fib.Nodup := (List.nodup_finRange _).filter _
  cases hfib : fib with
  | nil => rw [hfib] at hfib_ge2; simp at hfib_ge2
  | cons x₁ rest =>
    cases rest with
    | nil => rw [hfib] at hfib_ge2; simp at hfib_ge2
    | cons x₂ _ =>
      rw [hfib] at hnd
      have hne : x₁ ≠ x₂ := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..)
      have hx1 : x₁ ∈ fib := by rw [hfib]; exact List.mem_cons_self ..
      have hx2 : x₂ ∈ fib := by rw [hfib]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      rw [List.mem_filter] at hx1 hx2
      exact ⟨x₁, x₂, of_decide_eq_true hx1.2, of_decide_eq_true hx2.2, hne⟩

/-- Diagonal limit of a nested sequence of elements `(x_n, m_n)` with `m_n < m_{n+1}` and
`(x_{n+1}).val (m_n) = (x_n).val (m_n)`. -/
private theorem diag_limit_clean (S : ProfiniteSys)
    (m : Nat → Nat) (x : Nat → Elem S)
    (hm_inc : ∀ n, m n < m (n + 1))
    (hcompat : ∀ n, (x (n + 1)).val (m n) = (x n).val (m n)) :
    ∃ lim : Elem S, ∀ n, lim.val (m n) = (x n).val (m n) := by
  have hm_ge : ∀ n, n ≤ m n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n' ih =>
      have := hm_inc n'
      omega
  have hm_mono : ∀ a b, a ≤ b → m a ≤ m b := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha
      exact Nat.le_refl _
    | succ b' ih =>
      by_cases heq : a = b' + 1
      · subst heq; exact Nat.le_refl _
      · have := ih (by omega)
        have := hm_inc b'
        omega
  have hcompat_le : ∀ a b, a ≤ b → (x b).val (m a) = (x a).val (m a) := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha
      rfl
    | succ b' ih =>
      by_cases heq : a = b' + 1
      · subst heq; rfl
      · have hab' : a ≤ b' := by omega
        have hma : m a ≤ m b' := hm_mono a b' hab'
        rw [← projIter_elem S (x (b' + 1)) (m a) (m b') hma, hcompat b',
          projIter_elem S (x b') (m a) (m b') hma, ih hab']
  refine ⟨⟨fun k => (x k).val k, fun k => ?_⟩, fun n => hcompat_le n (m n) (hm_ge n)⟩
  rw [(x (k + 1)).compat k]
  have hkm : k ≤ m k := hm_ge k
  rw [← projIter_elem S (x (k + 1)) k (m k) hkm, hcompat k, projIter_elem S (x k) k (m k) hkm]

private theorem torsionFree_infinite_not_covered (S : ProfiniteSys)
    (hinf : IsInfiniteSys S) (htf : IsTorsionFree S) :
    ¬ CoveredByCountableConj S := by
  intro ⟨g, hcov⟩
  have hstep : ∀ (n m : Nat) (x : Elem S),
      ∃ (m' : Nat) (x' : Elem S),
        m < m' ∧ x'.val m = x.val m ∧
        ∀ h : Fin (S.grp m').card, (S.grp m').conj h ((g n).val m') ≠ x'.val m' := by
    intro n m x
    by_cases hg1 : g n = elemOne S
    · obtain ⟨k, hmk, hcard⟩ := infinite_strict_level S hinf m
      obtain ⟨u₁, u₂, hu₁, hu₂, hne⟩ :=
        surj_strict_card_has_two_preimages S m k (by omega) hcard (x.val m)
      by_cases hu1_one : u₁ = (S.grp k).one
      · have hu2_ne : u₂ ≠ (S.grp k).one := fun h => hne (hu1_one.trans h.symm)
        refine ⟨k, liftFrom S k u₂, hmk, ?_, fun h heq => ?_⟩
        · rw [← projIter_elem S (liftFrom S k u₂) m k (by omega), liftFrom_val, hu₂]
        · rw [hg1, liftFrom_val] at heq
          change (S.grp k).conj h (S.grp k).one = u₂ at heq
          rw [finGrp_conj_one_right] at heq
          exact hu2_ne heq.symm
      · refine ⟨k, liftFrom S k u₁, hmk, ?_, fun h heq => ?_⟩
        · rw [← projIter_elem S (liftFrom S k u₁) m k (by omega), liftFrom_val, hu₁]
        · rw [hg1, liftFrom_val] at heq
          change (S.grp k).conj h (S.grp k).one = u₁ at heq
          rw [finGrp_conj_one_right] at heq
          exact hu1_one heq.symm
    · have hex_escape : ∃ y : Elem S, InCoset S m x y ∧ ¬ ElemConj S y (g n) := by
        by_cases h : ∃ y : Elem S, InCoset S m x y ∧ ¬ ElemConj S y (g n)
        · exact h
        · exfalso
          have hall : ∀ y : Elem S, InCoset S m x y → ElemConj S y (g n) := by
            intro y hy
            by_cases hc : ElemConj S y (g n)
            · exact hc
            · exact absurd ⟨y, hy, hc⟩ h
          have hx_conj : ElemConj S x (g n) := hall x rfl
          have hopen : HasOpenConjClass S x m := fun y hy =>
            elemConj_trans S y (g n) x (hall y hy) (elemConj_symm S x (g n) hx_conj)
          let r := fact ((S.grp m).centCard (x.val m))
          have hpow_x : elemPow S x r = elemOne S := (open_conj_rigidity S x m hopen).2
          obtain ⟨u, hu⟩ := hx_conj
          have hpow_g : elemPow S (g n) r = elemOne S := by
            rw [← hu, elemPow_conj] at hpow_x
            exact elem_ext S (elemPow S (g n) r) (elemOne S) (fun k => by
              have hk : (S.grp k).conj (u.val k) ((elemPow S (g n) r).val k) = (S.grp k).one :=
                congrArg (fun e => e.val k) hpow_x
              have h2 := (finGrp_conj_eq_iff (S.grp k) (u.val k) _ (S.grp k).one).mp hk
              rw [finGrp_conj_one_right] at h2
              exact h2.symm)
          exact htf (g n) hg1 r (fact_pos _) hpow_g
      obtain ⟨y, hycoset, hynot⟩ := hex_escape
      obtain ⟨k, hk⟩ := not_elemConj_imp_level S y (g n) hynot
      let m' := max k (m + 1)
      refine ⟨m', y, by omega, hycoset, fun h heq => ?_⟩
      have hkm' : k ≤ m' := by omega
      have hinv : projIter S k m' hkm' ((S.grp m').inv h) =
          (S.grp k).inv (projIter S k m' hkm' h) := by
        have h1 : (S.grp k).mul (projIter S k m' hkm' ((S.grp m').inv h)) (projIter S k m' hkm' h) =
            (S.grp k).mul ((S.grp k).inv (projIter S k m' hkm' h)) (projIter S k m' hkm' h) := by
          rw [← projIter_mul, (S.grp m').inv_mul, (S.grp k).inv_mul]
          exact projIter_elem S (elemOne S) k m' hkm'
        exact finGrp_mul_right_cancel (S.grp k) _ _ _ h1
      have h2 := congrArg (projIter S k m' hkm') heq
      simp only [FinGrp.conj, projIter_mul, hinv, projIter_elem] at h2
      exact hk (projIter S k m' hkm' h) h2
  let seq : Nat → (Nat × Elem S) :=
    Nat.rec (0, elemOne S) (fun n prev =>
      let ex := hstep n prev.1 prev.2
      (Classical.choose ex, Classical.choose (Classical.choose_spec ex)))
  have hseq_prop : ∀ n,
      (seq n).1 < (seq (n + 1)).1 ∧
      (seq (n + 1)).2.val (seq n).1 = (seq n).2.val (seq n).1 ∧
      ∀ h : Fin (S.grp (seq (n + 1)).1).card,
        (S.grp (seq (n + 1)).1).conj h ((g n).val (seq (n + 1)).1) ≠
          (seq (n + 1)).2.val (seq (n + 1)).1 := by
    intro n
    exact Classical.choose_spec (Classical.choose_spec (hstep n (seq n).1 (seq n).2))
  obtain ⟨lim, hlim⟩ := diag_limit_clean S (fun n => (seq n).1) (fun n => (seq n).2)
    (fun n => (hseq_prop n).1) (fun n => (hseq_prop n).2.1)
  obtain ⟨n, h, hh⟩ := hcov lim
  have hval := congrArg (fun e => e.val (seq (n + 1)).1) hh
  rw [hlim (n + 1)] at hval
  exact (hseq_prop n).2.2 (h.val (seq (n + 1)).1) hval

/-! ## Section 4: Pillar 2 — Infinite Abelian Quotients -/

private theorem abelian_infinite_not_covered (A : ProfiniteSys)
    (hinf : IsInfiniteSys A) (hab : IsAbelianSys A) :
    ¬ CoveredByCountableConj A := by
  intro ⟨g, hcov⟩
  have hstep : ∀ (n m : Nat) (x : Elem A),
      ∃ (m' : Nat) (x' : Elem A),
        m < m' ∧ x'.val m = x.val m ∧ x'.val m' ≠ (g n).val m' := by
    intro n m x
    obtain ⟨k, hmk, hcard⟩ := infinite_strict_level A hinf m
    obtain ⟨u₁, u₂, hu₁, hu₂, hne⟩ :=
      surj_strict_card_has_two_preimages A m k (by omega) hcard (x.val m)
    by_cases h1 : u₁ = (g n).val k
    · have h2 : u₂ ≠ (g n).val k := fun heq => hne (h1.trans heq.symm)
      refine ⟨k, liftFrom A k u₂, hmk, ?_, ?_⟩
      · rw [← projIter_elem A (liftFrom A k u₂) m k (by omega), liftFrom_val, hu₂]
      · rw [liftFrom_val]; exact h2
    · refine ⟨k, liftFrom A k u₁, hmk, ?_, ?_⟩
      · rw [← projIter_elem A (liftFrom A k u₁) m k (by omega), liftFrom_val, hu₁]
      · rw [liftFrom_val]; exact h1
  let seq : Nat → (Nat × Elem A) :=
    Nat.rec (0, elemOne A) (fun n prev =>
      let ex := hstep n prev.1 prev.2
      (Classical.choose ex, Classical.choose (Classical.choose_spec ex)))
  have hseq_prop : ∀ n,
      (seq n).1 < (seq (n + 1)).1 ∧
      (seq (n + 1)).2.val (seq n).1 = (seq n).2.val (seq n).1 ∧
      (seq (n + 1)).2.val (seq (n + 1)).1 ≠ (g n).val (seq (n + 1)).1 := by
    intro n
    exact Classical.choose_spec (Classical.choose_spec (hstep n (seq n).1 (seq n).2))
  obtain ⟨lim, hlim⟩ := diag_limit_clean A (fun n => (seq n).1) (fun n => (seq n).2)
    (fun n => (hseq_prop n).1) (fun n => (hseq_prop n).2.1)
  obtain ⟨n, h, hh⟩ := hcov lim
  have hval := congrArg (fun e => e.val (seq (n + 1)).1) hh
  rw [hlim (n + 1)] at hval
  change (A.grp _).conj (h.val _) ((g n).val _) = (seq (n + 1)).2.val _ at hval
  simp only [FinGrp.conj] at hval
  rw [hab _ (h.val _) ((g n).val _), (A.grp _).mul_assoc, (A.grp _).mul_inv, (A.grp _).mul_one] at hval
  exact (hseq_prop n).2.2 hval.symm

private theorem surj_abelian_quotient_not_covered (S A : ProfiniteSys)
    (hinf : IsInfiniteSys A) (hab : IsAbelianSys A)
    (hf : ∃ f : Elem S → Elem A,
      (∀ x y, f (elemMul S x y) = elemMul A (f x) (f y)) ∧
      (∀ y, ∃ x, f x = y)) :
    ¬ CoveredByCountableConj S := by
  obtain ⟨f, hfmul, hfsurj⟩ := hf
  intro ⟨g, hcov⟩
  apply abelian_infinite_not_covered A hinf hab
  refine ⟨fun n => f (g n), fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hfsurj y
  obtain ⟨n, h, hh⟩ := hcov x
  have hfone : f (elemOne S) = elemOne A := by
    apply elem_ext A
    intro k
    have h1 : (A.grp k).mul ((f (elemOne S)).val k) ((f (elemOne S)).val k) =
        (A.grp k).mul (A.grp k).one ((f (elemOne S)).val k) := by
      have hm : (f (elemMul S (elemOne S) (elemOne S))).val k =
          (A.grp k).mul ((f (elemOne S)).val k) ((f (elemOne S)).val k) :=
        congrArg (fun e => e.val k) (hfmul (elemOne S) (elemOne S))
      have hone : elemMul S (elemOne S) (elemOne S) = elemOne S :=
        elem_ext S _ _ (fun j => (S.grp j).one_mul _)
      rw [hone] at hm
      rw [← hm, (A.grp k).one_mul]
    exact finGrp_mul_right_cancel (A.grp k) _ _ _ h1
  have hfinv : f (elemInv S h) = elemInv A (f h) := by
    apply elem_ext A
    intro k
    have hm : (f (elemMul S (elemInv S h) h)).val k =
        (A.grp k).mul ((f (elemInv S h)).val k) ((f h).val k) :=
      congrArg (fun e => e.val k) (hfmul (elemInv S h) h)
    have hinv : elemMul S (elemInv S h) h = elemOne S :=
      elem_ext S _ _ (fun j => (S.grp j).inv_mul _)
    rw [hinv, hfone] at hm
    have h1 : (A.grp k).mul ((f (elemInv S h)).val k) ((f h).val k) =
        (A.grp k).mul ((A.grp k).inv ((f h).val k)) ((f h).val k) := by
      rw [← hm, (A.grp k).inv_mul]
      rfl
    exact finGrp_mul_right_cancel (A.grp k) _ _ _ h1
  refine ⟨n, f h, ?_⟩
  rw [← hh]
  dsimp only [elemConj]
  rw [hfmul, hfmul, hfinv]

/-! ## Section 5: Pillar 3 — Pro-3 Dihedral Group `D_{3^∞}` -/

private theorem dih3_div_compat (x : Elem dih3Sys) (n : Nat) :
    (x.val (n + 1)).val / 3 ^ (n + 2) = (x.val n).val / 3 ^ (n + 1) := by
  have hc : (x.val (n + 1)).val / 3 ^ (n + 2) * 3 ^ (n + 1) +
      (x.val (n + 1)).val % 3 ^ (n + 2) % 3 ^ (n + 1) = (x.val n).val :=
    congrArg Fin.val (x.compat n)
  have hN : 0 < 3 ^ (n + 1) := Nat.pow_pos (by decide)
  have hmod : (x.val (n + 1)).val % 3 ^ (n + 2) % 3 ^ (n + 1) < 3 ^ (n + 1) := Nat.mod_lt _ hN
  have hL : ((x.val (n + 1)).val / 3 ^ (n + 2) * 3 ^ (n + 1) +
      (x.val (n + 1)).val % 3 ^ (n + 2) % 3 ^ (n + 1)) / 3 ^ (n + 1) =
      (x.val (n + 1)).val / 3 ^ (n + 2) := by
    rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hmod, Nat.add_zero]
  rw [← hL, hc]

private theorem dih3_div_eq_zero (x : Elem dih3Sys) (n : Nat) :
    (x.val n).val / 3 ^ (n + 1) = (x.val 0).val / 3 := by
  induction n with
  | zero => rfl
  | succ n' ih => rw [dih3_div_compat, ih]

private theorem dih3_mod_compat (x : Elem dih3Sys) (n : Nat) :
    (x.val (n + 1)).val % 3 ^ (n + 2) % 3 ^ (n + 1) = (x.val n).val % 3 ^ (n + 1) := by
  have hc : (x.val (n + 1)).val / 3 ^ (n + 2) * 3 ^ (n + 1) +
      (x.val (n + 1)).val % 3 ^ (n + 2) % 3 ^ (n + 1) = (x.val n).val :=
    congrArg Fin.val (x.compat n)
  have hN : 0 < 3 ^ (n + 1) := Nat.pow_pos (by decide)
  have hmod : (x.val (n + 1)).val % 3 ^ (n + 2) % 3 ^ (n + 1) < 3 ^ (n + 1) := Nat.mod_lt _ hN
  have hL : ((x.val (n + 1)).val / 3 ^ (n + 2) * 3 ^ (n + 1) +
      (x.val (n + 1)).val % 3 ^ (n + 2) % 3 ^ (n + 1)) % 3 ^ (n + 1) =
      (x.val (n + 1)).val % 3 ^ (n + 2) % 3 ^ (n + 1) := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
  rw [← hL, hc]

private theorem two_mul_half_pow3 (k : Nat) :
    (2 * ((3 ^ k + 1) / 2)) % 3 ^ k = 1 % 3 ^ k := by
  have hodd : 3 ^ k % 2 = 1 := by
    induction k with
    | zero => decide
    | succ k' ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have heq : 2 * ((3 ^ k + 1) / 2) = 3 ^ k + 1 := by omega
  rw [heq, Nat.add_mod_left]

private theorem dih3Flip_has_open_conj : HasOpenConjClass dih3Sys dih3Flip 0 := by
  intro x hcoset
  have hs0 : (x.val 0).val / 3 = 1 := by
    have h0 : (x.val 0).val = (dih3Flip.val 0).val := congrArg Fin.val hcoset
    dsimp only [dih3Flip, dihMk] at h0
    rw [h0]
  let t : ∀ n, Nat := fun n => ((x.val n).val % 3 ^ (n + 1) * ((3 ^ (n + 1) + 1) / 2)) % 3 ^ (n + 1)
  have htwo_t : ∀ n, (2 * t n) % 3 ^ (n + 1) = (x.val n).val % 3 ^ (n + 1) := by
    intro n
    have h1 : (2 * t n) % 3 ^ (n + 1) =
        ((x.val n).val % 3 ^ (n + 1) * (2 * ((3 ^ (n + 1) + 1) / 2))) % 3 ^ (n + 1) := by
      dsimp only [t]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_comm 2 ((x.val n).val % 3 ^ (n + 1)), Nat.mul_assoc]
    rw [h1, Nat.mul_mod, two_mul_half_pow3, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one]
  have ht_compat : ∀ n, t (n + 1) % 3 ^ (n + 1) = t n := by
    intro n
    have hN : 0 < 3 ^ (n + 1) := Nat.pow_pos (by decide)
    have hdvd : 3 ^ (n + 1) ∣ 3 ^ (n + 2) := ⟨3, Nat.pow_succ 3 (n + 1)⟩
    have h1 : (2 * (t (n + 1) % 3 ^ (n + 1))) % 3 ^ (n + 1) = (2 * t n) % 3 ^ (n + 1) := by
      have hL : (2 * (t (n + 1) % 3 ^ (n + 1))) % 3 ^ (n + 1) =
          (2 * t (n + 1)) % 3 ^ (n + 2) % 3 ^ (n + 1) := by
        rw [Nat.mod_mod_of_dvd (2 * t (n + 1)) hdvd, Nat.mul_mod 2 (t (n + 1) % 3 ^ (n + 1)),
          Nat.mod_mod, ← Nat.mul_mod]
      rw [hL, htwo_t (n + 1), dih3_mod_compat x n, htwo_t n]
    have h2 : ((t (n + 1) % 3 ^ (n + 1)) * (2 * ((3 ^ (n + 1) + 1) / 2))) % 3 ^ (n + 1) =
        (t n * (2 * ((3 ^ (n + 1) + 1) / 2))) % 3 ^ (n + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (t (n + 1) % 3 ^ (n + 1)) 2,
        Nat.mul_mod (2 * (t (n + 1) % 3 ^ (n + 1))),
        h1, ← Nat.mul_mod, Nat.mul_comm 2 (t n), Nat.mul_assoc]
    have hL2 : ((t (n + 1) % 3 ^ (n + 1)) * (2 * ((3 ^ (n + 1) + 1) / 2))) % 3 ^ (n + 1) =
        t (n + 1) % 3 ^ (n + 1) := by
      rw [Nat.mul_mod, two_mul_half_pow3 (n + 1), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one]
    have hR2 : (t n * (2 * ((3 ^ (n + 1) + 1) / 2))) % 3 ^ (n + 1) = t n := by
      rw [Nat.mul_mod, two_mul_half_pow3 (n + 1), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one]
    rw [hL2, hR2] at h2
    exact h2
  let h : Elem dih3Sys :=
    { val := fun n => dihMk (3 ^ (n + 1)) 0 (t n) (by decide) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      compat := fun n => by
        apply Fin.ext
        dsimp only [dih3Sys, dihMk]
        have hM : 0 < 3 ^ (n + 2) := Nat.pow_pos (by decide)
        have htm : t (n + 1) < 3 ^ (n + 2) := Nat.mod_lt _ hM
        rw [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt htm, Nat.mod_eq_of_lt htm,
          Nat.zero_mul, Nat.zero_add, Nat.zero_add, ht_compat n] }
  refine ⟨h, elem_ext dih3Sys _ _ (fun n => ?_)⟩
  apply Fin.ext
  have hN : 0 < 3 ^ (n + 1) := Nat.pow_pos (by decide)
  have htn : t n < 3 ^ (n + 1) := Nat.mod_lt _ hN
  have hdivN : ∀ s u : Nat, u < 3 ^ (n + 1) → (s * 3 ^ (n + 1) + u) / 3 ^ (n + 1) = s :=
    fun s u hu => by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hu, Nat.add_zero]
  have hmodN : ∀ s u : Nat, u < 3 ^ (n + 1) → (s * 3 ^ (n + 1) + u) % 3 ^ (n + 1) = u :=
    fun s u hu => by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  dsimp only [elemConj, elemMul, elemInv, dih3Sys, dihGrp, dih3Flip, h, dihMk, dihMulCoord]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.add_zero]
  rw [Nat.div_eq_of_lt htn, Nat.mod_eq_of_lt htn, Nat.div_self hN, Nat.mod_self]
  simp only [Nat.zero_add, Nat.add_zero, ↓reduceIte, Nat.mod_eq_of_lt htn]
  have h1mod2 : 1 % 2 = 1 := by decide
  rw [h1mod2, hdivN 1 (t n) htn, hmodN 1 (t n) htn,
    Nat.zero_mul, Nat.zero_add,
    Nat.div_eq_of_lt (Nat.mod_lt _ hN), Nat.mod_eq_of_lt (Nat.mod_lt _ hN)]
  have h10 : ((1 = 0) ↔ False) := by decide
  simp only [Nat.add_zero, h1mod2, h10, ↓reduceIte, Nat.mod_mod]
  have hneg : (3 ^ (n + 1) - (3 ^ (n + 1) - t n) % 3 ^ (n + 1)) % 3 ^ (n + 1) = t n := by
    by_cases ht0 : t n = 0
    · rw [ht0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    · have hlt : 3 ^ (n + 1) - t n < 3 ^ (n + 1) := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsub : 3 ^ (n + 1) - (3 ^ (n + 1) - t n) = t n := by omega
      rw [hsub, Nat.mod_eq_of_lt htn]
  have hsum : (t n + (3 ^ (n + 1) - (3 ^ (n + 1) - t n) % 3 ^ (n + 1))) % 3 ^ (n + 1) =
      (x.val n).val % 3 ^ (n + 1) := by
    rw [Nat.add_mod, hneg, Nat.mod_eq_of_lt htn]
    have h2 : t n + t n = 2 * t n := by omega
    rw [h2, htwo_t n]
  rw [hsum, Nat.one_mul]
  have hxn_div : (x.val n).val / 3 ^ (n + 1) = 1 := by
    rw [dih3_div_eq_zero x n, hs0]
  have hdm := Nat.div_add_mod (x.val n).val (3 ^ (n + 1))
  rw [hxn_div, Nat.mul_one] at hdm
  exact hdm

private theorem dih3_conj_rot_cases (N : Nat) (hN : 0 < N) (h g : Fin (2 * N))
    (hg : g.val / N = 0) :
    ((dihGrp N hN).conj h g).val < N ∧
    (((dihGrp N hN).conj h g).val = g.val ∨
     ((dihGrp N hN).conj h g).val = (N - g.val) % N) := by
  have hdivN : ∀ s u : Nat, u < N → (s * N + u) / N = s := fun s u hu => by
    rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hu, Nat.add_zero]
  have hmodN : ∀ s u : Nat, u < N → (s * N + u) % N = u := fun s u hu => by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  have hg_lt : g.val < N := by
    have hdm := Nat.div_add_mod g.val N
    rw [hg, Nat.mul_zero, Nat.zero_add] at hdm
    rw [← hdm]
    exact Nat.mod_lt g.val hN
  have hg_mod : g.val % N = g.val := Nat.mod_eq_of_lt hg_lt
  have hh_lt : h.val / N < 2 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h.isLt (Nat.mul_comm 2 N))
  have hhm : h.val % N < N := Nat.mod_lt _ hN
  dsimp only [FinGrp.conj, dihGrp, dihMk, dihMulCoord]
  have hL : (if h.val / N = 0 then (h.val % N + g.val % N) % N
      else (h.val % N + (N - g.val % N % N)) % N) < N := by
    split <;> exact Nat.mod_lt _ hN
  have hR : (if h.val / N = 0 then (N - h.val % N) % N else h.val % N) < N := by
    split <;> exact Nat.mod_lt _ hN
  rw [hdivN _ _ hL, hmodN _ _ hL, hdivN _ _ hR, hmodN _ _ hR, hg, hg_mod]
  by_cases hs : h.val / N = 0
  · simp only [hs, Nat.add_zero, Nat.zero_add, Nat.zero_mod, ↓reduceIte, Nat.zero_mul]
    have hval : ((h.val % N + g.val) % N + (N - h.val % N) % N) % N = g.val := by
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc, Nat.add_comm g.val (N - h.val % N),
        ← Nat.add_assoc]
      have hadd : h.val % N + (N - h.val % N) = N := by omega
      rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hg_lt]
    rw [hval]
    exact ⟨hg_lt, Or.inl rfl⟩
  · have hs1 : h.val / N = 1 := by
      generalize h.val / N = s at hs hh_lt ⊢
      omega
    have h10 : ((1 = 0) ↔ False) := by decide
    have h1mod2 : (1 + 0) % 2 = 1 := by decide
    have h11 : (1 + 1) % 2 = 0 := by decide
    simp only [hs1, h1mod2, h10, h11, hg_mod, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.mod_mod]
    have hval : ((h.val % N + (N - g.val)) % N + (N - h.val % N)) % N = (N - g.val) % N := by
      rw [Nat.mod_add_mod, Nat.add_assoc,
        Nat.add_comm (N - g.val) (N - h.val % N), ← Nat.add_assoc]
      have hadd : h.val % N + (N - h.val % N) = N := by omega
      rw [hadd, Nat.add_mod_left]
    rw [hval]
    exact ⟨Nat.mod_lt _ hN, Or.inr rfl⟩

private theorem dih3Sys_not_covered : ¬ CoveredByCountableConj dih3Sys := by
  intro ⟨g, hcov⟩
  -- Recursively construct a rotation element `x` avoiding `g n` and `inv (g n)` at level `n + 1`
  have hstep : ∀ (n : Nat) (x : Nat), x < 3 ^ (n + 1) →
      ∃ y : Nat, y < 3 ^ (n + 2) ∧ y % 3 ^ (n + 1) = x ∧
        y ≠ (g n).val (n + 1) ∧ y ≠ (3 ^ (n + 2) - ((g n).val (n + 1)).val) % 3 ^ (n + 2) := by
    intro n x hx
    have hMN : 3 ^ (n + 2) = 3 ^ (n + 1) * 3 := Nat.pow_succ 3 (n + 1)
    have hNpos : 0 < 3 ^ (n + 1) := Nat.pow_pos (by decide)
    let a := ((g n).val (n + 1)).val
    let b := (3 ^ (n + 2) - a) % 3 ^ (n + 2)
    have hy0_lt : x < 3 ^ (n + 2) := by omega
    have hy1_lt : x + 3 ^ (n + 1) < 3 ^ (n + 2) := by omega
    have hy2_lt : x + 2 * 3 ^ (n + 1) < 3 ^ (n + 2) := by omega
    have hy0_mod : x % 3 ^ (n + 1) = x := Nat.mod_eq_of_lt hx
    have hy1_mod : (x + 3 ^ (n + 1)) % 3 ^ (n + 1) = x := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have hy2_mod : (x + 2 * 3 ^ (n + 1)) % 3 ^ (n + 1) = x := by
      have hcomm : x + 2 * 3 ^ (n + 1) = 3 ^ (n + 1) * 2 + x := by omega
      rw [hcomm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    by_cases h0 : x ≠ a ∧ x ≠ b
    · exact ⟨x, hy0_lt, hy0_mod, h0.1, h0.2⟩
    · by_cases h1 : x + 3 ^ (n + 1) ≠ a ∧ x + 3 ^ (n + 1) ≠ b
      · exact ⟨x + 3 ^ (n + 1), hy1_lt, hy1_mod, h1.1, h1.2⟩
      · have h2 : x + 2 * 3 ^ (n + 1) ≠ a ∧ x + 2 * 3 ^ (n + 1) ≠ b := by omega
        exact ⟨x + 2 * 3 ^ (n + 1), hy2_lt, hy2_mod, h2.1, h2.2⟩
  let build : (n : Nat) → { x : Nat // x < 3 ^ (n + 1) } :=
    Nat.rec ⟨0, by decide⟩ (fun n prev =>
      let ex := hstep n prev.1 prev.2
      ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩)
  let x : Elem dih3Sys :=
    { val := fun n => dihMk (3 ^ (n + 1)) 0 (build n).1 (by decide) (build n).2
      compat := fun n => by
        apply Fin.ext
        dsimp only [dih3Sys, dihMk]
        have hb := (build (n + 1)).2
        rw [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb,
          Nat.zero_mul, Nat.zero_add, Nat.zero_add]
        exact (Classical.choose_spec (hstep n (build n).1 (build n).2)).2.1 }
  obtain ⟨n, h, hh⟩ := hcov x
  have hval := congrArg (fun e => e.val (n + 1)) hh
  -- Show `(g n).val (n + 1)` must have sign 0 because its conjugate `x.val (n + 1)` has sign 0
  have hg_sign : ((g n).val (n + 1)).val / 3 ^ (n + 2) = 0 := by
    have hM : 0 < 3 ^ (n + 2) := Nat.pow_pos (by decide)
    have hdivM : ∀ s u : Nat, u < 3 ^ (n + 2) → (s * 3 ^ (n + 2) + u) / 3 ^ (n + 2) = s :=
      fun s u hu => by
        rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hu, Nat.add_zero]
    have hmodM : ∀ s u : Nat, u < 3 ^ (n + 2) → (s * 3 ^ (n + 2) + u) % 3 ^ (n + 2) = u :=
      fun s u hu => by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
    have hx_div : (x.val (n + 1)).val / 3 ^ (n + 2) = 0 := by
      dsimp only [x, dihMk]
      rw [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt (build (n + 1)).2]
    have h1 := congrArg (fun z : Fin (2 * 3 ^ (n + 2)) => z.val / 3 ^ (n + 2)) hval
    rw [hx_div] at h1
    dsimp only [elemConj, elemMul, elemInv, dih3Sys, dihGrp, dihMk, dihMulCoord] at h1
    have hL : (if (h.val (n + 1)).val / 3 ^ (n + 2) = 0
        then ((h.val (n + 1)).val % 3 ^ (n + 2) + ((g n).val (n + 1)).val % 3 ^ (n + 2)) % 3 ^ (n + 2)
        else ((h.val (n + 1)).val % 3 ^ (n + 2) +
          (3 ^ (n + 2) - ((g n).val (n + 1)).val % 3 ^ (n + 2) % 3 ^ (n + 2))) % 3 ^ (n + 2)) < 3 ^ (n + 2) := by
      split <;> exact Nat.mod_lt _ hM
    have hR : (if (h.val (n + 1)).val / 3 ^ (n + 2) = 0
        then (3 ^ (n + 2) - (h.val (n + 1)).val % 3 ^ (n + 2)) % 3 ^ (n + 2)
        else (h.val (n + 1)).val % 3 ^ (n + 2)) < 3 ^ (n + 2) := by
      split <;> exact Nat.mod_lt _ hM
    have hL2 : (if ((h.val (n + 1)).val / 3 ^ (n + 2) + ((g n).val (n + 1)).val / 3 ^ (n + 2)) % 2 = 0
        then ((if (h.val (n + 1)).val / 3 ^ (n + 2) = 0
              then ((h.val (n + 1)).val % 3 ^ (n + 2) + ((g n).val (n + 1)).val % 3 ^ (n + 2)) % 3 ^ (n + 2)
              else ((h.val (n + 1)).val % 3 ^ (n + 2) +
                (3 ^ (n + 2) - ((g n).val (n + 1)).val % 3 ^ (n + 2) % 3 ^ (n + 2))) % 3 ^ (n + 2)) +
            (if (h.val (n + 1)).val / 3 ^ (n + 2) = 0
              then (3 ^ (n + 2) - (h.val (n + 1)).val % 3 ^ (n + 2)) % 3 ^ (n + 2)
              else (h.val (n + 1)).val % 3 ^ (n + 2))) % 3 ^ (n + 2)
        else ((if (h.val (n + 1)).val / 3 ^ (n + 2) = 0
              then ((h.val (n + 1)).val % 3 ^ (n + 2) + ((g n).val (n + 1)).val % 3 ^ (n + 2)) % 3 ^ (n + 2)
              else ((h.val (n + 1)).val % 3 ^ (n + 2) +
                (3 ^ (n + 2) - ((g n).val (n + 1)).val % 3 ^ (n + 2) % 3 ^ (n + 2))) % 3 ^ (n + 2)) +
            (3 ^ (n + 2) - (if (h.val (n + 1)).val / 3 ^ (n + 2) = 0
              then (3 ^ (n + 2) - (h.val (n + 1)).val % 3 ^ (n + 2)) % 3 ^ (n + 2)
              else (h.val (n + 1)).val % 3 ^ (n + 2)) % 3 ^ (n + 2))) % 3 ^ (n + 2)) < 3 ^ (n + 2) := by
      split <;> exact Nat.mod_lt _ hM
    rw [hdivM _ _ hL, hmodM _ _ hL, hdivM _ _ hR, hmodM _ _ hR, hdivM _ _ hL2] at h1
    change (((h.val (n + 1)).val / 3 ^ (n + 2) + ((g n).val (n + 1)).val / 3 ^ (n + 2)) % 2 +
      (h.val (n + 1)).val / 3 ^ (n + 2)) % 2 = 0 at h1
    have hg_lt : ((g n).val (n + 1)).val / 3 ^ (n + 2) < 2 := by
      apply Nat.div_lt_of_lt_mul
      have hlt : ((g n).val (n + 1)).val < 2 * 3 ^ (n + 2) := ((g n).val (n + 1)).isLt
      exact Nat.lt_of_lt_of_eq hlt (Nat.mul_comm 2 (3 ^ (n + 2)))
    generalize ((g n).val (n + 1)).val / 3 ^ (n + 2) = sg at h1 hg_lt ⊢
    generalize (h.val (n + 1)).val / 3 ^ (n + 2) = sh at h1
    omega
  have hcases := dih3_conj_rot_cases (3 ^ (n + 2)) (Nat.pow_pos (by decide))
    (h.val (n + 1)) ((g n).val (n + 1)) hg_sign
  have hval_eq : ((dihGrp (3 ^ (n + 2)) (Nat.pow_pos (by decide))).conj
      (h.val (n + 1)) ((g n).val (n + 1))).val = (build (n + 1)).1 := by
    have h1 : ((dihGrp (3 ^ (n + 2)) (Nat.pow_pos (by decide))).conj
        (h.val (n + 1)) ((g n).val (n + 1))).val = (x.val (n + 1)).val := congrArg Fin.val hval
    simpa only [x, dihMk, Nat.zero_mul, Nat.zero_add] using h1
  rw [hval_eq] at hcases
  have hprop := (Classical.choose_spec (hstep n (build n).1 (build n).2)).2.2
  rcases hcases.2 with heq | heq
  · exact hprop.1 heq
  · exact hprop.2 heq

/-! ## Section 6: Pillar 4 (Infinite Direct Products) & Pillar 5 (`ℤ_2` Density vs. Coverage) -/

private theorem pairFst_pairMk (G H : FinGrp) (q : Fin G.card) (r : Fin H.card) :
    pairFst G H (pairMk G H q r) = q := by
  apply Fin.ext; dsimp only [pairFst, pairMk]
  rw [Nat.mul_comm, Nat.mul_add_div H.card_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]

private theorem pairSnd_pairMk (G H : FinGrp) (q : Fin G.card) (r : Fin H.card) :
    pairSnd G H (pairMk G H q r) = r := by
  apply Fin.ext; dsimp only [pairSnd, pairMk]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

private theorem pairSnd_conj (G H : FinGrp) (u v : Fin (pairFinGrp G H).card) :
    pairSnd G H ((pairFinGrp G H).conj u v) = H.conj (pairSnd G H u) (pairSnd G H v) := by
  dsimp only [FinGrp.conj, pairFinGrp]
  rw [pairSnd_pairMk, pairSnd_pairMk, pairSnd_pairMk]

private theorem prodSys_not_covered (F : Nat → FinGrp) (hF : ∀ k, 2 ≤ (F k).card) :
    ¬ CoveredByCountableConj (prodSys F) := by
  intro ⟨g, hcov⟩
  -- Pick a non-identity element in each `F k`
  let nonOne : ∀ k, { b : Fin (F k).card // b ≠ (F k).one } := fun k =>
    if h0 : (⟨0, (F k).card_pos⟩ : Fin (F k).card) = (F k).one then
      ⟨⟨1, hF k⟩, fun h1 => by
        have : (0 : Nat) = 1 := congrArg Fin.val (h0.trans h1.symm)
        omega⟩
    else ⟨⟨0, (F k).card_pos⟩, h0⟩
  -- Diagonal coordinate `c k`: avoid `(g k)` at factor `F k`
  let c : ∀ k, Fin (F k).card := fun k =>
    if pairSnd (prodFinGrp F k) (F k) ((g k).val (k + 1)) = (F k).one then (nonOne k).1
    else (F k).one
  let build : (n : Nat) → Fin (prodFinGrp F n).card :=
    Nat.rec (prodFinGrp F 0).one (fun n prev => pairMk (prodFinGrp F n) (F n) prev (c n))
  let x : Elem (prodSys F) :=
    { val := build
      compat := fun n => pairFst_pairMk (prodFinGrp F n) (F n) (build n) (c n) }
  obtain ⟨k, h, hh⟩ := hcov x
  have hval : pairSnd (prodFinGrp F k) (F k)
      ((pairFinGrp (prodFinGrp F k) (F k)).conj (h.val (k + 1)) ((g k).val (k + 1))) =
    pairSnd (prodFinGrp F k) (F k) (pairMk (prodFinGrp F k) (F k) (build k) (c k)) :=
    congrArg (fun e => pairSnd (prodFinGrp F k) (F k) (e.val (k + 1))) hh
  rw [pairSnd_conj (prodFinGrp F k) (F k) (h.val (k + 1)) ((g k).val (k + 1)), pairSnd_pairMk] at hval
  by_cases hg1 : pairSnd (prodFinGrp F k) (F k) ((g k).val (k + 1)) = (F k).one
  · simp only [c, hg1, ↓reduceIte] at hval
    rw [finGrp_conj_one_right] at hval
    exact (nonOne k).2 hval.symm
  · simp only [c, hg1, ↓reduceIte] at hval
    have h2 := (finGrp_conj_eq_iff (F k) _ _ (F k).one).mp hval
    rw [finGrp_conj_one_right] at h2
    exact hg1 h2.symm

private theorem z2Sys_isInfinite : IsInfiniteSys z2Sys := by
  intro n
  refine ⟨n + 1, ?_⟩
  dsimp only [z2Sys, cyclicGrp]
  rw [Nat.pow_succ]
  have hpos : 0 < 2 ^ (n + 1) := Nat.pow_pos (by decide)
  omega

private theorem z2Sys_isAbelian : IsAbelianSys z2Sys := by
  intro n a b
  apply Fin.ext
  dsimp only [z2Sys, cyclicGrp]
  rw [Nat.add_comm]

private theorem z2Sys_dense : ConjUnionDense z2Sys natToZ2 := by
  intro m x
  refine ⟨(x.val m).val, natToZ2 (x.val m).val, ⟨elemOne z2Sys, ?_⟩, ?_⟩
  · apply elem_ext z2Sys
    intro n
    exact finGrp_conj_one_left (z2Sys.grp n) _
  · apply Fin.ext
    dsimp only [natToZ2]
    exact Nat.mod_eq_of_lt (x.val m).isLt

end OMA.P_mo_444915

open OMA.P_mo_444915

theorem OMA.solution : type_of% @OMA.S_mo_444915.main := by
  refine ⟨⟨open_conj_rigidity, torsionFree_infinite_not_covered⟩,
    surj_abelian_quotient_not_covered,
    ⟨dih3Flip_has_open_conj, dih3Sys_not_covered⟩,
    prodSys_not_covered,
    ⟨z2Sys_dense, ?_, ?_⟩⟩
  · intro hall
    exact abelian_infinite_not_covered z2Sys z2Sys_isInfinite z2Sys_isAbelian ⟨natToZ2, hall⟩
  · exact abelian_infinite_not_covered z2Sys z2Sys_isInfinite z2Sys_isAbelian
