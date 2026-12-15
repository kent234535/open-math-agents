import OMAStatements.S_mo_279537

namespace OMA.S_mo_279537

private theorem field_zero_ne_one {k : Type} [Field k] : (0 : k) ≠ 1 := by
  intro h01
  rcases Nontrivial.exists_pair_ne (α := k) with ⟨x, y, hxy⟩
  apply hxy
  calc x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [← h01]
    _ = 0 := mul_zero x
    _ = y * 0 := (mul_zero y).symm
    _ = y * 1 := by rw [h01]
    _ = y := mul_one y

private theorem field_inv_mul_cancel {k : Type} [Field k] {a : k} (ha : a ≠ 0) :
    a⁻¹ * a = 1 := by
  rw [mul_comm]
  exact Field.mul_inv_cancel a ha

/-! ### Section 1: `finSum` and `NakElem` Algebra Laws -/

private theorem finSum_zero {α : Type} [Add α] [Zero α] {m : Nat}
    (hadd : ∀ x : α, 0 + x = x) :
    finSum (fun _ : Fin m => (0 : α)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => dsimp only [finSum]; rw [ih, hadd]

private theorem finSum_congr {α : Type} [Add α] [Zero α] {m : Nat}
    {f g : Fin m → α} (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [finSum]
      rw [h 0, ih (fun i => h i.succ)]

private theorem finSum_add {k : Type} [Field k] {m : Nat} (f g : Fin m → k) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction m with
  | zero => dsimp only [finSum]; rw [add_zero]
  | succ m ih =>
      dsimp only [finSum]
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      rw [add_assoc, ← add_assoc (g 0), add_comm (g 0), add_assoc, ← add_assoc]

private theorem finSum_mul_left {k : Type} [Field k] {m : Nat} (r : k) (f : Fin m → k) :
    r * finSum f = finSum (fun i => r * f i) := by
  induction m with
  | zero => dsimp only [finSum]; rw [mul_zero]
  | succ m ih =>
      dsimp only [finSum]
      rw [mul_add, ih (fun i => f i.succ)]

private theorem finSum_mul_right {k : Type} [Field k] {m : Nat} (f : Fin m → k) (r : k) :
    finSum f * r = finSum (fun i => f i * r) := by
  induction m with
  | zero => dsimp only [finSum]; rw [zero_mul]
  | succ m ih =>
      dsimp only [finSum]
      rw [add_mul, ih (fun i => f i.succ)]

private theorem finSum_swap {k : Type} [Field k] {m p : Nat} (f : Fin m → Fin p → k) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
      dsimp only [finSum]
      symm
      exact finSum_zero (fun x => zero_add x)
  | succ m ih =>
      dsimp only [finSum]
      rw [ih (fun i j => f i.succ j), ← finSum_add]

private theorem finSum_single {k : Type} [Field k] {m : Nat} (j : Fin m) (f : Fin m → k)
    (h : ∀ i : Fin m, i ≠ j → f i = 0) : finSum f = f j := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
      dsimp only [finSum]
      cases j using Fin.cases with
      | zero =>
          have hz : finSum (fun i : Fin m => f i.succ) = 0 := by
            rw [finSum_congr (fun i => h i.succ (Fin.succ_ne_zero i))]
            exact finSum_zero (fun x => zero_add x)
          rw [hz, add_zero]
      | succ j =>
          rw [h 0 (Fin.succ_ne_zero j).symm, zero_add]
          exact ih j (fun i => f i.succ) (fun i hi => h i.succ (fun heq => hi (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))))

private theorem isPath_refl {n : Nat} (κ : Kupisch n) (i : Fin n) : IsPath κ i i := by
  have ha := κ.admissible i
  by_cases h : i.val + 1 < n
  · rw [if_pos h] at ha; exact ⟨Nat.le_refl _, by omega⟩
  · rw [if_neg h] at ha; exact ⟨Nat.le_refl _, by omega⟩

private theorem nakAdd_zero {k : Type} [Field k] {n : Nat} {κ : Kupisch n} (x : NakElem k κ) :
    nakAdd x nakZero = x := by
  funext i j h; dsimp only [nakAdd, nakZero]; rw [add_zero]

private theorem nakMul_one {k : Type} [Field k] {n : Nat} {κ : Kupisch n} (x : NakElem k κ) :
    nakMul x nakOne = x := by
  funext i l hil
  dsimp only [nakMul, nakOne]
  rw [finSum_single l]
  · rw [dif_pos hil, dif_pos (isPath_refl κ l), if_pos rfl, mul_one]
  · intro j hjl
    by_cases h1 : IsPath κ i j
    · rw [dif_pos h1]
      by_cases h2 : IsPath κ j l
      · rw [dif_pos h2, if_neg hjl, mul_zero]
      · rw [dif_neg h2]
    · rw [dif_neg h1]

private theorem one_nakMul {k : Type} [Field k] {n : Nat} {κ : Kupisch n} (x : NakElem k κ) :
    nakMul nakOne x = x := by
  funext i l hil
  dsimp only [nakMul, nakOne]
  rw [finSum_single i]
  · rw [dif_pos (isPath_refl κ i), dif_pos hil, if_pos rfl, one_mul]
  · intro j hji
    by_cases h1 : IsPath κ i j
    · rw [dif_pos h1]
      by_cases h2 : IsPath κ j l
      · rw [dif_pos h2, if_neg hji.symm, zero_mul]
      · rw [dif_neg h2]
    · rw [dif_neg h1]

private theorem kupisch_mono {n : Nat} (κ : Kupisch n) {p q : Fin n} (hpq : p.val ≤ q.val) :
    p.val + κ.c p ≤ q.val + κ.c q := by
  have hstep : ∀ (d : Nat) (h : p.val + d < n),
      p.val + κ.c p ≤ (p.val + d) + κ.c ⟨p.val + d, h⟩ := by
    intro d
    induction d with
    | zero =>
        intro h
        have hf : (⟨p.val + 0, h⟩ : Fin n) = p := Fin.ext (Nat.add_zero p.val)
        rw [hf, Nat.add_zero]; exact Nat.le_refl _
    | succ d ih =>
        intro h
        have h0 : p.val + d < n := by omega
        have hst := κ.step ⟨p.val + d, h0⟩ h
        have hprev := ih h0
        have hf : (⟨(⟨p.val + d, h0⟩ : Fin n).val + 1, h⟩ : Fin n) = ⟨p.val + (d + 1), h⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hf] at hst; omega
  have hlt : p.val + (q.val - p.val) < n := by omega
  have hle := hstep (q.val - p.val) hlt
  have hfin : (⟨p.val + (q.val - p.val), hlt⟩ : Fin n) = q :=
    Fin.ext (by dsimp only; omega)
  rw [hfin] at hle; omega

private theorem nakMul_assoc {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    (x y z : NakElem k κ) :
    nakMul (nakMul x y) z = nakMul x (nakMul y z) := by
  funext i l hil
  dsimp only [nakMul]
  have hL : finSum (fun m : Fin n =>
      if h1 : IsPath κ i m then
        if h2 : IsPath κ m l then
          finSum (fun j : Fin n =>
            if h3 : IsPath κ i j then
              if h4 : IsPath κ j m then x i j h3 * y j m h4 else 0
            else 0) * z m l h2
        else 0
      else 0) =
      finSum (fun m : Fin n => finSum (fun j : Fin n =>
        if h1 : IsPath κ i j then
          if h2 : IsPath κ j m then
            if h3 : IsPath κ m l then (x i j h1 * y j m h2) * z m l h3 else 0
          else 0
        else 0)) := by
    apply finSum_congr; intro m
    by_cases him : IsPath κ i m
    · rw [dif_pos him]
      by_cases hml : IsPath κ m l
      · rw [dif_pos hml, finSum_mul_right]
        apply finSum_congr; intro j
        by_cases hij : IsPath κ i j
        · rw [dif_pos hij, dif_pos hij]
          by_cases hjm : IsPath κ j m
          · rw [dif_pos hjm, dif_pos hjm, dif_pos hml]
          · rw [dif_neg hjm, dif_neg hjm, zero_mul]
        · rw [dif_neg hij, dif_neg hij, zero_mul]
      · rw [dif_neg hml]
        symm
        rw [finSum_congr (fun j => by
          by_cases hij : IsPath κ i j
          · rw [dif_pos hij]
            by_cases hjm : IsPath κ j m
            · rw [dif_pos hjm, dif_neg hml]
            · rw [dif_neg hjm]
          · rw [dif_neg hij])]
        exact finSum_zero (fun a => zero_add a)
    · rw [dif_neg him]
      symm
      rw [finSum_congr (fun j => by
        by_cases hij : IsPath κ i j
        · rw [dif_pos hij]
          by_cases hjm : IsPath κ j m
          · rw [dif_pos hjm]
            by_cases hml : IsPath κ m l
            · exfalso; exact him ⟨Nat.le_trans hij.1 hjm.1, by have := hil.2; have := hml.1; omega⟩
            · rw [dif_neg hml]
          · rw [dif_neg hjm]
        · rw [dif_neg hij])]
      exact finSum_zero (fun a => zero_add a)
  have hR : finSum (fun j : Fin n =>
      if h1 : IsPath κ i j then
        if h2 : IsPath κ j l then
          x i j h1 * finSum (fun m : Fin n =>
            if h3 : IsPath κ j m then
              if h4 : IsPath κ m l then y j m h3 * z m l h4 else 0
            else 0)
        else 0
      else 0) =
      finSum (fun j : Fin n => finSum (fun m : Fin n =>
        if h1 : IsPath κ i j then
          if h2 : IsPath κ j m then
            if h3 : IsPath κ m l then x i j h1 * (y j m h2 * z m l h3) else 0
          else 0
        else 0)) := by
    apply finSum_congr; intro j
    by_cases hij : IsPath κ i j
    · rw [dif_pos hij]
      by_cases hjl : IsPath κ j l
      · rw [dif_pos hjl, finSum_mul_left]
        apply finSum_congr; intro m
        rw [dif_pos hij]
        by_cases hjm : IsPath κ j m
        · rw [dif_pos hjm, dif_pos hjm]
          by_cases hml : IsPath κ m l
          · rw [dif_pos hml, dif_pos hml]
          · rw [dif_neg hml, dif_neg hml, mul_zero]
        · rw [dif_neg hjm, dif_neg hjm, mul_zero]
      · rw [dif_neg hjl]
        symm
        have hzero_m : ∀ m : Fin n,
            (if h1 : IsPath κ i j then
              if h2 : IsPath κ j m then
                if h3 : IsPath κ m l then x i j h1 * (y j m h2 * z m l h3) else 0
              else 0
            else 0) = 0 := by
          intro m
          rw [dif_pos hij]
          by_cases hjm : IsPath κ j m
          · rw [dif_pos hjm]
            by_cases hml : IsPath κ m l
            · exfalso
              have hmono := kupisch_mono κ hij.1
              exact hjl ⟨Nat.le_trans hjm.1 hml.1, by have := hil.2; omega⟩
            · rw [dif_neg hml]
          · rw [dif_neg hjm]
        rw [finSum_congr hzero_m]
        exact finSum_zero (fun a => zero_add a)
    · rw [dif_neg hij]
      symm
      rw [finSum_congr (fun m => by rw [dif_neg hij])]
      exact finSum_zero (fun a => zero_add a)
  rw [hL, hR, finSum_swap]
  apply finSum_congr; intro j
  apply finSum_congr; intro m
  by_cases h1 : IsPath κ i j
  · rw [dif_pos h1, dif_pos h1]
    by_cases h2 : IsPath κ j m
    · rw [dif_pos h2, dif_pos h2]
      by_cases h3 : IsPath κ m l
      · rw [dif_pos h3, dif_pos h3, mul_assoc]
      · rw [dif_neg h3, dif_neg h3]
    · rw [dif_neg h2, dif_neg h2]
  · rw [dif_neg h1, dif_neg h1]

/-! ### Section 2: `IntervalHom` Classification and `mkEndAlgIso` -/

private def HasHom {n : Nat} {κ : Kupisch n} (I J : Interval κ) : Prop :=
  J.a.val ≤ I.a.val ∧ I.a.val ≤ J.b.val ∧ J.b.val ≤ I.b.val

private instance instDecidableHasHom {n : Nat} {κ : Kupisch n} (I J : Interval κ) :
    Decidable (HasHom I J) := by
  unfold HasHom; infer_instance

private theorem IntervalHom.ext {k : Type} [Zero k] [One k] [Mul k] {n : Nat} {κ : Kupisch n}
    {I J : Interval κ} {f g : IntervalHom k I J} (h : ∀ v, f.val v = g.val v) : f = g := by
  cases f; cases g; congr; funext v; exact h v

private theorem intervalHom_const_on_overlap {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    {I J : Interval κ} (f : IntervalHom k I J) (h : HasHom I J)
    (v : Fin n) (hv1 : I.a.val ≤ v.val) (hv2 : v.val ≤ J.b.val) :
    f.val v = f.val I.a := by
  have hstep : ∀ (d : Nat) (hd : I.a.val + d ≤ J.b.val),
      f.val ⟨I.a.val + d, Nat.lt_of_le_of_lt hd J.b.isLt⟩ = f.val I.a := by
    intro d
    induction d with
    | zero =>
        intro hd
        have : (⟨I.a.val + 0, Nat.lt_of_le_of_lt hd J.b.isLt⟩ : Fin n) = I.a :=
          Fin.ext (Nat.add_zero _)
        rw [this]
    | succ d ih =>
        intro hd
        have hd0 : I.a.val + d ≤ J.b.val := by omega
        have hlt : I.a.val + d + 1 < n := Nat.lt_of_le_of_lt hd J.b.isLt
        let u : Fin n := ⟨I.a.val + d, by omega⟩
        have hc := f.comm_arrow u hlt
        unfold arrowScalar at hc
        have hI : I.a.val ≤ u.val ∧ u.val + 1 ≤ I.b.val := ⟨by dsimp only [u]; omega, by dsimp only [u]; have := h.2.2; omega⟩
        have hJ : J.a.val ≤ u.val ∧ u.val + 1 ≤ J.b.val := ⟨by dsimp only [u]; have := h.1; omega, by dsimp only [u]; omega⟩
        rw [if_pos hI, if_pos hJ, mul_one, one_mul] at hc
        have hfin : (⟨u.val + 1, hlt⟩ : Fin n) = ⟨I.a.val + (d + 1), Nat.lt_of_le_of_lt hd J.b.isLt⟩ :=
          Fin.ext (by dsimp only [u]; omega)
        rw [hfin] at hc
        rw [hc]
        exact ih hd0
  have hd : I.a.val + (v.val - I.a.val) ≤ J.b.val := by omega
  have hfin : (⟨I.a.val + (v.val - I.a.val), Nat.lt_of_le_of_lt hd J.b.isLt⟩ : Fin n) = v :=
    Fin.ext (by dsimp only; omega)
  rw [← hfin]
  exact hstep (v.val - I.a.val) hd

private theorem intervalHom_zero_of_not_hasHom {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    {I J : Interval κ} (f : IntervalHom k I J) (hnot : ¬ HasHom I J) :
    f = homZero I J := by
  apply IntervalHom.ext; intro v
  dsimp only [homZero]
  by_cases hvI : I.a.val ≤ v.val ∧ v.val ≤ I.b.val
  · by_cases hvJ : J.a.val ≤ v.val ∧ v.val ≤ J.b.val
    · -- Overlap is nonempty, so J.a ≤ I.b and I.a ≤ J.b.
      -- Since ¬ HasHom I J, either I.a < J.a or I.b < J.b.
      by_cases h1 : I.a.val < J.a.val
      · -- Walk down from v to J.a using comm_arrow on [J.a, v], then J.a - 1 is in I but not in J!
        have hwalk : ∀ (d : Nat) (hd : J.a.val + d ≤ v.val),
            f.val ⟨J.a.val + d, by omega⟩ = 0 := by
          intro d
          induction d with
          | zero =>
              intro hd
              have hlt : J.a.val - 1 + 1 < n := by omega
              let u : Fin n := ⟨J.a.val - 1, by omega⟩
              have hc := f.comm_arrow u hlt
              unfold arrowScalar at hc
              have hI : I.a.val ≤ u.val ∧ u.val + 1 ≤ I.b.val := ⟨by dsimp only [u]; omega, by dsimp only [u]; omega⟩
              have hJ : ¬ (J.a.val ≤ u.val ∧ u.val + 1 ≤ J.b.val) := by dsimp only [u]; omega
              rw [if_pos hI, if_neg hJ, mul_one, zero_mul] at hc
              have hfin : (⟨u.val + 1, hlt⟩ : Fin n) = ⟨J.a.val + 0, by omega⟩ :=
                Fin.ext (by dsimp only [u]; omega)
              rw [← hfin]; exact hc
          | succ d ih =>
              intro hd
              have hlt : J.a.val + d + 1 < n := by omega
              let u : Fin n := ⟨J.a.val + d, by omega⟩
              have hc := f.comm_arrow u hlt
              unfold arrowScalar at hc
              have hI : I.a.val ≤ u.val ∧ u.val + 1 ≤ I.b.val := ⟨by dsimp only [u]; omega, by dsimp only [u]; omega⟩
              have hJ : J.a.val ≤ u.val ∧ u.val + 1 ≤ J.b.val := ⟨by dsimp only [u]; omega, by dsimp only [u]; omega⟩
              rw [if_pos hI, if_pos hJ, mul_one, one_mul] at hc
              have hfin : (⟨u.val + 1, hlt⟩ : Fin n) = ⟨J.a.val + (d + 1), by omega⟩ :=
                Fin.ext (by dsimp only [u]; omega)
              rw [← hfin, hc]
              exact ih (by omega)
        have hfin : (⟨J.a.val + (v.val - J.a.val), by omega⟩ : Fin n) = v :=
          Fin.ext (by dsimp only; omega)
        rw [← hfin]; exact hwalk (v.val - J.a.val) (by omega)
      · have h2 : I.b.val < J.b.val := by
          unfold HasHom at hnot; omega
        -- Walk up from v to I.b; at u = I.b, arrowScalar J = 1, arrowScalar I = 0!
        have hwalk : ∀ (d : Nat) (_ : d ≤ I.b.val) (_ : v.val ≤ I.b.val - d),
            f.val ⟨I.b.val - d, by have := I.b.isLt; omega⟩ = 0 := by
          intro d
          induction d with
          | zero =>
              intro _ _
              have hJb := J.b.isLt
              have hlt : I.b.val + 1 < n := by omega
              have hc := f.comm_arrow I.b hlt
              unfold arrowScalar at hc
              have hI : ¬ (I.a.val ≤ I.b.val ∧ I.b.val + 1 ≤ I.b.val) := by omega
              have hJ : J.a.val ≤ I.b.val ∧ I.b.val + 1 ≤ J.b.val := ⟨by omega, by omega⟩
              rw [if_neg hI, if_pos hJ, mul_zero, one_mul] at hc
              have hfin : (⟨I.b.val - 0, by have := I.b.isLt; omega⟩ : Fin n) = I.b := Fin.ext (Nat.sub_zero _)
              rw [hfin]; exact hc.symm
          | succ d ih =>
              intro hdb hd
              have hIb := I.b.isLt
              have hlt : I.b.val - (d + 1) + 1 < n := by omega
              let u : Fin n := ⟨I.b.val - (d + 1), by omega⟩
              have hc := f.comm_arrow u hlt
              unfold arrowScalar at hc
              have hI : I.a.val ≤ u.val ∧ u.val + 1 ≤ I.b.val := ⟨by dsimp only [u]; omega, by dsimp only [u]; omega⟩
              have hJ : J.a.val ≤ u.val ∧ u.val + 1 ≤ J.b.val := ⟨by dsimp only [u]; omega, by dsimp only [u]; omega⟩
              rw [if_pos hI, if_pos hJ, mul_one, one_mul] at hc
              have hfin : (⟨u.val + 1, hlt⟩ : Fin n) = ⟨I.b.val - d, by omega⟩ :=
                Fin.ext (by dsimp only [u]; omega)
              rw [hfin] at hc
              rw [← hc]
              exact ih (by omega) (by omega)
        have hfin : (⟨I.b.val - (I.b.val - v.val), by have := I.b.isLt; omega⟩ : Fin n) = v :=
          Fin.ext (by dsimp only; omega)
        rw [← hfin]; exact hwalk (I.b.val - v.val) (by omega) (by omega)
    · exact f.zero_outside_dst v hvJ
  · exact f.zero_outside_src v hvI

private def canonHom {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    (I J : Interval κ) (h : HasHom I J) : IntervalHom k I J :=
  { val := fun v => if I.a.val ≤ v.val ∧ v.val ≤ J.b.val then 1 else 0
    zero_outside_src := fun v hv => by
      rw [if_neg]; intro ⟨h1, h2⟩; exact hv ⟨h1, Nat.le_trans h2 h.2.2⟩
    zero_outside_dst := fun v hv => by
      rw [if_neg]; intro ⟨h1, h2⟩; exact hv ⟨Nat.le_trans h.1 h1, h2⟩
    comm_arrow := fun v hv => by
      unfold arrowScalar
      dsimp only
      by_cases h1 : I.a.val ≤ v.val ∧ v.val + 1 ≤ J.b.val
      · rw [if_pos ⟨by omega, h1.2⟩, if_pos ⟨h1.1, Nat.le_trans h1.2 h.2.2⟩,
            if_pos ⟨Nat.le_trans h.1 h1.1, h1.2⟩, if_pos ⟨h1.1, by omega⟩]
      · by_cases hL1 : I.a.val ≤ v.val + 1 ∧ v.val + 1 ≤ J.b.val
        · have hI : ¬ (I.a.val ≤ v.val ∧ v.val + 1 ≤ I.b.val) := by omega
          have hR2 : ¬ (I.a.val ≤ v.val ∧ v.val ≤ J.b.val) := by omega
          rw [if_pos hL1, if_neg hI, if_neg hR2, mul_zero, mul_zero]
        · rw [if_neg hL1, zero_mul]
          by_cases hR2 : I.a.val ≤ v.val ∧ v.val ≤ J.b.val
          · have hJ : ¬ (J.a.val ≤ v.val ∧ v.val + 1 ≤ J.b.val) := by omega
            rw [if_neg hJ, zero_mul]
          · rw [if_neg hR2, mul_zero] }

private theorem intervalHom_eq_smul_canonHom {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    {I J : Interval κ} (f : IntervalHom k I J) (h : HasHom I J) :
    f = homSmul (f.val I.a) (canonHom I J h) := by
  apply IntervalHom.ext; intro v
  dsimp only [homSmul, canonHom]
  by_cases hv : I.a.val ≤ v.val ∧ v.val ≤ J.b.val
  · rw [if_pos hv, mul_one]
    exact intervalHom_const_on_overlap f h v hv.1 hv.2
  · rw [if_neg hv, mul_zero]
    by_cases hv1 : I.a.val ≤ v.val
    · exact f.zero_outside_dst v (fun hJ => hv ⟨hv1, hJ.2⟩)
    · exact f.zero_outside_src v (fun hI => hv1 hI.1)

private theorem homFinSum_val {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    {I J : Interval κ} {m : Nat} (f : Fin m → IntervalHom k I J) (v : Fin n) :
    (homFinSum f).val v = finSum (fun i => (f i).val v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [homFinSum, homAdd, finSum]
      rw [ih (fun i => f i.succ)]

private theorem homComp_val_at_top {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    {I J K : Interval κ} (g : IntervalHom k J K) (f : IntervalHom k I J)
    (hIK : HasHom I K) (hIJ : HasHom I J) (hJK : HasHom J K) :
    (homComp g f).val I.a = g.val J.a * f.val I.a := by
  dsimp only [homComp]
  rw [intervalHom_const_on_overlap g hJK I.a hIJ.1 hIK.2.1]

private def mkEndAlgIso {k : Type} [Field k] {n : Nat}
    (κ₁ : Kupisch n) (T : Fin n → Interval κ₁) (κ₂ : Kupisch n)
    (hiff : ∀ i j : Fin n, HasHom (T j) (T i) ↔ IsPath κ₂ i j) :
    EndAlgIso k κ₁ T κ₂ :=
  { toFun := fun Φ i j _ => (Φ i j).val (T j).a
    invFun := fun x i j =>
      if h : IsPath κ₂ i j then
        homSmul (x i j h) (canonHom (T j) (T i) ((hiff i j).mpr h))
      else homZero (T j) (T i)
    left_inv := fun Φ => by
      funext i j
      by_cases h : IsPath κ₂ i j
      · rw [dif_pos h]
        exact (intervalHom_eq_smul_canonHom (Φ i j) ((hiff i j).mpr h)).symm
      · rw [dif_neg h]
        exact (intervalHom_zero_of_not_hasHom (Φ i j) (fun hh => h ((hiff i j).mp hh))).symm
    right_inv := fun x => by
      funext i j h
      dsimp only
      rw [dif_pos h]
      dsimp only [homSmul, canonHom]
      have hh := (hiff i j).mpr h
      rw [if_pos ⟨Nat.le_refl _, hh.2.1⟩, mul_one]
    map_add := fun Φ Ψ => by funext i j h; rfl
    map_smul := fun r Φ => by funext i j h; rfl
    map_mul := fun Φ Ψ => by
      funext i l hil
      dsimp only [endMul, nakMul]
      rw [homFinSum_val]
      apply finSum_congr; intro j
      by_cases h1 : IsPath κ₂ i j
      · rw [dif_pos h1]
        by_cases h2 : IsPath κ₂ j l
        · rw [dif_pos h2]
          exact homComp_val_at_top (Φ i j) (Ψ j l) ((hiff i l).mpr hil) ((hiff j l).mpr h2) ((hiff i j).mpr h1)
        · rw [dif_neg h2]
          have h0 := intervalHom_zero_of_not_hasHom (Ψ j l) (fun hh => h2 ((hiff j l).mp hh))
          rw [h0]; dsimp only [homComp, homZero]; rw [mul_zero]
      · rw [dif_neg h1]
        have h0 := intervalHom_zero_of_not_hasHom (Φ i j) (fun hh => h1 ((hiff i j).mp hh))
        rw [h0]; dsimp only [homComp, homZero]; rw [zero_mul]
    map_one := by
      funext i j hij
      dsimp only [endOne, nakOne]
      by_cases h : i = j
      · subst h; rw [dif_pos rfl, if_pos rfl]
        dsimp only [homId]
        rw [if_pos ⟨Nat.le_refl _, (T i).valid.1⟩]
      · rw [dif_neg h, if_neg h]; rfl }

/-! ### Section 3: Cochain & `ExtVanishes` Criteria -/

private theorem projInterval_hasHom_iff {n : Nat} (κ : Kupisch n) (p : Fin n) (J : Interval κ) :
    HasHom (projInterval κ p) J ↔ J.a.val ≤ p.val ∧ p.val ≤ J.b.val := by
  unfold HasHom projInterval
  dsimp only
  constructor
  · intro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  · intro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    have hmono := kupisch_mono κ h1
    have hJb := J.valid.2
    omega

private theorem projDiffHom_comp_val {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    {p q : Fin n} (hpq : IsPath κ p q) {J : Interval κ}
    (f : IntervalHom k (projInterval κ p) J) :
    (homComp f (projDiffHom k κ p q hpq)).val q = f.val q := by
  dsimp only [homComp, projDiffHom]
  rw [if_pos ⟨Nat.le_refl _, hpq.2⟩, mul_one]

private theorem cochainZeroAux_some_eq {k : Type} [Field k] {n : Nat} (κ : Kupisch n)
    (J : Interval κ) (o : Option (Fin n)) (p : Fin n) (ho : o = some p) :
    cochainZeroAux k κ J o = cast (by rw [ho]) (homZero (projInterval κ p) J) := by
  subst ho; rfl

private theorem cochainZeroAux_none_eq {k : Type} [Field k] {n : Nat} (κ : Kupisch n)
    (J : Interval κ) (o : Option (Fin n)) (ho : o = none) :
    cochainZeroAux k κ J o = cast (by rw [ho]) PUnit.unit := by
  subst ho; rfl

private theorem coboundaryAux_zero {k : Type} [Field k] {n : Nat} (κ : Kupisch n)
    (J : Interval κ) (s : Option (Interval κ)) :
    coboundaryAux k κ J s (cochainZeroAux k κ J (s.map Interval.a)) =
    cochainZeroAux k κ J ((match s with | none => none | some K => syzygy κ K).map Interval.a) := by
  cases s with
  | none => rfl
  | some K =>
      change coboundaryAux k κ J (some K) (homZero (projInterval κ K.a) J) =
        cochainZeroAux k κ J ((syzygy κ K).map Interval.a)
      dsimp only [coboundaryAux]
      by_cases hlt : K.b.val + 1 < K.a.val + κ.c K.a
      · rw [dif_pos hlt]
        have hcomp : homComp (homZero (projInterval κ K.a) J)
            (projDiffHom k κ K.a ⟨K.b.val + 1, Nat.lt_of_lt_of_le hlt (κ.bound K.a)⟩
              ⟨by dsimp only; have := K.valid.1; omega, by dsimp only; exact hlt⟩) =
            homZero (projInterval κ ⟨K.b.val + 1, Nat.lt_of_lt_of_le hlt (κ.bound K.a)⟩) J := by
          apply IntervalHom.ext; intro v; dsimp only [homComp, homZero]; rw [zero_mul]
        rw [hcomp]
        have ho : (syzygy κ K).map Interval.a = some ⟨K.b.val + 1, Nat.lt_of_lt_of_le hlt (κ.bound K.a)⟩ := by
          unfold syzygy; rw [dif_pos hlt]; rfl
        rw [cochainZeroAux_some_eq (k := k) κ J _ _ ho]
      · rw [dif_neg hlt]
        have ho : (syzygy κ K).map Interval.a = none := by
          unfold syzygy; rw [dif_neg hlt]; rfl
        rw [cochainZeroAux_none_eq (k := k) κ J _ ho]

private def extCritBool {n : Nat} (κ : Kupisch n) (I J : Interval κ) (d : Nat) : Bool :=
  match syzygyIter κ I d with
  | none => true
  | some K =>
      match syzygy κ K with
      | none => true
      | some K1 =>
          !decide (HasHom (projInterval κ K1.a) J) ||
          decide (HasHom (projInterval κ K.a) J) ||
          (match syzygy κ K1 with
           | none => false
           | some K2 => decide (HasHom (projInterval κ K2.a) J))

private theorem coboundaryAux_congr {k : Type} [Field k] {n : Nat} (κ : Kupisch n)
    (J : Interval κ) {s₁ s₂ : Option (Interval κ)} (hs : s₁ = s₂)
    (x : match s₁.map Interval.a with | none => PUnit | some p => IntervalHom k (projInterval κ p) J)
    (h1 : (match s₁.map Interval.a with | none => PUnit | some p => IntervalHom k (projInterval κ p) J) =
          (match s₂.map Interval.a with | none => PUnit | some p => IntervalHom k (projInterval κ p) J))
    (h2 : (match (match s₂ with | none => none | some K => syzygy κ K).map Interval.a with
            | none => PUnit | some p => IntervalHom k (projInterval κ p) J) =
          (match (match s₁ with | none => none | some K => syzygy κ K).map Interval.a with
            | none => PUnit | some p => IntervalHom k (projInterval κ p) J)) :
    coboundaryAux k κ J s₁ x = cast h2 (coboundaryAux k κ J s₂ (cast h1 x)) := by
  subst hs; rfl

private theorem coboundaryAux_some_some {k : Type} [Field k] {n : Nat} (κ : Kupisch n)
    (J K K1 : Interval κ) (hsyz : syzygy κ K = some K1)
    (f : IntervalHom k (projInterval κ K.a) J)
    (hp : IsPath κ K.a K1.a)
    (hcast : (match (syzygy κ K).map Interval.a with
        | none => PUnit | some p => IntervalHom k (projInterval κ p) J) =
      IntervalHom k (projInterval κ K1.a) J) :
    cast hcast (coboundaryAux k κ J (some K) f) =
      homComp f (projDiffHom k κ K.a K1.a hp) := by
  unfold syzygy at hsyz
  by_cases hlt : K.b.val + 1 < K.a.val + κ.c K.a
  · rw [dif_pos hlt] at hsyz
    cases hsyz
    dsimp only [coboundaryAux]
    rw [dif_pos hlt]
    exact (cast_cast _ _ _).trans (cast_eq _ _)
  · rw [dif_neg hlt] at hsyz; cases hsyz

private theorem syzygy_isPath {n : Nat} (κ : Kupisch n) {K K1 : Interval κ}
    (hsyz : syzygy κ K = some K1) : IsPath κ K.a K1.a := by
  unfold syzygy at hsyz
  by_cases hlt : K.b.val + 1 < K.a.val + κ.c K.a
  · rw [dif_pos hlt] at hsyz; cases hsyz
    exact ⟨by dsimp only; have := K.valid.1; omega, hlt⟩
  · rw [dif_neg hlt] at hsyz; cases hsyz

private theorem extVanishes_aux {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    (J : Interval κ) (s : Option (Interval κ))
    (h : (match s with
      | none => true
      | some K =>
          match syzygy κ K with
          | none => true
          | some K1 =>
              !decide (HasHom (projInterval κ K1.a) J) ||
              decide (HasHom (projInterval κ K.a) J) ||
              (match syzygy κ K1 with
               | none => false
               | some K2 => decide (HasHom (projInterval κ K2.a) J))) = true)
    (x : match (match s with | none => none | some K => syzygy κ K).map Interval.a with
      | none => PUnit
      | some p => IntervalHom k (projInterval κ p) J)
    (hx : coboundaryAux k κ J (match s with | none => none | some K => syzygy κ K) x =
      cochainZeroAux k κ J ((match (match s with | none => none | some K => syzygy κ K) with
        | none => none | some K => syzygy κ K).map Interval.a)) :
    ∃ y : match s.map Interval.a with
      | none => PUnit
      | some p => IntervalHom k (projInterval κ p) J,
      coboundaryAux k κ J s y = x := by
  cases s with
  | none =>
      refine ⟨PUnit.unit, ?_⟩
      cases x; rfl
  | some K =>
      dsimp only at h x hx ⊢
      by_cases hlt : K.b.val + 1 < K.a.val + κ.c K.a
      · let K1 : Interval κ :=
          { a := ⟨K.b.val + 1, Nat.lt_of_lt_of_le hlt (κ.bound K.a)⟩
            b := ⟨K.a.val + κ.c K.a - 1, by have := κ.bound K.a; omega⟩
            valid := by
              have hmono := kupisch_mono κ (p := K.a) (q := ⟨K.b.val + 1, Nat.lt_of_lt_of_le hlt (κ.bound K.a)⟩)
                (by dsimp only; have := K.valid.1; omega)
              dsimp only at hmono
              exact ⟨by dsimp only; omega, by dsimp only; omega⟩ }
        have hsyz : syzygy κ K = some K1 := by unfold syzygy; rw [dif_pos hlt]
        rw [hsyz] at h
        dsimp only at h
        have hcast1 : (match (syzygy κ K).map Interval.a with
            | none => PUnit | some p => IntervalHom k (projInterval κ p) J) =
          IntervalHom k (projInterval κ K1.a) J := by rw [hsyz]; rfl
        let x' : IntervalHom k (projInterval κ K1.a) J := cast hcast1 x
        have hzero_sol : x' = homZero (projInterval κ K1.a) J →
            ∃ y : IntervalHom k (projInterval κ K.a) J, coboundaryAux k κ J (some K) y = x := by
          intro hx0
          refine ⟨homZero (projInterval κ K.a) J, ?_⟩
          have hcz : coboundaryAux k κ J (some K) (homZero (projInterval κ K.a) J) = cochainZeroAux k κ J ((syzygy κ K).map Interval.a) := coboundaryAux_zero (k := k) κ J (some K)
          rw [hcz]
          have ho : (syzygy κ K).map Interval.a = some K1.a := by rw [hsyz]; rfl
          rw [cochainZeroAux_some_eq (k := k) κ J _ _ ho, ← hx0]
          exact (cast_cast _ _ x).trans (cast_eq _ x)
        by_cases h1 : HasHom (projInterval κ K1.a) J
        · by_cases h0 : HasHom (projInterval κ K.a) J
          · let y := homSmul (x'.val K1.a) (canonHom (projInterval κ K.a) J h0)
            refine ⟨y, ?_⟩
            have hp := syzygy_isPath κ hsyz
            have hcb := coboundaryAux_some_some κ J K K1 hsyz y hp hcast1
            have hcomp : homComp y (projDiffHom k κ K.a K1.a hp) = x' := by
              have hval : (homComp y (projDiffHom k κ K.a K1.a hp)).val K1.a = x'.val K1.a := by
                rw [projDiffHom_comp_val]
                dsimp only [y, homSmul, canonHom]
                have hK1 : (projInterval κ K.a).a.val ≤ K1.a.val ∧ K1.a.val ≤ J.b.val :=
                  ⟨hp.1, h1.2.1⟩
                rw [if_pos hK1, mul_one]
              rw [intervalHom_eq_smul_canonHom (homComp y (projDiffHom k κ K.a K1.a hp)) h1,
                  intervalHom_eq_smul_canonHom x' h1]
              exact congrArg (fun c => homSmul c (canonHom (projInterval κ K1.a) J h1)) hval
            rw [hcomp] at hcb
            have := congrArg (cast hcast1.symm) hcb
            exact ((cast_cast _ _ _).trans (cast_eq _ _)).symm.trans (this.trans ((cast_cast _ _ _).trans (cast_eq _ _)))
          · simp only [decide_eq_true h1, decide_eq_false h0, Bool.not_true, Bool.false_or] at h
            cases hsyz1 : syzygy κ K1 with
            | none => rw [hsyz1] at h; cases h
            | some K2 =>
                rw [hsyz1] at h; dsimp only at h
                have hyes2 : HasHom (projInterval κ K2.a) J := of_decide_eq_true h
                apply hzero_sol
                have hcast2 : (match (syzygy κ K1).map Interval.a with
                    | none => PUnit | some p => IntervalHom k (projInterval κ p) J) =
                  IntervalHom k (projInterval κ K2.a) J := by rw [hsyz1]; rfl
                have hp1 := syzygy_isPath κ hsyz1
                have hcb2 := coboundaryAux_some_some κ J K1 K2 hsyz1 x' hp1 hcast2
                have hx' : coboundaryAux k κ J (some K1) x' =
                    cochainZeroAux k κ J ((syzygy κ K1).map Interval.a) := by
                  have hsyz_ty :
                      (match (match syzygy κ K with | none => none | some K => syzygy κ K).map Interval.a with
                        | none => PUnit | some p => IntervalHom k (projInterval κ p) J) =
                      (match (syzygy κ K1).map Interval.a with
                        | none => PUnit | some p => IntervalHom k (projInterval κ p) J) := by rw [hsyz]
                  have hcongr := coboundaryAux_congr κ J hsyz x hcast1 hsyz_ty.symm
                  rw [hcongr] at hx
                  have hc := congrArg (cast hsyz_ty) hx
                  have hLHS : cast hsyz_ty (cast hsyz_ty.symm (coboundaryAux k κ J (some K1) x')) =
                      coboundaryAux k κ J (some K1) x' := (cast_cast _ _ _).trans (cast_eq _ _)
                  rw [hLHS] at hc
                  have ho2 : (match syzygy κ K with | none => none | some K => syzygy κ K).map Interval.a = some K2.a := by
                    rw [hsyz]; dsimp only; rw [hsyz1]; rfl
                  have ho2' : (syzygy κ K1).map Interval.a = some K2.a := by rw [hsyz1]; rfl
                  rw [cochainZeroAux_some_eq (k := k) κ J _ _ ho2] at hc
                  rw [cochainZeroAux_some_eq (k := k) κ J _ _ ho2']
                  exact hc.trans (cast_cast _ _ _)
                have hinj : homComp x' (projDiffHom k κ K1.a K2.a hp1) =
                    homZero (projInterval κ K2.a) J := by
                  rw [← hcb2, hx']
                  have ho2' : (syzygy κ K1).map Interval.a = some K2.a := by rw [hsyz1]; rfl
                  rw [cochainZeroAux_some_eq (k := k) κ J _ _ ho2']
                  exact (cast_cast _ _ _).trans (cast_eq _ _)
                have hval0 : x'.val K2.a = 0 := by
                  have hv := congrArg (fun f => f.val K2.a) hinj
                  rw [projDiffHom_comp_val] at hv
                  exact hv
                have hconst := intervalHom_const_on_overlap x' h1 K2.a hp1.1 hyes2.2.1
                have htop0 : x'.val (projInterval κ K1.a).a = 0 := by rw [← hconst]; exact hval0
                rw [intervalHom_eq_smul_canonHom x' h1, htop0]
                apply IntervalHom.ext; intro v; dsimp only [homSmul, homZero]; rw [zero_mul]
        · exact hzero_sol (intervalHom_zero_of_not_hasHom _ h1)
      · have hsyz : syzygy κ K = none := by unfold syzygy; rw [dif_neg hlt]
        refine ⟨homZero (projInterval κ K.a) J, ?_⟩
        have hcz : coboundaryAux k κ J (some K) (homZero (projInterval κ K.a) J) = cochainZeroAux k κ J ((syzygy κ K).map Interval.a) := coboundaryAux_zero (k := k) κ J (some K)
        rw [hcz]
        have ho : (syzygy κ K).map Interval.a = none := by rw [hsyz]; rfl
        rw [cochainZeroAux_none_eq (k := k) κ J _ ho]
        have hx_unit : x = cast (by rw [ho]) PUnit.unit := by
          have : (cast (by rw [ho]) x : PUnit) = PUnit.unit := rfl
          rw [← this]
          exact ((cast_cast _ _ _).trans (cast_eq _ _)).symm
        exact hx_unit.symm

private theorem extVanishes_of_criteria {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    (I J : Interval κ) (d : Nat)
    (h : extCritBool κ I J d = true) :
    ExtVanishes k κ I J (d + 1) := by
  intro x hx
  exact extVanishes_aux J (syzygyIter κ I d) h x hx

private theorem not_extVanishes_of_obstruction {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    (I J : Interval κ) (d : Nat) (K K1 : Interval κ)
    (hs : syzygyIter κ I d = some K)
    (hK1 : syzygy κ K = some K1)
    (h1 : HasHom (projInterval κ K1.a) J)
    (h0 : ¬ HasHom (projInterval κ K.a) J)
    (h2 : match syzygy κ K1 with
      | none => True
      | some K2 => ¬ HasHom (projInterval κ K2.a) J) :
    ¬ ExtVanishes k κ I J (d + 1) := by
  intro hext
  have hs1 : syzygyIter κ I (d + 1) = some K1 := by
    dsimp only [syzygyIter]; rw [hs]; exact hK1
  have hty : IntervalHom k (projInterval κ K1.a) J =
      (match (syzygyIter κ I (d + 1)).map Interval.a with
        | none => PUnit | some p => IntervalHom k (projInterval κ p) J) := by
    rw [hs1]; rfl
  let x : Cochain k κ I J (d + 1) := cast hty (canonHom (projInterval κ K1.a) J h1)
  have hx_cocycle : coboundary k κ I J (d + 1) x = cochainZero k κ I J (d + 2) := by
    unfold coboundary cochainZero projRes
    rw [coboundaryAux_congr κ J hs1 x hty.symm (by rw [hs1])]
    have hcx : cast hty.symm x = canonHom (projInterval κ K1.a) J h1 :=
      (cast_cast _ _ _).trans (cast_eq _ _)
    rw [hcx]
    cases hsyz1 : syzygy κ K1 with
    | none =>
        have ho2 : (syzygyIter κ I (d + 2)).map Interval.a = none := by
          change (match syzygyIter κ I (d + 1) with | none => none | some K => syzygy κ K).map Interval.a = none
          rw [hs1]; dsimp only; rw [hsyz1]; rfl
        rw [cochainZeroAux_none_eq (k := k) κ J _ ho2]
        have hcast_u : (match (match some K1 with | none => none | some K => syzygy κ K).map Interval.a with
            | none => PUnit | some p => IntervalHom k (projInterval κ p) J) = PUnit := by
          dsimp only; rw [hsyz1]; rfl
        have hunit : cast hcast_u (coboundaryAux k κ J (some K1) (canonHom (projInterval κ K1.a) J h1)) = PUnit.unit := rfl
        have hcast_eq : coboundaryAux k κ J (some K1) (canonHom (projInterval κ K1.a) J h1) =
            cast hcast_u.symm PUnit.unit := by
          rw [← hunit]; exact ((cast_cast _ _ _).trans (cast_eq _ _)).symm
        rw [hcast_eq]
        exact cast_cast _ _ _
    | some K2 =>
        rw [hsyz1] at h2; dsimp only at h2
        have hcast2 : (match (syzygy κ K1).map Interval.a with
            | none => PUnit | some p => IntervalHom k (projInterval κ p) J) =
          IntervalHom k (projInterval κ K2.a) J := by rw [hsyz1]; rfl
        have hp1 := syzygy_isPath κ hsyz1
        have hcb2 := coboundaryAux_some_some κ J K1 K2 hsyz1 (canonHom (projInterval κ K1.a) J h1) hp1 hcast2
        have hz : homComp (canonHom (projInterval κ K1.a) J h1) (projDiffHom k κ K1.a K2.a hp1) =
            homZero (projInterval κ K2.a) J := intervalHom_zero_of_not_hasHom _ h2
        rw [hz] at hcb2
        have hcb2' : coboundaryAux k κ J (some K1) (canonHom (projInterval κ K1.a) J h1) =
            cast hcast2.symm (homZero (projInterval κ K2.a) J) := by
          have hc := congrArg (cast hcast2.symm) hcb2
          exact ((cast_cast _ _ _).trans (cast_eq _ _)).symm.trans hc
        have ho2 : (syzygyIter κ I (d + 2)).map Interval.a = some K2.a := by
          change (match syzygyIter κ I (d + 1) with | none => none | some K => syzygy κ K).map Interval.a = some K2.a
          rw [hs1]; dsimp only; rw [hsyz1]; rfl
        rw [cochainZeroAux_some_eq (k := k) κ J _ _ ho2]
        rw [hcb2']
        exact cast_cast _ _ _
  rcases hext x hx_cocycle with ⟨y, hy⟩
  unfold coboundary at hy
  have hty0 : (match (syzygyIter κ I d).map Interval.a with
      | none => PUnit | some p => IntervalHom k (projInterval κ p) J) =
      IntervalHom k (projInterval κ K.a) J := by
    rw [hs]; rfl
  rw [coboundaryAux_congr κ J hs y hty0 (by dsimp only [syzygyIter]; rw [hs])] at hy
  have hy0 : cast hty0 y = homZero (projInterval κ K.a) J := intervalHom_zero_of_not_hasHom _ h0
  rw [hy0] at hy
  have hcz : coboundaryAux k κ J (some K) (homZero (projInterval κ K.a) J) = cochainZeroAux k κ J ((syzygy κ K).map Interval.a) := coboundaryAux_zero (k := k) κ J (some K)
  rw [hcz] at hy
  have ho1 : (syzygy κ K).map Interval.a = some K1.a := by rw [hK1]; rfl
  rw [cochainZeroAux_some_eq (k := k) κ J _ _ ho1] at hy
  have hEq : homZero (k := k) (projInterval κ K1.a) J = canonHom (projInterval κ K1.a) J h1 :=
    eq_of_heq ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans ((heq_of_eq hy).trans (cast_heq _ _))))
  have h01 : (0 : k) = 1 := by
    have hv := congrArg (fun f => f.val K1.a) hEq
    dsimp only [homZero, canonHom, projInterval] at hv
    rw [if_pos ⟨Nat.le_refl _, h1.2.1⟩] at hv
    exact hv
  exact field_zero_ne_one h01

/-! ### Section 4: Reflexivity and Concrete `SingleTilted` Constructions -/

private theorem singleTilted_refl {k : Type} [Field k] {n : Nat} (κ : Kupisch n) :
    SingleTilted k κ κ := by
  refine ⟨projInterval κ, ⟨?_, ?_⟩, ⟨mkEndAlgIso κ (projInterval κ) κ ?_⟩⟩
  · intro r s h; exact congrArg Interval.a h
  · intro r s d hd
    cases d with
    | zero => omega
    | succ d =>
        apply extVanishes_of_criteria
        have hsyz0 : syzygy κ (projInterval κ r) = none := by
          unfold syzygy projInterval; dsimp only
          rw [dif_neg]
          have ha := κ.admissible r
          by_cases h : r.val + 1 < n
          · rw [if_pos h] at ha; omega
          · rw [if_neg h] at ha; omega
        unfold extCritBool
        cases d with
        | zero => dsimp only [syzygyIter]; rw [hsyz0]
        | succ d =>
            have hnone : ∀ m : Nat, syzygyIter κ (projInterval κ r) (m + 1) = none := by
              intro m
              induction m with
              | zero => dsimp only [syzygyIter]; exact hsyz0
              | succ m ih =>
                  change (match syzygyIter κ (projInterval κ r) (m + 1) with | none => none | some K => syzygy κ K) = none
                  rw [ih]
            rw [hnone d]
  · intro i j
    rw [projInterval_hasHom_iff]
    dsimp only [projInterval, IsPath]
    have ha := κ.admissible i
    by_cases h : i.val + 1 < n
    · rw [if_pos h] at ha; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    · rw [if_neg h] at ha; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

private def mkInt {n : Nat} (κ : Kupisch n) (a b : Fin n) (h : IsPath κ a b) : Interval κ :=
  ⟨a, b, h⟩

private theorem syzygyIter_ge4_none {n : Nat} (κ : Kupisch n) (hn : n ≤ 4) (I : Interval κ)
    (d : Nat) (hd : 4 ≤ d) : syzygyIter κ I d = none := by
  have hinc : ∀ m (K : Interval κ), syzygyIter κ I m = some K → I.a.val + m ≤ K.a.val := by
    intro m
    induction m with
    | zero =>
        intro K hK; dsimp only [syzygyIter] at hK; cases hK; exact Nat.le_refl _
    | succ m ih =>
        intro K hK; dsimp only [syzygyIter] at hK
        cases hm : syzygyIter κ I m with
        | none => rw [hm] at hK; cases hK
        | some K0 =>
            rw [hm] at hK
            dsimp only at hK
            have h0 := ih K0 hm
            unfold syzygy at hK
            by_cases hlt : K0.b.val + 1 < K0.a.val + κ.c K0.a
            · rw [dif_pos hlt] at hK; cases hK; dsimp only; have := K0.valid.1; omega
            · rw [dif_neg hlt] at hK; cases hK
  cases hd_eq : syzygyIter κ I d with
  | none => rfl
  | some K =>
      have hge := hinc d K hd_eq
      have hlt := K.a.isLt
      omega

private def T_3A_3B : Fin 3 → Interval κ3Hereditary
  | ⟨0, _⟩ => mkInt κ3Hereditary ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
  | ⟨1, _⟩ => mkInt κ3Hereditary ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  | ⟨_, _⟩ => mkInt κ3Hereditary ⟨2, by decide⟩ ⟨2, by decide⟩ (by decide)

private def T_3B_3A : Fin 3 → Interval κ3RadSqZero
  | ⟨0, _⟩ => mkInt κ3RadSqZero ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  | ⟨1, _⟩ => mkInt κ3RadSqZero ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  | ⟨_, _⟩ => mkInt κ3RadSqZero ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)

private def T_4A_4C : Fin 4 → Interval κ4Hereditary
  | ⟨0, _⟩ => mkInt κ4Hereditary ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
  | ⟨1, _⟩ => mkInt κ4Hereditary ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  | ⟨2, _⟩ => mkInt κ4Hereditary ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
  | ⟨_, _⟩ => mkInt κ4Hereditary ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide)

private def T_4C_4B : Fin 4 → Interval κ4Mid
  | ⟨0, _⟩ => mkInt κ4Mid ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
  | ⟨1, _⟩ => mkInt κ4Mid ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  | ⟨2, _⟩ => mkInt κ4Mid ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
  | ⟨_, _⟩ => mkInt κ4Mid ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide)

private def T_4B_4C : Fin 4 → Interval κ4RadSqZero
  | ⟨0, _⟩ => mkInt κ4RadSqZero ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  | ⟨1, _⟩ => mkInt κ4RadSqZero ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  | ⟨2, _⟩ => mkInt κ4RadSqZero ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  | ⟨_, _⟩ => mkInt κ4RadSqZero ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)

private def T_4C_4A : Fin 4 → Interval κ4Mid
  | ⟨0, _⟩ => mkInt κ4Mid ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  | ⟨1, _⟩ => mkInt κ4Mid ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  | ⟨2, _⟩ => mkInt κ4Mid ⟨2, by decide⟩ ⟨2, by decide⟩ (by decide)
  | ⟨_, _⟩ => mkInt κ4Mid ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)

private theorem singleTilted_of_decide {k : Type} [Field k] {n : Nat}
    (κ₁ κ₂ : Kupisch n) (hn : n ≤ 4) (T : Fin n → Interval κ₁)
    (hinj : ∀ r s : Fin n, (T r).a = (T s).a ∧ (T r).b = (T s).b → r = s)
    (hext : ∀ (r s : Fin n) (d : Fin 4), extCritBool κ₁ (T r) (T s) d.val = true)
    (hiff : ∀ i j : Fin n, HasHom (T j) (T i) ↔ IsPath κ₂ i j) :
    SingleTilted k κ₁ κ₂ := by
  refine ⟨T, ⟨?_, ?_⟩, ⟨mkEndAlgIso κ₁ T κ₂ hiff⟩⟩
  · intro r s h; exact hinj r s ⟨congrArg Interval.a h, congrArg Interval.b h⟩
  · intro r s d hd
    cases d with
    | zero => omega
    | succ d =>
        apply extVanishes_of_criteria
        by_cases hd4 : 4 ≤ d
        · unfold extCritBool; rw [syzygyIter_ge4_none κ₁ hn (T r) d hd4]
        · exact hext r s ⟨d, by omega⟩

private theorem singleTilted_3A_3B (k : Type) [Field k] :
    SingleTilted k κ3Hereditary κ3RadSqZero :=
  singleTilted_of_decide κ3Hereditary κ3RadSqZero (by decide) T_3A_3B (by decide) (by decide) (by decide)

private theorem singleTilted_3B_3A (k : Type) [Field k] :
    SingleTilted k κ3RadSqZero κ3Hereditary :=
  singleTilted_of_decide κ3RadSqZero κ3Hereditary (by decide) T_3B_3A (by decide) (by decide) (by decide)

private theorem singleTilted_4A_4C (k : Type) [Field k] :
    SingleTilted k κ4Hereditary κ4Mid :=
  singleTilted_of_decide κ4Hereditary κ4Mid (by decide) T_4A_4C (by decide) (by decide) (by decide)

private theorem singleTilted_4C_4B (k : Type) [Field k] :
    SingleTilted k κ4Mid κ4RadSqZero :=
  singleTilted_of_decide κ4Mid κ4RadSqZero (by decide) T_4C_4B (by decide) (by decide) (by decide)

private theorem singleTilted_4B_4C (k : Type) [Field k] :
    SingleTilted k κ4RadSqZero κ4Mid :=
  singleTilted_of_decide κ4RadSqZero κ4Mid (by decide) T_4B_4C (by decide) (by decide) (by decide)

private theorem singleTilted_4C_4A (k : Type) [Field k] :
    SingleTilted k κ4Mid κ4Hereditary :=
  singleTilted_of_decide κ4Mid κ4Hereditary (by decide) T_4C_4A (by decide) (by decide) (by decide)


/-! ### Section 5: Finite-Dimensional Linear Independence and Dimension Invariance -/

private def countPred : {m : Nat} → (Fin m → Bool) → Nat
  | 0, _ => 0
  | _ + 1, P => (if P ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) + countPred (fun i => P i.succ)

private theorem countPred_congr {m : Nat} {P Q : Fin m → Bool} (h : ∀ i, P i = Q i) :
    countPred P = countPred Q := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [countPred]
      rw [h ⟨0, Nat.zero_lt_succ _⟩, ih (fun i => h i.succ)]

private def finProdFrom {m n : Nat} (hn : 0 < n) (t : Fin (m * n)) : Fin m × Fin n :=
  (⟨t.val / n, (Nat.div_lt_iff_lt_mul hn).mpr t.isLt⟩, ⟨t.val % n, Nat.mod_lt t.val hn⟩)

private def finProdTo {m n : Nat} (p : Fin m × Fin n) : Fin (m * n) :=
  ⟨p.1.val * n + p.2.val, by
    have h1 : p.1.val + 1 ≤ m := p.1.isLt
    have h2 : (p.1.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
    have h3 : p.1.val * n + p.2.val < p.1.val * n + n := Nat.add_lt_add_left p.2.isLt _
    rw [Nat.add_mul, Nat.one_mul] at h2
    exact Nat.lt_of_lt_of_le h3 h2⟩

private theorem finProdFrom_to {m n : Nat} (hn : 0 < n) (p : Fin m × Fin n) :
    finProdFrom hn (finProdTo p) = p := by
  rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  apply Prod.ext
  · apply Fin.ext; dsimp only [finProdFrom, finProdTo]
    rw [Nat.mul_comm a n, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero]
  · apply Fin.ext; dsimp only [finProdFrom, finProdTo]
    rw [Nat.mul_comm a n, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private theorem finProdTo_from {m n : Nat} (hn : 0 < n) (t : Fin (m * n)) :
    finProdTo (finProdFrom hn t) = t := by
  apply Fin.ext; dsimp only [finProdFrom, finProdTo]
  rw [Nat.mul_comm, Nat.div_add_mod]

private def skipIdx {r : Nat} (p : Fin (r + 1)) (i : Fin r) : Fin (r + 1) :=
  if i.val < p.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self r)⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private theorem skipIdx_ne {r : Nat} (p : Fin (r + 1)) (i : Fin r) : skipIdx p i ≠ p := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [skipIdx] at hv
  by_cases hlt : i.val < p.val
  · rw [if_pos hlt] at hv; dsimp only at hv; omega
  · rw [if_neg hlt] at hv; dsimp only at hv; omega

private def unskipIdx {r : Nat} (p q : Fin (r + 1)) (hq : q ≠ p) : Fin r :=
  if hlt : q.val < p.val then ⟨q.val, by have := p.isLt; omega⟩
  else ⟨q.val - 1, by
    have hne : q.val ≠ p.val := fun h => hq (Fin.ext h)
    have := q.isLt
    omega⟩

private theorem unskipIdx_skipIdx {r : Nat} (p : Fin (r + 1)) (i : Fin r) :
    unskipIdx p (skipIdx p i) (skipIdx_ne p i) = i := by
  apply Fin.ext
  dsimp only [unskipIdx, skipIdx]
  by_cases hlt : i.val < p.val
  · simp only [if_pos hlt]
    rw [dif_pos hlt]
  · simp only [if_neg hlt]
    have hge : ¬ (i.val + 1 < p.val) := by omega
    rw [dif_neg hge]
    dsimp only; omega

private theorem finSum_skipIdx_decomp {k : Type} [Field k] :
    ∀ {r : Nat} (p : Fin (r + 1)) (f : Fin (r + 1) → k),
      finSum f = f p + finSum (fun i : Fin r => f (skipIdx p i)) := by
  intro r
  induction r with
  | zero =>
      intro p f
      have hp : p = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      subst hp; rfl
  | succ r ih =>
      intro p f
      cases p using Fin.cases with
      | zero =>
          change f 0 + finSum (fun i : Fin (r + 1) => f i.succ) =
            f 0 + finSum (fun i : Fin (r + 1) => f (skipIdx 0 i))
          exact congrArg (f 0 + ·) (finSum_congr (fun i => congrArg f (Fin.ext (by
            dsimp only [skipIdx, Fin.succ]
            have h0 : ¬ (i.val < (0 : Fin (r + 2)).val) := by change ¬ (i.val < 0); omega
            rw [if_neg h0]))))
      | succ p' =>
          change f 0 + finSum (fun i : Fin (r + 1) => f i.succ) =
            f p'.succ + (f (skipIdx p'.succ 0) + finSum (fun i : Fin r => f (skipIdx p'.succ i.succ)))
          rw [ih p' (fun i => f i.succ)]
          have hs0 : skipIdx p'.succ 0 = 0 := by
            apply Fin.ext; dsimp only [skipIdx]
            have h0 : (0 : Fin (r + 1)).val < p'.succ.val := by
              change 0 < p'.val + 1; omega
            rw [if_pos h0]; rfl
          have hss : ∀ i : Fin r, skipIdx p'.succ i.succ = (skipIdx p' i).succ := by
            intro i; apply Fin.ext; dsimp only [skipIdx, Fin.succ]
            by_cases hlt : i.val < p'.val
            · have hlt' : i.val + 1 < p'.val + 1 := by omega
              rw [if_pos hlt', if_pos hlt]
            · have hlt' : ¬ (i.val + 1 < p'.val + 1) := by omega
              rw [if_neg hlt', if_neg hlt]
          rw [hs0, finSum_congr (fun i => by rw [← hss i])]
          rw [← add_assoc, add_comm (f 0) (f p'.succ), add_assoc]

private theorem lin_indep_le {k : Type} [Field k] :
    ∀ (m r : Nat) (v : Fin r → Fin m → k),
      (∀ c : Fin r → k, (∀ j : Fin m, finSum (fun i => c i * v i j) = 0) → ∀ i, c i = 0) →
      r ≤ m := by
  intro m
  induction m with
  | zero =>
      intro r v hind
      cases r with
      | zero => exact Nat.le_refl 0
      | succ r' =>
          have h0 := hind (fun _ => 1) (fun j => Fin.elim0 j) ⟨0, Nat.zero_lt_succ _⟩
          exact False.elim (field_zero_ne_one h0.symm)
  | succ m ih =>
      intro r v hind
      cases r with
      | zero => exact Nat.zero_le _
      | succ r' =>
          by_cases hall : ∀ i : Fin (r' + 1), v i 0 = 0
          · have hle := ih (r' + 1) (fun i j => v i j.succ) (by
              intro c hc
              apply hind c
              intro j
              cases j using Fin.cases with
              | zero =>
                  rw [finSum_congr (fun i => by rw [hall i, mul_zero])]
                  exact finSum_zero (fun a => zero_add a)
              | succ j' => exact hc j')
            omega
          · have hex : ∃ p : Fin (r' + 1), v p 0 ≠ 0 := by
              apply Classical.byContradiction; intro hno
              apply hall; intro i
              apply Classical.byContradiction; intro hne
              exact hno ⟨i, hne⟩
            rcases hex with ⟨p, hp⟩
            let v' : Fin r' → Fin m → k := fun i j =>
              v (skipIdx p i) j.succ -
                (v (skipIdx p i) 0 * (v p 0)⁻¹) * v p j.succ
            have hle := ih r' v' (by
              intro c' hc'
              let cp : k := -(finSum (fun i : Fin r' => c' i * v (skipIdx p i) 0) * (v p 0)⁻¹)
              let c : Fin (r' + 1) → k := fun q =>
                if hq : q = p then cp else c' (unskipIdx p q hq)
              have hc_p : c p = cp := dif_pos rfl
              have hc_sa : ∀ i : Fin r', c (skipIdx p i) = c' i := by
                intro i
                dsimp only [c]
                rw [dif_neg (skipIdx_ne p i), unskipIdx_skipIdx p i]
              have hall0 : ∀ j : Fin (m + 1), finSum (fun q => c q * v q j) = 0 := by
                intro j
                rw [finSum_skipIdx_decomp p, hc_p]
                rw [finSum_congr (fun i => by rw [hc_sa i])]
                cases j using Fin.cases with
                | zero =>
                    dsimp only [cp]
                    rw [neg_mul, mul_assoc, field_inv_mul_cancel hp, mul_one, neg_add_cancel]
                | succ j' =>
                    have hcomb := hc' j'
                    dsimp only [v'] at hcomb
                    have hsplit : finSum (fun i : Fin r' => c' i * (v (skipIdx p i) j'.succ -
                        (v (skipIdx p i) 0 * (v p 0)⁻¹) * v p j'.succ)) =
                        finSum (fun i : Fin r' => c' i * v (skipIdx p i) j'.succ) +
                        cp * v p j'.succ := by
                      have hterm : ∀ i : Fin r', c' i * (v (skipIdx p i) j'.succ -
                          (v (skipIdx p i) 0 * (v p 0)⁻¹) * v p j'.succ) =
                          c' i * v (skipIdx p i) j'.succ +
                          (c' i * v (skipIdx p i) 0) * (-((v p 0)⁻¹ * v p j'.succ)) := by
                        intro i
                        rw [sub_eq_add_neg, mul_add, mul_neg, mul_neg]
                        congr 1
                        rw [mul_assoc, mul_assoc]
                      rw [finSum_congr hterm, finSum_add]
                      congr 1
                      rw [← finSum_mul_right]
                      dsimp only [cp]
                      rw [neg_mul, mul_neg, mul_assoc]
                    rw [hsplit] at hcomb
                    rw [add_comm]
                    exact hcomb
              intro i
              have := hind c hall0 (skipIdx p i)
              rw [hc_sa i] at this
              exact this)
            omega

private theorem countPred_cons_true {m : Nat} {P : Fin (m + 1) → Bool}
    (h0 : P ⟨0, Nat.zero_lt_succ _⟩ = true) :
    countPred P = 1 + countPred (fun x => P x.succ) := by
  dsimp only [countPred]; rw [h0]; rfl

private theorem countPred_cons_false {m : Nat} {P : Fin (m + 1) → Bool}
    (h0 : P ⟨0, Nat.zero_lt_succ _⟩ = false) :
    countPred P = countPred (fun x => P x.succ) := by
  dsimp only [countPred]; rw [h0]; exact Nat.zero_add _

private def selectIdx : {m : Nat} → (P : Fin m → Bool) → Fin (countPred P) → Fin m
  | 0, _, i => Fin.elim0 i
  | _ + 1, P, i =>
      if h0 : P ⟨0, Nat.zero_lt_succ _⟩ = true then
        match i with
        | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
        | ⟨j + 1, hj⟩ =>
            (selectIdx (fun x => P x.succ) ⟨j, by
              have hc := countPred_cons_true h0; omega⟩).succ
      else
        (selectIdx (fun x => P x.succ) ⟨i.val, by
          have hf : P ⟨0, Nat.zero_lt_succ _⟩ = false := by
            cases hv : P ⟨0, Nat.zero_lt_succ _⟩ with
            | true => exact False.elim (h0 hv)
            | false => rfl
          have hc := countPred_cons_false hf
          have hi := i.isLt
          omega⟩).succ

private theorem selectIdx_prop : ∀ {m : Nat} (P : Fin m → Bool) (i : Fin (countPred P)),
    P (selectIdx P i) = true
  | 0, _, i => Fin.elim0 i
  | _ + 1, P, i => by
      dsimp only [selectIdx]
      by_cases h0 : P ⟨0, Nat.zero_lt_succ _⟩ = true
      · rw [dif_pos h0]
        rcases i with ⟨j, hj⟩
        cases j with
        | zero => exact h0
        | succ j => exact selectIdx_prop (fun x => P x.succ) _
      · rw [dif_neg h0]
        exact selectIdx_prop (fun x => P x.succ) _

private theorem selectIdx_inj : ∀ {m : Nat} (P : Fin m → Bool) {i j : Fin (countPred P)},
    selectIdx P i = selectIdx P j → i = j
  | 0, _, i, _, _ => Fin.elim0 i
  | _ + 1, P, i, j, hij => by
      dsimp only [selectIdx] at hij
      by_cases h0 : P ⟨0, Nat.zero_lt_succ _⟩ = true
      · simp only [dif_pos h0] at hij
        rcases i with ⟨a, ha⟩; rcases j with ⟨b, hb⟩
        cases a with
        | zero =>
            cases b with
            | zero => rfl
            | succ b => cases hij
        | succ a =>
            cases b with
            | zero => cases hij
            | succ b =>
                have hc := countPred_cons_true h0
                dsimp only at hij
                have hs : selectIdx (fun x => P x.succ) ⟨a, by omega⟩ =
                    selectIdx (fun x => P x.succ) ⟨b, by omega⟩ := by
                  apply Fin.ext
                  have := congrArg Fin.val hij
                  rw [Fin.val_succ, Fin.val_succ] at this; omega
                have heq := selectIdx_inj (fun x => P x.succ) hs
                have hv : a = b := congrArg Fin.val heq
                exact Fin.ext (by dsimp only; omega)
      · simp only [dif_neg h0] at hij
        have hf : P ⟨0, Nat.zero_lt_succ _⟩ = false := by
          cases hv : P ⟨0, Nat.zero_lt_succ _⟩ with
          | true => exact False.elim (h0 hv)
          | false => rfl
        have hc := countPred_cons_false hf
        have hs : selectIdx (fun x => P x.succ) ⟨i.val, by have := i.isLt; omega⟩ =
            selectIdx (fun x => P x.succ) ⟨j.val, by have := j.isLt; omega⟩ := by
          apply Fin.ext
          have := congrArg Fin.val hij
          rw [Fin.val_succ, Fin.val_succ] at this; omega
        have heq := selectIdx_inj (fun x => P x.succ) hs
        exact Fin.ext (by have := congrArg Fin.val heq; exact this)

private theorem selectIdx_surj : ∀ {m : Nat} (P : Fin m → Bool) (x : Fin m),
    P x = true → ∃ i : Fin (countPred P), selectIdx P i = x
  | 0, _, x, _ => Fin.elim0 x
  | _ + 1, P, x, hx => by
      by_cases h0 : P ⟨0, Nat.zero_lt_succ _⟩ = true
      · have hc := countPred_cons_true h0
        cases x using Fin.cases with
        | zero =>
            refine ⟨⟨0, by omega⟩, ?_⟩
            dsimp only [selectIdx]; rw [dif_pos h0]; rfl
        | succ x' =>
            rcases selectIdx_surj (fun y => P y.succ) x' hx with ⟨i, hi⟩
            refine ⟨⟨i.val + 1, by have := i.isLt; omega⟩, ?_⟩
            dsimp only [selectIdx]; rw [dif_pos h0]
            exact congrArg Fin.succ hi
      · have hf : P ⟨0, Nat.zero_lt_succ _⟩ = false := by
          cases hv : P ⟨0, Nat.zero_lt_succ _⟩ with
          | true => exact False.elim (h0 hv)
          | false => rfl
        have hc := countPred_cons_false hf
        cases x using Fin.cases with
        | zero => exact False.elim (h0 hx)
        | succ x' =>
            rcases selectIdx_surj (fun y => P y.succ) x' hx with ⟨i, hi⟩
            refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_⟩
            dsimp only [selectIdx]; rw [dif_neg h0]
            exact congrArg Fin.succ hi

private def endZero {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    {T : Fin n → Interval κ} : EndAlg k κ T :=
  fun i j => homZero (T j) (T i)

private def endFinSum {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    {T : Fin n → Interval κ} : {m : Nat} → (Fin m → EndAlg k κ T) → EndAlg k κ T
  | 0, _ => endZero
  | _ + 1, f => endAdd (f 0) (endFinSum (fun i => f i.succ))

private def nakFinSum {k : Type} [Field k] {n : Nat} {κ : Kupisch n} :
    {m : Nat} → (Fin m → NakElem k κ) → NakElem k κ
  | 0, _ => nakZero
  | _ + 1, f => nakAdd (f 0) (nakFinSum (fun i => f i.succ))

private theorem endFinSum_val {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    {T : Fin n → Interval κ} {m : Nat} (f : Fin m → EndAlg k κ T) (i j v : Fin n) :
    (endFinSum f i j).val v = finSum (fun t : Fin m => (f t i j).val v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change (f 0 i j).val v + (endFinSum (fun t => f t.succ) i j).val v =
        (f 0 i j).val v + finSum (fun t : Fin m => (f t.succ i j).val v)
      rw [ih]

private theorem nakFinSum_val {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    {m : Nat} (f : Fin m → NakElem k κ) (i j : Fin n) (h : IsPath κ i j) :
    nakFinSum f i j h = finSum (fun t : Fin m => f t i j h) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change f 0 i j h + nakFinSum (fun t => f t.succ) i j h =
        f 0 i j h + finSum (fun t : Fin m => f t.succ i j h)
      rw [ih]

private theorem endAlgIso_map_zero {k : Type} [Field k] {n : Nat} {κ₁ κ₂ : Kupisch n}
    {T : Fin n → Interval κ₁} (e : EndAlgIso k κ₁ T κ₂) :
    e.toFun endZero = nakZero := by
  have h0 := e.map_smul (0 : k) (endZero (k := k) (κ := κ₁) (T := T))
  have hL : endSmul (0 : k) (endZero (k := k) (κ := κ₁) (T := T)) = endZero := by
    funext i j; apply IntervalHom.ext; intro v; dsimp only [endSmul, endZero, homSmul, homZero]; rw [mul_zero]
  have hR : nakSmul (0 : k) (e.toFun endZero) = nakZero := by
    funext i j h; dsimp only [nakSmul, nakZero]; rw [zero_mul]
  rw [hL, hR] at h0; exact h0

private theorem endAlgIso_inv_zero {k : Type} [Field k] {n : Nat} {κ₁ κ₂ : Kupisch n}
    {T : Fin n → Interval κ₁} (e : EndAlgIso k κ₁ T κ₂) :
    e.invFun nakZero = endZero := by
  rw [← endAlgIso_map_zero e, e.left_inv]

private theorem endAlgIso_map_finSum {k : Type} [Field k] {n : Nat} {κ₁ κ₂ : Kupisch n}
    {T : Fin n → Interval κ₁} (e : EndAlgIso k κ₁ T κ₂) :
    ∀ {m : Nat} (f : Fin m → EndAlg k κ₁ T),
      e.toFun (endFinSum f) = nakFinSum (fun t => e.toFun (f t)) := by
  intro m
  induction m with
  | zero => intro _; exact endAlgIso_map_zero e
  | succ m ih =>
      intro f
      change e.toFun (endAdd (f 0) (endFinSum (fun t => f t.succ))) =
        nakAdd (e.toFun (f 0)) (nakFinSum (fun t => e.toFun (f t.succ)))
      rw [e.map_add, ih]

private theorem endAlgIso_inv_finSum {k : Type} [Field k] {n : Nat} {κ₁ κ₂ : Kupisch n}
    {T : Fin n → Interval κ₁} (e : EndAlgIso k κ₁ T κ₂) :
    ∀ {m : Nat} (f : Fin m → NakElem k κ₂),
      e.invFun (nakFinSum f) = endFinSum (fun t => e.invFun (f t)) := by
  intro m f
  have h1 := endAlgIso_map_finSum e (fun t => e.invFun (f t))
  have h2 : (fun t => e.toFun (e.invFun (f t))) = f := by funext t; exact e.right_inv (f t)
  rw [h2] at h1
  rw [← h1, e.left_inv]

private theorem endAlgIso_inv_smul {k : Type} [Field k] {n : Nat} {κ₁ κ₂ : Kupisch n}
    {T : Fin n → Interval κ₁} (e : EndAlgIso k κ₁ T κ₂) (c : k) (x : NakElem k κ₂) :
    e.invFun (nakSmul c x) = endSmul c (e.invFun x) := by
  have h1 := e.map_smul c (e.invFun x)
  rw [e.right_inv] at h1
  rw [← h1, e.left_inv]

private theorem endAlgIso_dim_eq {k : Type} [Field k] {n : Nat} (hn : 0 < n)
    {κ₁ κ₂ : Kupisch n} {T : Fin n → Interval κ₁} (e : EndAlgIso k κ₁ T κ₂) :
    countPred (fun t : Fin (n * n) => decide (HasHom (T (finProdFrom hn t).2) (T (finProdFrom hn t).1))) =
    countPred (fun t : Fin (n * n) => decide (IsPath κ₂ (finProdFrom hn t).1 (finProdFrom hn t).2)) := by
  let P₁ : Fin (n * n) → Bool := fun t => decide (HasHom (T (finProdFrom hn t).2) (T (finProdFrom hn t).1))
  let P₂ : Fin (n * n) → Bool := fun t => decide (IsPath κ₂ (finProdFrom hn t).1 (finProdFrom hn t).2)
  let B₁ : Fin (countPred P₁) → EndAlg k κ₁ T := fun idx i j =>
    let p := finProdFrom hn (selectIdx P₁ idx)
    if h : p = (i, j) then
      canonHom (T j) (T i) (by
        have hp := of_decide_eq_true (selectIdx_prop P₁ idx)
        dsimp only [p] at h
        rw [h] at hp; exact hp)
    else homZero (T j) (T i)
  let B₂ : Fin (countPred P₂) → NakElem k κ₂ := fun idx i j _ =>
    if finProdFrom hn (selectIdx P₂ idx) = (i, j) then 1 else 0
  have hle1 : countPred P₁ ≤ countPred P₂ := by
    apply lin_indep_le (countPred P₂) (countPred P₁) (fun idx₁ idx₂ =>
      let q := finProdFrom hn (selectIdx P₂ idx₂)
      e.toFun (B₁ idx₁) q.1 q.2 (of_decide_eq_true (selectIdx_prop P₂ idx₂)))
    intro c hc idx₁
    have hsum0 : e.toFun (endFinSum (fun t => endSmul (c t) (B₁ t))) = nakZero := by
      rw [endAlgIso_map_finSum e]
      funext i j hij
      rw [nakFinSum_val]
      have hP2 : P₂ (finProdTo (i, j)) = true := by
        dsimp only [P₂]; rw [finProdFrom_to]; exact decide_eq_true hij
      rcases selectIdx_surj P₂ (finProdTo (i, j)) hP2 with ⟨idx₂, hidx₂⟩
      have hq : finProdFrom hn (selectIdx P₂ idx₂) = (i, j) := by
        rw [hidx₂, finProdFrom_to]
      have hcj := hc idx₂
      have hcongr : (fun t => e.toFun (endSmul (c t) (B₁ t)) i j hij) =
          (fun t => c t * e.toFun (B₁ t) (finProdFrom hn (selectIdx P₂ idx₂)).1
            (finProdFrom hn (selectIdx P₂ idx₂)).2 (of_decide_eq_true (selectIdx_prop P₂ idx₂))) := by
        funext t
        rw [e.map_smul]; dsimp only [nakSmul]
        have hq1 : (finProdFrom hn (selectIdx P₂ idx₂)).1 = i := congrArg Prod.fst hq
        have hq2 : (finProdFrom hn (selectIdx P₂ idx₂)).2 = j := congrArg Prod.snd hq
        cases hq1; cases hq2; rfl
      rw [hcongr]
      exact hcj
    have hsumE0 : endFinSum (fun t => endSmul (c t) (B₁ t)) = endZero := by
      have h0 := congrArg e.invFun hsum0
      rw [e.left_inv, endAlgIso_inv_zero e] at h0; exact h0
    let p := finProdFrom hn (selectIdx P₁ idx₁)
    have hv := congrArg (fun f => (f p.1 p.2).val (T p.2).a) hsumE0
    rw [endFinSum_val] at hv
    rw [finSum_single idx₁ _ (by
      intro t ht
      dsimp only [endSmul, homSmul, B₁]
      rw [dif_neg (by
        intro heq
        apply ht
        apply selectIdx_inj P₁
        have h1 := congrArg finProdTo heq
        rw [finProdTo_from, finProdTo_from] at h1
        exact h1)]
      dsimp only [homZero]; rw [mul_zero])] at hv
    dsimp only [endSmul, homSmul, B₁] at hv
    rw [dif_pos rfl] at hv
    dsimp only [canonHom, endZero, homZero] at hv
    have hp := of_decide_eq_true (selectIdx_prop P₁ idx₁)
    rw [if_pos ⟨Nat.le_refl _, hp.2.1⟩, mul_one] at hv
    exact hv
  have hle2 : countPred P₂ ≤ countPred P₁ := by
    apply lin_indep_le (countPred P₁) (countPred P₂) (fun idx₂ idx₁ =>
      let p := finProdFrom hn (selectIdx P₁ idx₁)
      (e.invFun (B₂ idx₂) p.1 p.2).val (T p.2).a)
    intro c hc idx₂
    have hsum0 : e.invFun (nakFinSum (fun t => nakSmul (c t) (B₂ t))) = endZero := by
      rw [endAlgIso_inv_finSum e]
      funext i j
      by_cases hij : HasHom (T j) (T i)
      · have hP1 : P₁ (finProdTo (i, j)) = true := by
          dsimp only [P₁]; rw [finProdFrom_to]; exact decide_eq_true hij
        rcases selectIdx_surj P₁ (finProdTo (i, j)) hP1 with ⟨idx₁, hidx₁⟩
        have hp : finProdFrom hn (selectIdx P₁ idx₁) = (i, j) := by
          rw [hidx₁, finProdFrom_to]
        have hci := hc idx₁
        have hval0 : (endFinSum (fun t => e.invFun (nakSmul (c t) (B₂ t))) i j).val (T j).a = 0 := by
          rw [endFinSum_val]
          have hcongr : (fun t => (e.invFun (nakSmul (c t) (B₂ t)) i j).val (T j).a) =
              (fun t => c t * (e.invFun (B₂ t) (finProdFrom hn (selectIdx P₁ idx₁)).1
                (finProdFrom hn (selectIdx P₁ idx₁)).2).val (T (finProdFrom hn (selectIdx P₁ idx₁)).2).a) := by
            funext t
            rw [endAlgIso_inv_smul e]; dsimp only [endSmul, homSmul]
            have hp1 : (finProdFrom hn (selectIdx P₁ idx₁)).1 = i := congrArg Prod.fst hp
            have hp2 : (finProdFrom hn (selectIdx P₁ idx₁)).2 = j := congrArg Prod.snd hp
            cases hp1; cases hp2; rfl
          rw [hcongr]
          exact hci
        rw [intervalHom_eq_smul_canonHom (endFinSum (fun t => e.invFun (nakSmul (c t) (B₂ t))) i j) hij, hval0]
        apply IntervalHom.ext; intro v; dsimp only [homSmul, endZero, homZero]; rw [zero_mul]
      · exact intervalHom_zero_of_not_hasHom _ hij
    have hsumN0 : nakFinSum (fun t => nakSmul (c t) (B₂ t)) = nakZero := by
      have h0 := congrArg e.toFun hsum0
      rw [e.right_inv, endAlgIso_map_zero e] at h0; exact h0
    let q := finProdFrom hn (selectIdx P₂ idx₂)
    have hq_path : IsPath κ₂ q.1 q.2 := of_decide_eq_true (selectIdx_prop P₂ idx₂)
    have hv := congrFun (congrFun (congrFun hsumN0 q.1) q.2) hq_path
    rw [nakFinSum_val] at hv
    rw [finSum_single idx₂ _ (by
      intro t ht
      dsimp only [nakSmul, B₂]
      rw [if_neg (by
        intro heq
        apply ht
        apply selectIdx_inj P₂
        have h1 := congrArg finProdTo heq
        rw [finProdTo_from, finProdTo_from] at h1
        exact h1)]
      rw [mul_zero])] at hv
    dsimp only [nakSmul, B₂, nakZero] at hv
    rw [if_pos rfl, mul_one] at hv
    exact hv
  exact Nat.le_antisymm hle1 hle2

/-! ### Section 6: Non-Existence of Single Tilting `κ4RadSqZero → κ4Hereditary` -/

private theorem not_ext1_4B_consec_simples {k : Type} [Field k] (i : Fin 3) :
    ¬ ExtVanishes k κ4RadSqZero
      (simpleInterval κ4RadSqZero ⟨i.val, by omega⟩)
      (simpleInterval κ4RadSqZero ⟨i.val + 1, by omega⟩) 1 := by
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 =>
      exact not_extVanishes_of_obstruction
        (simpleInterval κ4RadSqZero ⟨0, by decide⟩)
        (simpleInterval κ4RadSqZero ⟨1, by decide⟩) 0
        (simpleInterval κ4RadSqZero ⟨0, by decide⟩)
        (simpleInterval κ4RadSqZero ⟨1, by decide⟩)
        rfl rfl (by decide) (by decide) (by change ¬ HasHom (projInterval κ4RadSqZero ⟨2, by decide⟩) (simpleInterval κ4RadSqZero ⟨1, by decide⟩); decide)
  | 1 =>
      exact not_extVanishes_of_obstruction
        (simpleInterval κ4RadSqZero ⟨1, by decide⟩)
        (simpleInterval κ4RadSqZero ⟨2, by decide⟩) 0
        (simpleInterval κ4RadSqZero ⟨1, by decide⟩)
        (simpleInterval κ4RadSqZero ⟨2, by decide⟩)
        rfl rfl (by decide) (by decide) (by change ¬ HasHom (projInterval κ4RadSqZero ⟨3, by decide⟩) (simpleInterval κ4RadSqZero ⟨2, by decide⟩); decide)
  | 2 =>
      exact not_extVanishes_of_obstruction
        (simpleInterval κ4RadSqZero ⟨2, by decide⟩)
        (simpleInterval κ4RadSqZero ⟨3, by decide⟩) 0
        (simpleInterval κ4RadSqZero ⟨2, by decide⟩)
        (simpleInterval κ4RadSqZero ⟨3, by decide⟩)
        rfl rfl (by decide) (by decide) trivial

private def code4B (I : Interval κ4RadSqZero) : Fin 7 :=
  if h : I.a.val = I.b.val then ⟨I.a.val, by have := I.a.isLt; omega⟩
  else ⟨4 + I.a.val, by
    have h1 := I.valid.1
    have h2 := I.valid.2
    have ha_lt := I.a.isLt
    dsimp only [κ4RadSqZero] at h2
    by_cases hlt : I.a.val < 3
    · omega
    · rw [if_neg hlt] at h2; omega⟩

private def decode4B : Fin 7 → Interval κ4RadSqZero
  | ⟨0, _⟩ => mkInt κ4RadSqZero ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
  | ⟨1, _⟩ => mkInt κ4RadSqZero ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  | ⟨2, _⟩ => mkInt κ4RadSqZero ⟨2, by decide⟩ ⟨2, by decide⟩ (by decide)
  | ⟨3, _⟩ => mkInt κ4RadSqZero ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide)
  | ⟨4, _⟩ => mkInt κ4RadSqZero ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  | ⟨5, _⟩ => mkInt κ4RadSqZero ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  | ⟨_, _⟩ => mkInt κ4RadSqZero ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)

private theorem decode4B_code4B (I : Interval κ4RadSqZero) : decode4B (code4B I) = I := by
  rcases I with ⟨⟨a, ha⟩, ⟨b, hb⟩, h1, h2⟩
  dsimp only [κ4RadSqZero] at h1 h2
  have hcas : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) ∨
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) := by
    by_cases hlt : a < 3
    · rw [if_pos hlt] at h2; omega
    · rw [if_neg hlt] at h2; omega
  rcases hcas with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private def hom4B (c₁ c₂ : Fin 7) : Bool :=
  decide (HasHom (decode4B c₂) (decode4B c₁))

private def hom4B_fast (c₁ c₂ : Fin 7) : Nat :=
  match c₁.val, c₂.val with
  | 0, 0 => 1 | 0, 4 => 1
  | 1, 1 => 1 | 1, 5 => 1
  | 2, 2 => 1 | 2, 6 => 1
  | 3, 3 => 1
  | 4, 1 => 1 | 4, 4 => 1 | 4, 5 => 1
  | 5, 2 => 1 | 5, 5 => 1 | 5, 6 => 1
  | 6, 3 => 1 | 6, 6 => 1
  | _, _ => 0

private theorem hom4B_fast_eq : ∀ c₁ c₂ : Fin 7,
    (if hom4B c₁ c₂ then 1 else 0) = hom4B_fast c₁ c₂ := by
  decide

private def homCount4B_fast (c0 c1 c2 c3 : Fin 7) : Nat :=
  (hom4B_fast c0 c0 + hom4B_fast c0 c1 + hom4B_fast c0 c2 + hom4B_fast c0 c3) +
  (hom4B_fast c1 c0 + hom4B_fast c1 c1 + hom4B_fast c1 c2 + hom4B_fast c1 c3) +
  (hom4B_fast c2 c0 + hom4B_fast c2 c1 + hom4B_fast c2 c2 + hom4B_fast c2 c3) +
  (hom4B_fast c3 c0 + hom4B_fast c3 c1 + hom4B_fast c3 c2 + hom4B_fast c3 c3)

private theorem homCount4B_eq_fast (c0 c1 c2 c3 : Fin 7) :
    let f : Fin 4 → Fin 7 := fun i => match i with
      | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨_, _⟩ => c3
    countPred (fun t : Fin (4 * 4) => hom4B (f (finProdFrom (by decide) t).1) (f (finProdFrom (by decide) t).2)) =
    homCount4B_fast c0 c1 c2 c3 := by
  dsimp only [countPred, homCount4B_fast, finProdFrom, Fin.succ]
  simp only [hom4B_fast_eq]
  change hom4B_fast c0 c0 + (hom4B_fast c0 c1 + (hom4B_fast c0 c2 + (hom4B_fast c0 c3 +
    (hom4B_fast c1 c0 + (hom4B_fast c1 c1 + (hom4B_fast c1 c2 + (hom4B_fast c1 c3 +
    (hom4B_fast c2 c0 + (hom4B_fast c2 c1 + (hom4B_fast c2 c2 + (hom4B_fast c2 c3 +
    (hom4B_fast c3 c0 + (hom4B_fast c3 c1 + (hom4B_fast c3 c2 + (hom4B_fast c3 c3 + 0))))))))))))))) = _
  omega

private def noConsecSimples (c0 c1 c2 c3 : Fin 7) : Bool :=
  let mem (x : Fin 7) : Bool := (c0 == x) || (c1 == x) || (c2 == x) || (c3 == x)
  !(mem ⟨0, by decide⟩ && mem ⟨1, by decide⟩) &&
  !(mem ⟨1, by decide⟩ && mem ⟨2, by decide⟩) &&
  !(mem ⟨2, by decide⟩ && mem ⟨3, by decide⟩)

private theorem homCount4B_fast_le_8 :
    ∀ c0 c1 c2 c3 : Fin 7,
      c0 ≠ c1 → c0 ≠ c2 → c0 ≠ c3 → c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      noConsecSimples c0 c1 c2 c3 = true →
      homCount4B_fast c0 c1 c2 c3 ≤ 8 := by
  decide

private theorem not_singleTilted_4B_4A (k : Type) [Field k] :
    ¬ SingleTilted k κ4RadSqZero κ4Hereditary := by
  rintro ⟨T, ⟨hinj, hext⟩, ⟨e⟩⟩
  have hdim := endAlgIso_dim_eq (by decide : 0 < 4) e
  have hdim4A : countPred (fun t : Fin (4 * 4) =>
      decide (IsPath κ4Hereditary (finProdFrom (by decide) t).1 (finProdFrom (by decide) t).2)) = 10 := by
    decide
  rw [hdim4A] at hdim
  let c0 := code4B (T ⟨0, by decide⟩)
  let c1 := code4B (T ⟨1, by decide⟩)
  let c2 := code4B (T ⟨2, by decide⟩)
  let c3 := code4B (T ⟨3, by decide⟩)
  have hcinj : ∀ r s : Fin 4, code4B (T r) = code4B (T s) → r = s := by
    intro r s h
    apply hinj
    rw [← decode4B_code4B (T r), ← decode4B_code4B (T s), h]
  have hno_consec : ∀ i : Fin 3,
      ¬ ((∃ r : Fin 4, code4B (T r) = ⟨i.val, by omega⟩) ∧
         (∃ s : Fin 4, code4B (T s) = ⟨i.val + 1, by omega⟩)) := by
    intro i ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    have hTr : T r = simpleInterval κ4RadSqZero ⟨i.val, by omega⟩ := by
      rw [← decode4B_code4B (T r), hr]
      rcases i with ⟨iv, hiv⟩
      match iv with | 0 => rfl | 1 => rfl | 2 => rfl
    have hTs : T s = simpleInterval κ4RadSqZero ⟨i.val + 1, by omega⟩ := by
      rw [← decode4B_code4B (T s), hs]
      rcases i with ⟨iv, hiv⟩
      match iv with | 0 => rfl | 1 => rfl | 2 => rfl
    have he := hext r s 1 (Nat.le_refl 1)
    rw [hTr, hTs] at he
    exact not_ext1_4B_consec_simples i he
  have hncs : noConsecSimples c0 c1 c2 c3 = true := by
    have hmem : ∀ (x : Fin 7), ((c0 == x) || (c1 == x) || (c2 == x) || (c3 == x)) = true →
        ∃ r : Fin 4, code4B (T r) = x := by
      intro x hx
      by_cases h0 : c0 = x
      · exact ⟨⟨0, by decide⟩, h0⟩
      · by_cases h1 : c1 = x
        · exact ⟨⟨1, by decide⟩, h1⟩
        · by_cases h2 : c2 = x
          · exact ⟨⟨2, by decide⟩, h2⟩
          · by_cases h3 : c3 = x
            · exact ⟨⟨3, by decide⟩, h3⟩
            · simp [h0, h1, h2, h3] at hx
    unfold noConsecSimples
    dsimp only
    have hpair : ∀ (x y : Fin 7),
        ¬ ((∃ r : Fin 4, code4B (T r) = x) ∧ (∃ s : Fin 4, code4B (T s) = y)) →
        (!(((c0 == x) || (c1 == x) || (c2 == x) || (c3 == x)) &&
           ((c0 == y) || (c1 == y) || (c2 == y) || (c3 == y)))) = true := by
      intro x y hno
      cases ha : ((c0 == x) || (c1 == x) || (c2 == x) || (c3 == x))
      · rfl
      · cases hb : ((c0 == y) || (c1 == y) || (c2 == y) || (c3 == y))
        · rfl
        · exact False.elim (hno ⟨hmem x ha, hmem y hb⟩)
    rw [hpair ⟨0, by decide⟩ ⟨1, by decide⟩ (hno_consec ⟨0, by decide⟩),
        hpair ⟨1, by decide⟩ ⟨2, by decide⟩ (hno_consec ⟨1, by decide⟩),
        hpair ⟨2, by decide⟩ ⟨3, by decide⟩ (hno_consec ⟨2, by decide⟩)]
    rfl
  have hle8 := homCount4B_fast_le_8 c0 c1 c2 c3
    (fun h => by have := hcinj ⟨0, by decide⟩ ⟨1, by decide⟩ h; cases this)
    (fun h => by have := hcinj ⟨0, by decide⟩ ⟨2, by decide⟩ h; cases this)
    (fun h => by have := hcinj ⟨0, by decide⟩ ⟨3, by decide⟩ h; cases this)
    (fun h => by have := hcinj ⟨1, by decide⟩ ⟨2, by decide⟩ h; cases this)
    (fun h => by have := hcinj ⟨1, by decide⟩ ⟨3, by decide⟩ h; cases this)
    (fun h => by have := hcinj ⟨2, by decide⟩ ⟨3, by decide⟩ h; cases this)
    hncs
  have heq_cnt : countPred (fun t : Fin (4 * 4) =>
      decide (HasHom (T (finProdFrom (by decide) t).2) (T (finProdFrom (by decide) t).1))) =
      homCount4B_fast c0 c1 c2 c3 := by
    rw [← homCount4B_eq_fast c0 c1 c2 c3]
    apply countPred_congr; intro t
    dsimp only [hom4B]
    have hdec : ∀ r : Fin 4, decode4B (match r with | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨_, _⟩ => c3) = T r := by
      intro r; rcases r with ⟨rv, hrv⟩
      match rv with | 0 => exact decode4B_code4B _ | 1 => exact decode4B_code4B _ | 2 => exact decode4B_code4B _ | 3 => exact decode4B_code4B _
    rw [hdec, hdec]
  have h10 : 10 ≤ 8 := by rw [← hdim, heq_cnt]; exact hle8
  omega

/-! ### Section 7: Non-Existence of Single Tilting `κ4Hereditary → κ4RadSqZero` -/

private theorem nakMul_diag_eq {k : Type} [Field k] {n : Nat} {κ : Kupisch n}
    (x y : NakElem k κ) (v : Fin n) :
    nakMul x y v v (isPath_refl κ v) = x v v (isPath_refl κ v) * y v v (isPath_refl κ v) := by
  dsimp only [nakMul]
  rw [finSum_single v _ (by
    intro m hm
    by_cases h1 : IsPath κ v m
    · rw [dif_pos h1]
      by_cases h2 : IsPath κ m v
      · exfalso; exact hm (Fin.ext (Nat.le_antisymm h2.1 h1.1))
      · rw [dif_neg h2]
    · rw [dif_neg h1])]
  rw [dif_pos (isPath_refl κ v), dif_pos (isPath_refl κ v)]

private theorem isPath_4B_le_succ {i j : Fin 4} (hij : IsPath κ4RadSqZero i j) :
    j.val ≤ i.val + 1 := by
  have h2 := hij.2
  dsimp only [κ4RadSqZero] at h2
  by_cases h : i.val < 3
  · rw [if_pos h] at h2; omega
  · rw [if_neg h] at h2; omega

private theorem nakMul_4B_rad_sq_zero {k : Type} [Field k]
    (x y : NakElem k κ4RadSqZero)
    (hx : ∀ v : Fin 4, x v v (isPath_refl κ4RadSqZero v) = 0)
    (hy : ∀ v : Fin 4, y v v (isPath_refl κ4RadSqZero v) = 0) :
    nakMul x y = nakZero := by
  funext i j hij
  dsimp only [nakMul, nakZero]
  have hlt := isPath_4B_le_succ hij
  have hterm : ∀ m : Fin 4,
      (if h1 : IsPath κ4RadSqZero i m then
        if h2 : IsPath κ4RadSqZero m j then x i m h1 * y m j h2 else 0
      else 0) = 0 := by
    intro m
    by_cases h1 : IsPath κ4RadSqZero i m
    · rw [dif_pos h1]
      by_cases h2 : IsPath κ4RadSqZero m j
      · rw [dif_pos h2]
        by_cases hmi : m = i
        · subst hmi; rw [hx m, zero_mul]
        · have hmj : m = j := Fin.ext (by
            have := h1.1; have := h2.1
            have hne : m.val ≠ i.val := fun h => hmi (Fin.ext h)
            omega)
          subst hmj; rw [hy m, mul_zero]
      · rw [dif_neg h2]
    · rw [dif_neg h1]
  rw [finSum_congr hterm]
  exact finSum_zero (fun a => zero_add a)

private theorem nakMul_4B_sandwich_rad {k : Type} [Field k]
    (u x w : NakElem k κ4RadSqZero)
    (hx : ∀ v : Fin 4, x v v (isPath_refl κ4RadSqZero v) = 0)
    (i j : Fin 4) (hij : IsPath κ4RadSqZero i j) :
    nakMul (nakMul u x) w i j hij =
      u i i (isPath_refl κ4RadSqZero i) * x i j hij * w j j (isPath_refl κ4RadSqZero j) := by
  have hlt := isPath_4B_le_succ hij
  have hux : ∀ a b (hab : IsPath κ4RadSqZero a b),
      nakMul u x a b hab = u a a (isPath_refl κ4RadSqZero a) * x a b hab := by
    intro a b hab
    have hltab := isPath_4B_le_succ hab
    dsimp only [nakMul]
    rw [finSum_single a _ (by
      intro m hm
      by_cases h1 : IsPath κ4RadSqZero a m
      · rw [dif_pos h1]
        by_cases h2 : IsPath κ4RadSqZero m b
        · rw [dif_pos h2]
          have hmb : m = b := Fin.ext (by
            have := h1.1; have := h2.1
            have hne : m.val ≠ a.val := fun h => hm (Fin.ext h)
            omega)
          subst hmb; rw [hx m, mul_zero]
        · rw [dif_neg h2]
      · rw [dif_neg h1])]
    rw [dif_pos (isPath_refl κ4RadSqZero a), dif_pos hab]
  dsimp only [nakMul]
  rw [finSum_single j _ (by
    intro m hm
    by_cases h1 : IsPath κ4RadSqZero i m
    · rw [dif_pos h1]
      by_cases h2 : IsPath κ4RadSqZero m j
      · rw [dif_pos h2]
        have hmi : m = i := Fin.ext (by
          have := h1.1; have := h2.1
          have hne : m.val ≠ j.val := fun h => hm (Fin.ext h)
          omega)
        subst hmi
        change nakMul u x m m h1 * w m j h2 = 0
        rw [hux m m h1, hx m, mul_zero, zero_mul]
      · rw [dif_neg h2]
    · rw [dif_neg h1])]
  rw [dif_pos hij, dif_pos (isPath_refl κ4RadSqZero j)]
  exact congrArg (· * w j j (isPath_refl κ4RadSqZero j)) (hux i j hij)

private theorem surj_fin4_inj (f : Fin 4 → Fin 4) (hsurj : ∀ y : Fin 4, ∃ x : Fin 4, f x = y) :
    ∀ x₁ x₂ : Fin 4, f x₁ = f x₂ → x₁ = x₂ := by
  have hcard : ∀ (a b c d : Fin 4),
      (∀ y : Fin 4, a = y ∨ b = y ∨ c = y ∨ d = y) →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    decide
  have hall : ∀ y : Fin 4,
      f ⟨0, by decide⟩ = y ∨ f ⟨1, by decide⟩ = y ∨ f ⟨2, by decide⟩ = y ∨ f ⟨3, by decide⟩ = y := by
    intro y
    rcases hsurj y with ⟨⟨xv, hxv⟩, hx⟩
    match xv with
    | 0 => exact Or.inl hx
    | 1 => exact Or.inr (Or.inl hx)
    | 2 => exact Or.inr (Or.inr (Or.inl hx))
    | 3 => exact Or.inr (Or.inr (Or.inr hx))
  rcases hcard (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (f ⟨2, by decide⟩) (f ⟨3, by decide⟩) hall with
    ⟨h01, h02, h03, h12, h13, h23⟩
  intro ⟨x1, hx1⟩ ⟨x2, hx2⟩ h
  match x1, x2 with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 2, 2 => rfl
  | 3, 3 => rfl
  | 0, 1 => exact False.elim (h01 h)
  | 0, 2 => exact False.elim (h02 h)
  | 0, 3 => exact False.elim (h03 h)
  | 1, 0 => exact False.elim (h01 h.symm)
  | 1, 2 => exact False.elim (h12 h)
  | 1, 3 => exact False.elim (h13 h)
  | 2, 0 => exact False.elim (h02 h.symm)
  | 2, 1 => exact False.elim (h12 h.symm)
  | 2, 3 => exact False.elim (h23 h)
  | 3, 0 => exact False.elim (h03 h.symm)
  | 3, 1 => exact False.elim (h13 h.symm)
  | 3, 2 => exact False.elim (h23 h.symm)

private theorem Interval.ext {n : Nat} {κ : Kupisch n} {I J : Interval κ}
    (ha : I.a = J.a) (hb : I.b = J.b) : I = J := by
  cases I; cases J; congr

private theorem not_singleTilted_4A_4B (k : Type) [Field k] :
    ¬ SingleTilted k κ4Hereditary κ4RadSqZero := by
  rintro ⟨T, ⟨_, hext⟩, ⟨e⟩⟩
  let E' : Fin 4 → EndAlg k κ4Hereditary T := fun p i j =>
    if h : i = p ∧ j = p then
      canonHom (T j) (T i) (by
        have hij : i = j := h.1.trans h.2.symm
        subst hij
        exact ⟨Nat.le_refl _, (T i).valid.1, Nat.le_refl _⟩)
    else homZero (T j) (T i)
  have hE'_val : ∀ (p i j v : Fin 4),
      (E' p i j).val v =
        if i = p ∧ j = p then
          if (T j).a.val ≤ v.val ∧ v.val ≤ (T i).b.val then 1 else 0
        else 0 := by
    intro p i j v
    dsimp only [E']
    by_cases h : i = p ∧ j = p
    · rw [dif_pos h, if_pos h]; rfl
    · rw [dif_neg h, if_neg h]; rfl
  have hE'_mul : ∀ p q : Fin 4, endMul (E' p) (E' q) = if p = q then E' p else endZero := by
    intro p q
    funext i j; apply IntervalHom.ext; intro v
    dsimp only [endMul]
    rw [homFinSum_val]
    by_cases hpq : p = q
    · subst hpq; rw [if_pos rfl]
      rw [finSum_single p _ (by
        intro l hl
        dsimp only [homComp]
        rw [hE'_val p i l v, if_neg (fun h => hl h.2), zero_mul])]
      dsimp only [homComp]
      rw [hE'_val p i p v, hE'_val p p j v, hE'_val p i j v]
      by_cases hi : i = p
      · by_cases hj : j = p
        · subst hi; subst hj
          simp only [and_self, ↓reduceIte]
          by_cases hv : (T j).a.val ≤ v.val ∧ v.val ≤ (T j).b.val
          · rw [if_pos hv, mul_one]
          · rw [if_neg hv, mul_zero]
        · simp only [hi, hj, and_false, ↓reduceIte, mul_zero]
      · simp only [hi, false_and, ↓reduceIte, zero_mul]
    · rw [if_neg hpq]
      have hz : (fun l => (homComp (E' p i l) (E' q l j)).val v) = fun _ => (0 : k) := by
        funext l; dsimp only [homComp]
        rw [hE'_val p i l v, hE'_val q l j v]
        by_cases hlp : l = p
        · subst hlp; simp only [hpq, false_and, ↓reduceIte, mul_zero]
        · rw [if_neg (fun h => hlp h.2), zero_mul]
      rw [hz]
      exact finSum_zero (fun a => zero_add a)
  have hE'_sum : endFinSum E' = endOne := by
    funext i j; apply IntervalHom.ext; intro v
    rw [endFinSum_val]
    by_cases hij : i = j
    · subst hij
      rw [finSum_single i _ (by
        intro p hp; rw [hE'_val p i i v, if_neg (fun h => hp h.1.symm)])]
      rw [hE'_val i i i v, if_pos ⟨rfl, rfl⟩]
      dsimp only [endOne]; rw [dif_pos rfl]; rfl
    · rw [finSum_congr (fun p => by
        rw [hE'_val p i j v, if_neg (fun h => hij (h.1.trans h.2.symm))])]
      rw [finSum_zero (fun a => zero_add a)]
      dsimp only [endOne]; rw [dif_neg hij]; rfl
  have hE'_ne0 : ∀ p : Fin 4, E' p ≠ endZero := by
    intro p h
    have hv := congrArg (fun f => (f p p).val (T p).a) h
    rw [hE'_val p p p (T p).a, if_pos ⟨rfl, rfl⟩, if_pos ⟨Nat.le_refl _, (T p).valid.1⟩] at hv
    exact field_zero_ne_one hv.symm
  let u : Fin 4 → NakElem k κ4RadSqZero := fun p => e.toFun (E' p)
  let d : Fin 4 → Fin 4 → k := fun p v => u p v v (isPath_refl κ4RadSqZero v)
  have hu_mul : ∀ p q : Fin 4, nakMul (u p) (u q) = if p = q then u p else nakZero := by
    intro p q
    dsimp only [u]
    rw [← e.map_mul, hE'_mul]
    by_cases hpq : p = q
    · rw [if_pos hpq, if_pos hpq]
    · rw [if_neg hpq, if_neg hpq, endAlgIso_map_zero e]
  have hd_idem : ∀ p v : Fin 4, d p v = 0 ∨ d p v = 1 := by
    intro p v
    have hm := congrFun (congrFun (congrFun (hu_mul p p) v) v) (isPath_refl κ4RadSqZero v)
    rw [if_pos rfl, nakMul_diag_eq] at hm
    by_cases h0 : d p v = 0
    · exact Or.inl h0
    · right
      have h1 := congrArg ((d p v)⁻¹ * ·) hm
      rw [← mul_assoc, field_inv_mul_cancel h0, one_mul] at h1
      exact h1
  have hd_orth : ∀ p q v : Fin 4, p ≠ q → d p v * d q v = 0 := by
    intro p q v hpq
    have hm := congrFun (congrFun (congrFun (hu_mul p q) v) v) (isPath_refl κ4RadSqZero v)
    rw [if_neg hpq, nakMul_diag_eq] at hm
    exact hm
  have hd_sum : ∀ v : Fin 4, finSum (fun p => d p v) = 1 := by
    intro v
    have hs := congrArg e.toFun hE'_sum
    rw [e.map_one, endAlgIso_map_finSum e] at hs
    have hv := congrFun (congrFun (congrFun hs v) v) (isPath_refl κ4RadSqZero v)
    rw [nakFinSum_val] at hv
    dsimp only [nakOne] at hv
    rw [if_pos rfl] at hv
    exact hv
  have hd_nonempty : ∀ p : Fin 4, ∃ v : Fin 4, d p v = 1 := by
    intro p
    apply Classical.byContradiction; intro hno
    have hall0 : ∀ v : Fin 4, d p v = 0 := by
      intro v
      rcases hd_idem p v with h0 | h1
      · exact h0
      · exact False.elim (hno ⟨v, h1⟩)
    have hu0 : u p = nakZero := by
      have hsq := hu_mul p p
      rw [if_pos rfl] at hsq
      rw [← hsq]
      exact nakMul_4B_rad_sq_zero (u p) (u p) hall0 hall0
    apply hE'_ne0 p
    have := congrArg e.invFun hu0
    dsimp only [u] at this
    rw [e.left_inv, endAlgIso_inv_zero e] at this
    exact this
  have huniq_v : ∀ v : Fin 4, ∃ p : Fin 4, d p v = 1 ∧ ∀ q : Fin 4, q ≠ p → d q v = 0 := by
    intro v
    have hex : ∃ p : Fin 4, d p v = 1 := by
      apply Classical.byContradiction; intro hno
      have hall0 : ∀ p : Fin 4, d p v = 0 := by
        intro p
        rcases hd_idem p v with h0 | h1
        · exact h0
        · exact False.elim (hno ⟨p, h1⟩)
      have hs := hd_sum v
      rw [finSum_congr hall0, finSum_zero (fun a => zero_add a)] at hs
      exact field_zero_ne_one hs
    rcases hex with ⟨p, hp⟩
    refine ⟨p, hp, ?_⟩
    intro q hqp
    have ho := hd_orth p q v hqp.symm
    rw [hp, one_mul] at ho
    exact ho
  let τ : Fin 4 → Fin 4 := fun v => Classical.choose (huniq_v v)
  have hτ_one : ∀ v : Fin 4, d (τ v) v = 1 := fun v => (Classical.choose_spec (huniq_v v)).1
  have hτ_zero : ∀ v q : Fin 4, q ≠ τ v → d q v = 0 := fun v => (Classical.choose_spec (huniq_v v)).2
  have hτ_surj : ∀ p : Fin 4, ∃ v : Fin 4, τ v = p := by
    intro p
    rcases hd_nonempty p with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    apply Classical.byContradiction; intro hne
    have h0 := hτ_zero v p (Ne.symm hne)
    rw [hv] at h0
    exact field_zero_ne_one h0.symm
  have hτ_inj : ∀ v₁ v₂ : Fin 4, τ v₁ = τ v₂ → v₁ = v₂ := surj_fin4_inj τ hτ_surj
  have hd_kronecker : ∀ v w : Fin 4, d (τ v) w = if w = v then 1 else 0 := by
    intro v w
    by_cases h : w = v
    · subst h; rw [if_pos rfl]; exact hτ_one w
    · rw [if_neg h]; exact hτ_zero w (τ v) (fun heq => h (hτ_inj w v heq.symm))
  have hE'_sandwich : ∀ (p q : Fin 4) (f : EndAlg k κ4Hereditary T) (i j : Fin 4),
      endMul (endMul (E' p) f) (E' q) i j = if hi : i = p then if hj : j = q then f i j else homZero (T j) (T i) else homZero (T j) (T i) := by
    intro p q f i j
    apply IntervalHom.ext; intro v
    dsimp only [endMul]
    rw [homFinSum_val]
    by_cases hj : j = q
    · subst hj
      rw [finSum_single j _ (by
        intro l hl; dsimp only [homComp]
        rw [hE'_val j l j v, if_neg (fun h => hl h.1), mul_zero])]
      dsimp only [homComp]
      rw [homFinSum_val]
      by_cases hi : i = p
      · subst hi
        rw [dif_pos rfl, dif_pos rfl]
        rw [finSum_single i _ (by
          intro l hl; dsimp only [homComp]
          rw [hE'_val i i l v, if_neg (fun h => hl h.2), zero_mul])]
        dsimp only [homComp]
        rw [hE'_val i i i v, hE'_val j j j v]
        simp only [and_self, ↓reduceIte]
        by_cases hvi : (T i).a.val ≤ v.val ∧ v.val ≤ (T i).b.val
        · rw [if_pos hvi, one_mul]
          by_cases hvj : (T j).a.val ≤ v.val ∧ v.val ≤ (T j).b.val
          · rw [if_pos hvj, mul_one]
          · rw [if_neg hvj, mul_zero]
            exact ((f i j).zero_outside_src v hvj).symm
        · rw [if_neg hvi, zero_mul, zero_mul]
          exact ((f i j).zero_outside_dst v hvi).symm
      · rw [dif_neg hi]
        have hterm : ∀ l : Fin 4, (E' p i l).val v * (f l j).val v = 0 := by
          intro l; rw [hE'_val p i l v, if_neg (fun h => hi h.1), zero_mul]
        dsimp only
        rw [finSum_congr hterm, finSum_zero (fun a => zero_add a), zero_mul]; rfl
    · have hterm : ∀ l : Fin 4, (homComp (homFinSum (fun r => homComp (E' p i r) (f r l))) (E' q l j)).val v = 0 := by
        intro l; dsimp only [homComp]; rw [hE'_val q l j v, if_neg (fun h => hj h.2), mul_zero]
      rw [finSum_congr hterm, finSum_zero (fun a => zero_add a)]
      by_cases hi : i = p
      · rw [dif_pos hi, dif_neg hj]; rfl
      · rw [dif_neg hi]; rfl
  have harrow : ∀ v : Fin 3, HasHom (T (τ ⟨v.val + 1, by omega⟩)) (T (τ ⟨v.val, by omega⟩)) := by
    intro v
    let v0 : Fin 4 := ⟨v.val, by omega⟩
    let v1 : Fin 4 := ⟨v.val + 1, by omega⟩
    let x : NakElem k κ4RadSqZero := fun a b _ => if a = v0 ∧ b = v1 then 1 else 0
    have hx_rad : ∀ w : Fin 4, x w w (isPath_refl κ4RadSqZero w) = 0 := by
      intro w; dsimp only [x]
      rw [if_neg (fun h => by have := congrArg Fin.val (h.1.symm.trans h.2); dsimp only [v0, v1] at this; omega)]
    have hsand : nakMul (nakMul (u (τ v0)) x) (u (τ v1)) = x := by
      funext a b hab
      rw [nakMul_4B_sandwich_rad (u (τ v0)) x (u (τ v1)) hx_rad a b hab]
      change d (τ v0) a * x a b hab * d (τ v1) b = x a b hab
      rw [hd_kronecker v0 a, hd_kronecker v1 b]
      dsimp only [x]
      by_cases h : a = v0 ∧ b = v1
      · rw [if_pos h.1, if_pos h.2, if_pos h, one_mul, mul_one]
      · rw [if_neg h, mul_zero, zero_mul]
    let f := e.invFun x
    have hf_sand : endMul (endMul (E' (τ v0)) f) (E' (τ v1)) = f := by
      have h1 := congrArg e.invFun hsand
      have h2 : e.toFun (endMul (endMul (E' (τ v0)) f) (E' (τ v1))) =
          nakMul (nakMul (u (τ v0)) x) (u (τ v1)) := by
        rw [e.map_mul, e.map_mul]; dsimp only [u, f]; rw [e.right_inv]
      rw [← h2, e.left_inv] at h1
      exact h1
    apply Classical.byContradiction; intro hno
    have hf0 : f = endZero := by
      funext i j
      rw [← hf_sand, hE'_sandwich (τ v0) (τ v1) f i j]
      by_cases hi : i = τ v0
      · rw [dif_pos hi]
        by_cases hj : j = τ v1
        · rw [dif_pos hj]; subst hi; subst hj
          exact intervalHom_zero_of_not_hasHom _ hno
        · rw [dif_neg hj]; rfl
      · rw [dif_neg hi]; rfl
    have hx0 : x = nakZero := by
      have := congrArg e.toFun hf0
      dsimp only [f] at this
      rw [e.right_inv, endAlgIso_map_zero e] at this
      exact this
    have hp01 : IsPath κ4RadSqZero v0 v1 := by
      dsimp only [IsPath, v0, v1, κ4RadSqZero]
      have hv := v.isLt
      rw [if_pos hv]; omega
    have hv := congrFun (congrFun (congrFun hx0 v0) v1) hp01
    dsimp only [x, nakZero] at hv
    rw [if_pos ⟨rfl, rfl⟩] at hv
    exact field_zero_ne_one hv.symm
  have hno2 : ∀ (v w : Fin 4), v.val + 2 ≤ w.val → ¬ HasHom (T (τ w)) (T (τ v)) := by
    intro v w hvw hhom
    let f : EndAlg k κ4Hereditary T := fun i j =>
      if h : i = τ v ∧ j = τ w then
        canonHom (T j) (T i) (by rcases h with ⟨rfl, rfl⟩; exact hhom)
      else homZero (T j) (T i)
    have hf_sand : endMul (endMul (E' (τ v)) f) (E' (τ w)) = f := by
      funext i j
      rw [hE'_sandwich (τ v) (τ w) f i j]
      by_cases hi : i = τ v
      · rw [dif_pos hi]
        by_cases hj : j = τ w
        · rw [dif_pos hj]
        · rw [dif_neg hj]; dsimp only [f]; rw [dif_neg (fun h => hj h.2)]
      · rw [dif_neg hi]; dsimp only [f]; rw [dif_neg (fun h => hi h.1)]
    let y := e.toFun f
    have hy_sand : nakMul (nakMul (u (τ v)) y) (u (τ w)) = y := by
      have := congrArg e.toFun hf_sand
      rw [e.map_mul, e.map_mul] at this
      exact this
    have hy_rad : ∀ a : Fin 4, y a a (isPath_refl κ4RadSqZero a) = 0 := by
      intro a
      have := congrFun (congrFun (congrFun hy_sand a) a) (isPath_refl κ4RadSqZero a)
      rw [nakMul_diag_eq, nakMul_diag_eq] at this
      change d (τ v) a * y a a (isPath_refl κ4RadSqZero a) * d (τ w) a = y a a (isPath_refl κ4RadSqZero a) at this
      rw [hd_kronecker v a, hd_kronecker w a] at this
      by_cases hav : a = v
      · subst hav
        rw [if_pos rfl, if_neg (by intro h; have := congrArg Fin.val h; omega), mul_zero] at this
        exact this.symm
      · rw [if_neg hav, zero_mul, zero_mul] at this
        exact this.symm
    have hy0 : y = nakZero := by
      funext a b hab
      have := congrFun (congrFun (congrFun hy_sand a) b) hab
      rw [nakMul_4B_sandwich_rad (u (τ v)) y (u (τ w)) hy_rad a b hab] at this
      change d (τ v) a * y a b hab * d (τ w) b = y a b hab at this
      rw [hd_kronecker v a, hd_kronecker w b] at this
      by_cases ha : a = v
      · by_cases hb : b = w
        · subst ha; subst hb
          exfalso
          have hlt := isPath_4B_le_succ hab
          omega
        · rw [if_neg hb, mul_zero] at this; exact this.symm
      · rw [if_neg ha, zero_mul, zero_mul] at this; exact this.symm
    have hf0 : f = endZero := by
      have := congrArg e.invFun hy0
      dsimp only [y] at this
      rw [e.left_inv, endAlgIso_inv_zero e] at this
      exact this
    have hv := congrArg (fun g => (g (τ v) (τ w)).val (T (τ w)).a) hf0
    dsimp only [f, endZero, homZero] at hv
    rw [dif_pos ⟨rfl, rfl⟩] at hv
    dsimp only [canonHom] at hv
    rw [if_pos ⟨Nat.le_refl _, hhom.2.1⟩] at hv
    exact field_zero_ne_one hv.symm
  let p0 := τ ⟨0, by decide⟩
  let p1 := τ ⟨1, by decide⟩
  let p2 := τ ⟨2, by decide⟩
  let p3 := τ ⟨3, by decide⟩
  have h01 : HasHom (T p1) (T p0) := harrow ⟨0, by decide⟩
  have h12 : HasHom (T p2) (T p1) := harrow ⟨1, by decide⟩
  have h23 : HasHom (T p3) (T p2) := harrow ⟨2, by decide⟩
  have hn02 : ¬ HasHom (T p2) (T p0) := hno2 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hn13 : ¬ HasHom (T p3) (T p1) := hno2 ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  have hb0_lt_a2 : (T p0).b.val + 1 ≤ (T p2).a.val := by
    apply Classical.byContradiction; intro hlt
    exact hn02 ⟨Nat.le_trans h01.1 h12.1, by omega, Nat.le_trans h01.2.2 h12.2.2⟩
  have hb1_lt_a3 : (T p1).b.val + 1 ≤ (T p3).a.val := by
    apply Classical.byContradiction; intro hlt
    exact hn13 ⟨Nat.le_trans h12.1 h23.1, by omega, Nat.le_trans h12.2.2 h23.2.2⟩
  have hstep_ext : ∀ (r s : Fin 4), (T r).b.val + 1 = (T s).a.val → False := by
    intro r s heq
    have hlt4 : (T r).b.val + 1 < (T r).a.val + κ4Hereditary.c (T r).a := by
      dsimp only [κ4Hereditary]; have := (T s).a.isLt; omega
    let K1 : Interval κ4Hereditary := projInterval κ4Hereditary ⟨(T r).b.val + 1, by have := (T s).a.isLt; omega⟩
    have hsyz : syzygy κ4Hereditary (T r) = some K1 := by
      unfold syzygy
      rw [dif_pos hlt4]
      dsimp only
      congr 1
      apply Interval.ext
      · rfl
      · apply Fin.ext; dsimp only [K1, projInterval, κ4Hereditary]; omega
    have h1 : HasHom (projInterval κ4Hereditary K1.a) (T s) := by
      dsimp only [HasHom, K1, projInterval, κ4Hereditary]
      have := (T s).valid.1; have := (T s).b.isLt
      exact ⟨by omega, by omega, by omega⟩
    have h0 : ¬ HasHom (projInterval κ4Hereditary (T r).a) (T s) := by
      intro hh
      dsimp only [HasHom, projInterval] at hh
      have := (T r).valid.1
      omega
    have hnone : syzygy κ4Hereditary K1 = none := by
      unfold syzygy; rw [dif_neg]; dsimp only [K1, projInterval, κ4Hereditary]; omega
    exact not_extVanishes_of_obstruction (T r) (T s) 0 (T r) K1 rfl hsyz h1 h0 (by rw [hnone]; trivial) (hext r s 1 (Nat.le_refl 1))
  by_cases hcase1 : (T p0).b.val + 1 = (T p2).a.val
  · exact hstep_ext p0 p2 hcase1
  · by_cases hcase2 : (T p1).b.val + 1 = (T p3).a.val
    · exact hstep_ext p1 p3 hcase2
    · have ha3_lt : (T p3).a.val < 4 := (T p3).a.isLt
      have h1 := h12.2.1
      omega

/-! ### Section 8: Global Dimension Separation and Final Assembly -/

private theorem ext_vanishes_4A_ge2 {k : Type} [Field k]
    (I J : Interval κ4Hereditary) (d : Nat) (hd : 2 ≤ d) :
    ExtVanishes k κ4Hereditary I J d := by
  cases d with
  | zero => omega
  | succ d' =>
      apply extVanishes_of_criteria
      have hsyz2 : ∀ K : Interval κ4Hereditary, syzygyIter κ4Hereditary K 1 = none ∨
          (∃ p : Fin 4, syzygyIter κ4Hereditary K 1 = some (projInterval κ4Hereditary p)) := by
        intro K
        dsimp only [syzygyIter, syzygy]
        by_cases hlt : K.b.val + 1 < K.a.val + κ4Hereditary.c K.a
        · rw [dif_pos hlt]; right
          refine ⟨⟨K.b.val + 1, Nat.lt_of_lt_of_le hlt (κ4Hereditary.bound K.a)⟩, ?_⟩
          congr 1
          apply Interval.ext
          · rfl
          · apply Fin.ext; dsimp only [projInterval, κ4Hereditary]; omega
        · rw [dif_neg hlt]; left; rfl
      have hproj_syz : ∀ p : Fin 4, syzygy κ4Hereditary (projInterval κ4Hereditary p) = none := by
        intro p; unfold syzygy; rw [dif_neg]; dsimp only [projInterval, κ4Hereditary]; omega
      cases d' with
      | zero => omega
      | succ d'' =>
          cases d'' with
          | zero =>
              unfold extCritBool
              rcases hsyz2 I with hnone | ⟨p, hp⟩
              · rw [hnone]
              · rw [hp]; dsimp only; rw [hproj_syz p]
          | succ m =>
              have hnone2 : ∀ t : Nat, syzygyIter κ4Hereditary I (t + 2) = none := by
                intro t
                induction t with
                | zero =>
                    dsimp only [syzygyIter]
                    rcases hsyz2 I with hnone | ⟨p, hp⟩
                    · dsimp only [syzygyIter] at hnone; rw [hnone]
                    · dsimp only [syzygyIter] at hp; rw [hp]; exact hproj_syz p
                | succ t ih =>
                    rw [show t + 1 + 2 = (t + 2) + 1 by omega]
                    dsimp only [syzygyIter] at ih ⊢
                    rw [ih]
              unfold extCritBool
              rw [hnone2 m]

private theorem not_ext3_4B_S0_S3 {k : Type} [Field k] :
    ¬ ExtVanishes k κ4RadSqZero
      (simpleInterval κ4RadSqZero ⟨0, by decide⟩)
      (simpleInterval κ4RadSqZero ⟨3, by decide⟩) 3 := by
  exact not_extVanishes_of_obstruction
    (simpleInterval κ4RadSqZero ⟨0, by decide⟩)
    (simpleInterval κ4RadSqZero ⟨3, by decide⟩)
    2
    (simpleInterval κ4RadSqZero ⟨2, by decide⟩)
    (simpleInterval κ4RadSqZero ⟨3, by decide⟩)
    rfl rfl (by decide) (by decide) trivial

private theorem iteratedTilted_4A_4B (k : Type) [Field k] :
    IteratedTilted k κ4Hereditary κ4RadSqZero :=
  IteratedTilted.step (singleTilted_4A_4C k)
    (IteratedTilted.step (singleTilted_4C_4B k) (IteratedTilted.refl κ4RadSqZero))

private theorem iteratedTilted_4B_4A (k : Type) [Field k] :
    IteratedTilted k κ4RadSqZero κ4Hereditary :=
  IteratedTilted.step (singleTilted_4B_4C k)
    (IteratedTilted.step (singleTilted_4C_4A k) (IteratedTilted.refl κ4Hereditary))

private theorem main_proved :
    ∀ (k : Type) [Field k],
      (∀ {n : Nat} (κ : Kupisch n) (x y z : NakElem k κ),
        nakMul (nakMul x y) z = nakMul x (nakMul y z) ∧
        nakMul nakOne x = x ∧
        nakMul x nakOne = x ∧
        nakAdd x nakZero = x) ∧
      (∀ {n : Nat} (κ : Kupisch n), SingleTilted k κ κ) ∧
      (SingleTilted k κ3Hereditary κ3RadSqZero ∧
        SingleTilted k κ3RadSqZero κ3Hereditary) ∧
      (SingleTilted k κ4Hereditary κ4Mid ∧
        SingleTilted k κ4Mid κ4RadSqZero ∧
        SingleTilted k κ4RadSqZero κ4Mid ∧
        SingleTilted k κ4Mid κ4Hereditary) ∧
      (IteratedTilted k κ4Hereditary κ4RadSqZero ∧
        IteratedTilted k κ4RadSqZero κ4Hereditary) ∧
      (¬ SingleTilted k κ4Hereditary κ4RadSqZero ∧
        ¬ SingleTilted k κ4RadSqZero κ4Hereditary ∧
        ¬ SymSingleTilted k κ4Hereditary κ4RadSqZero) ∧
      (¬ (∀ κ₁ κ₂ κ₃ : Kupisch 4,
            SingleTilted k κ₁ κ₂ → SingleTilted k κ₂ κ₃ → SingleTilted k κ₁ κ₃) ∧
        ¬ (∀ κ₁ κ₂ κ₃ : Kupisch 4,
            SymSingleTilted k κ₁ κ₂ → SymSingleTilted k κ₂ κ₃ → SymSingleTilted k κ₁ κ₃)) ∧
      ((∀ (I J : Interval κ4Hereditary) (d : Nat), 2 ≤ d → ExtVanishes k κ4Hereditary I J d) ∧
        ¬ ExtVanishes k κ4RadSqZero
            (simpleInterval κ4RadSqZero ⟨0, by decide⟩)
            (simpleInterval κ4RadSqZero ⟨3, by decide⟩) 3) := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n κ x y z
    exact ⟨nakMul_assoc x y z, one_nakMul x, nakMul_one x, nakAdd_zero x⟩
  · intro n κ
    exact singleTilted_refl κ
  · exact ⟨singleTilted_3A_3B k, singleTilted_3B_3A k⟩
  · exact ⟨singleTilted_4A_4C k, singleTilted_4C_4B k, singleTilted_4B_4C k, singleTilted_4C_4A k⟩
  · exact ⟨iteratedTilted_4A_4B k, iteratedTilted_4B_4A k⟩
  · refine ⟨not_singleTilted_4A_4B k, not_singleTilted_4B_4A k, ?_⟩
    rintro (h | h)
    · exact not_singleTilted_4A_4B k h
    · exact not_singleTilted_4B_4A k h
  · refine ⟨?_, ?_⟩
    · intro htrans
      exact not_singleTilted_4A_4B k (htrans κ4Hereditary κ4Mid κ4RadSqZero
        (singleTilted_4A_4C k) (singleTilted_4C_4B k))
    · intro htrans
      have hsym := htrans κ4Hereditary κ4Mid κ4RadSqZero
        (Or.inl (singleTilted_4A_4C k)) (Or.inl (singleTilted_4C_4B k))
      rcases hsym with h | h
      · exact not_singleTilted_4A_4B k h
      · exact not_singleTilted_4B_4A k h
  · exact ⟨fun I J d hd => ext_vanishes_4A_ge2 I J d hd, not_ext3_4B_S0_S3⟩

end OMA.S_mo_279537

theorem OMA.solution : type_of% @OMA.S_mo_279537.main :=
  OMA.S_mo_279537.main_proved
