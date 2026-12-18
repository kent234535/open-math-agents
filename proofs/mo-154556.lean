import OMAStatements.S_mo_154556

open OMA.S_mo_154556

/-! ## Section 1: Core Arithmetic, `finSumNat`, `listProd`, and Master Ratio Lemmas -/

private theorem finSumNat_zero : ∀ (n : Nat), finSumNat (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | n + 1 => by
    dsimp [finSumNat]
    rw [finSumNat_zero n]

private theorem finSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSumNat f = finSumNat g := by
  have heq : f = g := funext h
  rw [heq]

private theorem finSumNat_add : ∀ {n : Nat} (f g : Fin n → Nat),
    finSumNat (fun i => f i + g i) = finSumNat f + finSumNat g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    dsimp [finSumNat]
    rw [finSumNat_add (fun i => f i.succ) (fun i => g i.succ)]
    omega

private theorem finSumNat_mono : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → finSumNat f ≤ finSumNat g
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, f, g, h => by
    dsimp [finSumNat]
    have h0 := h 0
    have ht := finSumNat_mono (fun i => h i.succ)
    omega

private theorem finSumNat_ge_at : ∀ {n : Nat} (f : Fin n → Nat) (i : Fin n), f i ≤ finSumNat f
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i => by
    dsimp [finSumNat]
    cases i using Fin.cases with
    | zero => omega
    | succ j =>
      have ht := finSumNat_ge_at (fun k => f k.succ) j
      omega

private theorem finSumNat_single : ∀ {n : Nat} (i : Fin n) (v : Nat),
    finSumNat (fun k : Fin n => if k = i then v else 0) = v
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, v => by
    dsimp [finSumNat]
    cases i using Fin.cases with
    | zero =>
      have h1 : (fun k : Fin n => if k.succ = (0 : Fin (n + 1)) then v else 0) = (fun _ => 0) := by
        funext k
        have hne : k.succ ≠ (0 : Fin (n + 1)) := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        rw [if_neg hne]
      rw [if_pos rfl, h1, finSumNat_zero, Nat.add_zero]
    | succ j =>
      have h0 : (0 : Fin (n + 1)) ≠ j.succ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have h1 : (fun k : Fin n => if k.succ = j.succ then v else 0) =
          (fun k : Fin n => if k = j then v else 0) := by
        funext k
        by_cases hk : k = j
        · subst hk; rw [if_pos rfl, if_pos rfl]
        · have hne : k.succ ≠ j.succ := fun h => hk (Fin.succ_inj.mp h)
          rw [if_neg hne, if_neg hk]
      rw [if_neg h0, h1, finSumNat_single j v, Nat.zero_add]

private theorem finSumNat_indicator_val {n : Nat} (i : Fin n) (v : Nat) :
    finSumNat (fun k : Fin n => if k.1 = i.1 then v else 0) = v := by
  have h : (fun k : Fin n => if k.1 = i.1 then v else 0) =
      (fun k : Fin n => if k = i then v else 0) := by
    funext k
    by_cases hk : k = i
    · subst hk; rw [if_pos rfl, if_pos rfl]
    · have hne : k.1 ≠ i.1 := fun h => hk (Fin.ext h)
      rw [if_neg hne, if_neg hk]
  rw [h, finSumNat_single]

private theorem finSumNat_range_lt : ∀ (n a b : Nat),
    a ≤ b → b ≤ n →
    finSumNat (fun k : Fin n => if a ≤ k.1 ∧ k.1 < b then 1 else 0) = b - a := by
  intro n
  induction n with
  | zero =>
    intro a b hab hbn
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | succ n ih =>
    intro a b hab hbn
    dsimp [finSumNat]
    cases a with
    | zero =>
      cases b with
      | zero =>
        simp [finSumNat_zero]
      | succ b' =>
        have htail : (fun i : Fin n => if 0 ≤ i.1 + 1 ∧ i.1 + 1 < b' + 1 then 1 else 0) =
            (fun i : Fin n => if 0 ≤ i.1 ∧ i.1 < b' then 1 else 0) := by
          funext i
          by_cases hi : i.1 < b'
          · rw [if_pos (by omega), if_pos (by omega)]
          · rw [if_neg (by omega), if_neg (by omega)]
        rw [htail, ih 0 b' (by omega) (by omega)]
        simp only [Nat.le_refl, Nat.zero_lt_succ, and_self, ite_true]
        omega
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have htail : (fun i : Fin n => if a' + 1 ≤ i.1 + 1 ∧ i.1 + 1 < b' + 1 then 1 else 0) =
            (fun i : Fin n => if a' ≤ i.1 ∧ i.1 < b' then 1 else 0) := by
          funext i
          by_cases hi : a' ≤ i.1 ∧ i.1 < b'
          · rw [if_pos (by omega), if_pos hi]
          · rw [if_neg (by omega), if_neg hi]
        rw [htail, ih a' b' (by omega) (by omega)]
        have hzero : (if a' + 1 ≤ (0 : Fin (n + 1)).1 ∧ (0 : Fin (n + 1)).1 < b' + 1 then 1 else 0) = 0 :=
          if_neg (by dsimp; omega)
        change (if a' + 1 ≤ (0 : Fin (n + 1)).1 ∧ (0 : Fin (n + 1)).1 < b' + 1 then 1 else 0) + (b' - a') = b' + 1 - (a' + 1)
        rw [hzero]; omega

private theorem finSumNat_range_le (n a b : Nat) (hab : a ≤ b) (hbn : b < n) :
    finSumNat (fun k : Fin n => if a ≤ k.1 ∧ k.1 ≤ b then 1 else 0) = b + 1 - a := by
  have h : (fun k : Fin n => if a ≤ k.1 ∧ k.1 ≤ b then 1 else 0) =
      (fun k : Fin n => if a ≤ k.1 ∧ k.1 < b + 1 then 1 else 0) := by
    funext k
    by_cases hk : a ≤ k.1 ∧ k.1 ≤ b
    · rw [if_pos hk, if_pos (by omega)]
    · rw [if_neg hk, if_neg (by omega)]
  rw [h, finSumNat_range_lt n a (b + 1) (by omega) (by omega)]

private theorem finSumNat_scale : ∀ {n : Nat} (s : Nat) (f : Fin n → Nat),
    finSumNat (fun i => s * f i) = s * finSumNat f
  | 0, _, _ => (Nat.mul_zero _).symm
  | _ + 1, s, f => by
    dsimp [finSumNat]
    rw [finSumNat_scale s (fun i => f i.succ), Nat.mul_add]

private theorem finSumNat_pos_iff : ∀ {n : Nat} (f : Fin n → Nat),
    0 < finSumNat f ↔ ∃ i : Fin n, 0 < f i
  | 0, f => ⟨fun h => by dsimp [finSumNat] at h; omega, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | _ + 1, f => by
    dsimp [finSumNat]
    constructor
    · intro h
      by_cases h0 : 0 < f 0
      · exact ⟨0, h0⟩
      · have ht : 0 < finSumNat (fun i => f i.succ) := by omega
        rcases (finSumNat_pos_iff (fun i => f i.succ)).mp ht with ⟨j, hj⟩
        exact ⟨j.succ, hj⟩
    · rintro ⟨i, hi⟩
      have hge := finSumNat_ge_at f i
      dsimp [finSumNat] at hge
      omega

private theorem corootEval_one {n : Nat} (c : Coroot n) :
    corootEval c (fun _ => 1) = finSumNat c := by
  dsimp [corootEval]
  exact finSumNat_congr (fun i => Nat.mul_one (c i))

private theorem corootEval_succ {n : Nat} (c : Coroot n) (m : Fin n → Nat) :
    corootEval c (fun i => m i + 1) = corootEval c m + finSumNat c := by
  dsimp [corootEval]
  have h : (fun i => c i * (m i + 1)) = (fun i => c i * m i + c i) := by
    funext i; rw [Nat.mul_add, Nat.mul_one]
  rw [h, finSumNat_add]

private theorem corootEval_mono {n : Nat} (c : Coroot n) {w₁ w₂ : Fin n → Nat}
    (h : ∀ i, w₁ i ≤ w₂ i) : corootEval c w₁ ≤ corootEval c w₂ :=
  finSumNat_mono (fun i => Nat.mul_le_mul_left (c i) (h i))

private theorem corootEval_pos {n : Nat} (c : Coroot n) (w : Fin n → Nat)
    (hc : ∃ i, 0 < c i) (hw : ∀ i, 0 < w i) : 0 < corootEval c w := by
  rcases hc with ⟨i, hi⟩
  have h1 : c i * w i ≤ corootEval c w := finSumNat_ge_at (fun j => c j * w j) i
  have h2 : 0 < c i * w i := Nat.mul_pos hi (hw i)
  omega

private theorem listProd_append : ∀ (l₁ l₂ : List Nat),
    listProd (l₁ ++ l₂) = listProd l₁ * listProd l₂
  | [], l₂ => by dsimp [listProd]; omega
  | a :: l₁, l₂ => by
    dsimp [listProd]
    rw [listProd_append l₁ l₂, Nat.mul_assoc]

private theorem listProd_pos : ∀ (l : List Nat), (∀ a ∈ l, 0 < a) → 0 < listProd l
  | [], _ => Nat.zero_lt_one
  | a :: l, h => by
    dsimp [listProd]
    exact Nat.mul_pos (h a (List.Mem.head _)) (listProd_pos l (fun x hx => h x (List.Mem.tail _ hx)))

private theorem listProd_map_le {α : Type} : ∀ (l : List α) (f g : α → Nat),
    (∀ x ∈ l, f x ≤ g x) → listProd (l.map f) ≤ listProd (l.map g)
  | [], _, _, _ => Nat.le_refl 1
  | a :: l, f, g, h => by
    simp only [List.map_cons, listProd]
    exact Nat.mul_le_mul (h a (List.Mem.head _))
      (listProd_map_le l f g (fun x hx => h x (List.Mem.tail _ hx)))

private theorem listProd_map_lt {α : Type} : ∀ (l : List α) (f g : α → Nat),
    (∀ x ∈ l, 0 < f x) → (∀ x ∈ l, f x ≤ g x) → (∃ x ∈ l, f x < g x) →
    listProd (l.map f) < listProd (l.map g)
  | [], _, _, _, _, ⟨_, hmem, _⟩ => nomatch hmem
  | a :: l, f, g, hpos, hle, ⟨x, hx, hlt⟩ => by
    simp only [List.map_cons, listProd]
    cases hx with
    | head =>
      have htail_le := listProd_map_le l f g (fun y hy => hle y (List.Mem.tail _ hy))
      have htail_pos : 0 < listProd (l.map f) :=
        listProd_pos _ (fun y hy => by
          rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          exact hpos z (List.Mem.tail _ hz))
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt htail_pos)
        (Nat.mul_le_mul_left (g a) htail_le)
    | tail _ hmem =>
      have ha_le := hle a (List.Mem.head _)
      have ha_pos := hpos a (List.Mem.head _)
      have htail_lt := listProd_map_lt l f g
        (fun y hy => hpos y (List.Mem.tail _ hy))
        (fun y hy => hle y (List.Mem.tail _ hy))
        ⟨x, hmem, hlt⟩
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left htail_lt ha_pos)
        (Nat.mul_le_mul_right (listProd (l.map g)) ha_le)

private theorem listProd_filter_eq {α : Type} : ∀ (L : List α) (p : α → Bool) (f g : α → Nat),
    (∀ x ∈ L, p x = false → g x = f x) →
    listProd ((L.filter p).map f) * listProd (L.map g) =
    listProd ((L.filter p).map g) * listProd (L.map f)
  | [], _, _, _, _ => rfl
  | a :: L, p, f, g, hout => by
    have ih := listProd_filter_eq L p f g (fun x hx => hout x (List.Mem.tail _ hx))
    cases hp : p a with
    | true =>
      simp only [List.filter_cons_of_pos hp, List.map_cons, listProd]
      have hL : f a * listProd ((L.filter p).map f) * (g a * listProd (L.map g)) =
          f a * g a * (listProd ((L.filter p).map f) * listProd (L.map g)) := by ac_rfl
      have hR : g a * listProd ((L.filter p).map g) * (f a * listProd (L.map f)) =
          f a * g a * (listProd ((L.filter p).map g) * listProd (L.map f)) := by ac_rfl
      rw [hL, hR, ih]
    | false =>
      have hga : g a = f a := hout a (List.Mem.head _) hp
      simp only [List.filter, hp, List.map_cons, listProd, hga]
      have hL : listProd ((L.filter p).map f) * (f a * listProd (L.map g)) =
          f a * (listProd ((L.filter p).map f) * listProd (L.map g)) := by ac_rfl
      have hR : listProd ((L.filter p).map g) * (f a * listProd (L.map f)) =
          f a * (listProd ((L.filter p).map g) * listProd (L.map f)) := by ac_rfl
      rw [hL, hR, ih]

private theorem list_mem_split {α : Type} [DecidableEq α] :
    ∀ {a : α} {l : List α}, a ∈ l → ∃ l₁ l₂, l = l₁ ++ a :: l₂
  | _, [], h => nomatch h
  | a, b :: l, h =>
    if hab : a = b then
      ⟨[], l, by rw [hab]; rfl⟩
    else
      have htail : a ∈ l := by
        cases h with
        | head => exact absurd rfl hab
        | tail _ hm => exact hm
      let ⟨l₁, l₂, hl⟩ := list_mem_split htail
      ⟨b :: l₁, l₂, by rw [hl]; rfl⟩

/-- Master sublist ratio inequality: for any duplicate-free sublist `S` of `L` with `f <= g` on `L`,
`prod_S g * prod_L f <= prod_L g * prod_S f`. -/
private theorem listProd_sublist_ratio {α : Type} [DecidableEq α] :
    ∀ (S L : List α) (f g : α → Nat),
      S.Nodup → (∀ x ∈ S, x ∈ L) → (∀ x ∈ L, f x ≤ g x) →
      listProd (S.map g) * listProd (L.map f) ≤ listProd (L.map g) * listProd (S.map f)
  | [], L, f, g, _, _, hle => by
    simp only [List.map_nil, listProd]
    rw [Nat.one_mul, Nat.mul_one]
    exact listProd_map_le L f g hle
  | a :: S, L, f, g, hnd, hsub, hle => by
    have haL : a ∈ L := hsub a (List.Mem.head _)
    rcases list_mem_split haL with ⟨L₁, L₂, rfl⟩
    have haNotS : a ∉ S := (List.nodup_cons.mp hnd).1
    have hSnd : S.Nodup := (List.nodup_cons.mp hnd).2
    have hSsub : ∀ x ∈ S, x ∈ L₁ ++ L₂ := by
      intro x hx
      have hxL := hsub x (List.Mem.tail _ hx)
      rcases List.mem_append.mp hxL with h1 | h2
      · exact List.mem_append.mpr (Or.inl h1)
      · cases h2 with
        | head => exact absurd hx haNotS
        | tail _ h3 => exact List.mem_append.mpr (Or.inr h3)
    have hle' : ∀ x ∈ L₁ ++ L₂, f x ≤ g x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hle x (List.mem_append.mpr (Or.inl h1))
      · exact hle x (List.mem_append.mpr (Or.inr (List.Mem.tail _ h2)))
    have ih := listProd_sublist_ratio S (L₁ ++ L₂) f g hSnd hSsub hle'
    simp only [List.map_cons, List.map_append, listProd_append, listProd]
    rw [List.map_append, listProd_append, List.map_append, listProd_append] at ih
    have hmul := Nat.mul_le_mul_left (g a * f a) ih
    have hL : g a * listProd (S.map g) * (listProd (L₁.map f) * (f a * listProd (L₂.map f))) =
        g a * f a * (listProd (S.map g) * (listProd (L₁.map f) * listProd (L₂.map f))) := by
      ac_rfl
    have hR : listProd (L₁.map g) * (g a * listProd (L₂.map g)) * (f a * listProd (S.map f)) =
        g a * f a * (listProd (L₁.map g) * listProd (L₂.map g) * listProd (S.map f)) := by
      ac_rfl
    rw [hL, hR]
    exact hmul

/-- Constructive `DecidableEq` on `Fin n → Nat`. -/
private def decEqFinFun : ∀ {n : Nat} (f g : Fin n → Nat), Decidable (f = g)
  | 0, _, _ => isTrue (funext fun i => Fin.elim0 i)
  | n + 1, f, g =>
    match inferInstanceAs (Decidable (f ⟨0, Nat.zero_lt_succ n⟩ = g ⟨0, Nat.zero_lt_succ n⟩)),
          decEqFinFun (fun i : Fin n => f i.succ) (fun i : Fin n => g i.succ) with
    | isTrue h0, isTrue ht =>
      isTrue (funext fun i => by
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact congrFun ht j)
    | isFalse h0, _ => isFalse (fun h => h0 (congrFun h ⟨0, Nat.zero_lt_succ n⟩))
    | _, isFalse ht => isFalse (fun h => ht (funext fun i => congrFun h i.succ))

private instance instDecEqFinFun (n : Nat) : DecidableEq (Fin n → Nat) := decEqFinFun

/-! ## Section 2: Simple Coroots, Positivity, and Part 1 -/

private def simpleCoroot {n : Nat} (r : Fin n) : Coroot n :=
  fun k => if k = r then 1 else 0

private def fundWeight {n : Nat} (r : Fin n) : Fin n → Nat :=
  fun k => if k = r then 1 else 0

private theorem corootEval_simple {n : Nat} (r : Fin n) (w : Fin n → Nat) :
    corootEval (simpleCoroot r) w = w r := by
  dsimp [corootEval, simpleCoroot]
  have h : (fun i : Fin n => (if i = r then 1 else 0) * w i) =
      (fun i : Fin n => if i = r then w r else 0) := by
    funext i
    by_cases hi : i = r
    · subst hi; simp
    · simp [hi]
  rw [h, finSumNat_single]

private theorem corootEval_fundWeight {n : Nat} (c : Coroot n) (r : Fin n) :
    corootEval c (fundWeight r) = c r := by
  dsimp [corootEval, fundWeight]
  have h : (fun i : Fin n => c i * (if i = r then 1 else 0)) =
      (fun i : Fin n => if i = r then c r else 0) := by
    funext i
    by_cases hi : i = r
    · subst hi; simp
    · simp [hi]
  rw [h, finSumNat_single]

private theorem mem_range_iff {k n : Nat} : k ∈ List.range n ↔ k < n :=
  List.mem_range

/-- Named classical coroot constructors for clean membership and height proofs. -/
private def corootA (n i j : Nat) : Coroot n :=
  fun k => if i ≤ k.1 ∧ k.1 ≤ j then 1 else 0

private def corootDiff (n i j : Nat) : Coroot n :=
  fun k => if i ≤ k.1 ∧ k.1 < j then 1 else 0

private def corootB_dbl (n i : Nat) : Coroot n :=
  fun k => if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 1 then 2 else 0

private def corootB_sum (n i j : Nat) : Coroot n :=
  fun k =>
    if k.1 = n - 1 then 1
    else if j ≤ k.1 ∧ k.1 < n - 1 then 2
    else if i ≤ k.1 ∧ k.1 < j then 1
    else 0

private def corootC_sgl (n i : Nat) : Coroot n :=
  fun k => if i ≤ k.1 then 1 else 0

private def corootC_sum (n i j : Nat) : Coroot n :=
  fun k => if j ≤ k.1 then 2 else if i ≤ k.1 ∧ k.1 < j then 1 else 0

private def corootD_last (n i : Nat) : Coroot n :=
  fun k => if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 2 then 1 else 0

private def corootD_mid (n i j : Nat) : Coroot n :=
  fun k =>
    if k.1 = n - 1 ∨ k.1 = n - 2 then 1
    else if j ≤ k.1 ∧ k.1 < n - 2 then 2
    else if i ≤ k.1 ∧ k.1 < j then 1
    else 0

private theorem corootA_mem {n i j : Nat} (hi : i ≤ j) (hj : j < n) :
    corootA n i j ∈ posCorootsA n := by
  dsimp [posCorootsA]
  rw [List.mem_flatMap]
  refine ⟨i, mem_range_iff.mpr (by omega), ?_⟩
  rw [List.mem_map]
  refine ⟨j - i, mem_range_iff.mpr (by omega), ?_⟩
  funext k; dsimp [corootA]
  have : i + (j - i) = j := by omega
  rw [this]

private theorem corootA_height {n i j : Nat} (hi : i ≤ j) (hj : j < n) :
    finSumNat (corootA n i j) = j + 1 - i :=
  finSumNat_range_le n i j hi hj

private theorem corootDiff_height {n i j : Nat} (hi : i ≤ j) (hj : j ≤ n) :
    finSumNat (corootDiff n i j) = j - i :=
  finSumNat_range_lt n i j hi hj

private theorem corootB_diff_mem {n i j : Nat} (hi : i < j) (hj : j < n) :
    corootDiff n i j ∈ posCorootsB n := by
  dsimp [posCorootsB]
  apply List.mem_append_left
  apply List.mem_append_left
  rw [List.mem_flatMap]
  refine ⟨i, mem_range_iff.mpr (by omega), ?_⟩
  rw [List.mem_map]
  refine ⟨j - i - 1, mem_range_iff.mpr (by omega), ?_⟩
  funext k; dsimp [corootDiff]
  have : i + 1 + (j - i - 1) = j := by omega
  rw [this]

private theorem corootB_dbl_mem {n i : Nat} (hi : i < n) :
    corootB_dbl n i ∈ posCorootsB n := by
  dsimp [posCorootsB]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [List.mem_map]
  exact ⟨i, mem_range_iff.mpr hi, rfl⟩

private theorem corootB_sum_mem {n i j : Nat} (hi : i < j) (hj : j < n) :
    corootB_sum n i j ∈ posCorootsB n := by
  dsimp [posCorootsB]
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨i, mem_range_iff.mpr (by omega), ?_⟩
  rw [List.mem_map]
  refine ⟨j - i - 1, mem_range_iff.mpr (by omega), ?_⟩
  funext k; dsimp [corootB_sum]
  have : i + 1 + (j - i - 1) = j := by omega
  rw [this]

private theorem corootB_dbl_height {n i : Nat} (hn : 1 ≤ n) (hi : i < n) :
    finSumNat (corootB_dbl n i) = 2 * n - 1 - 2 * i := by
  have hdec : corootB_dbl n i = fun k : Fin n =>
      (if k.1 = n - 1 then 1 else 0) +
      2 * (if i ≤ k.1 ∧ k.1 < n - 1 then 1 else 0) := by
    funext k; dsimp [corootB_dbl]
    by_cases h1 : k.1 = n - 1
    · rw [if_pos h1, if_pos h1, if_neg (by omega)]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : i ≤ k.1 ∧ k.1 < n - 1
      · rw [if_pos h2, if_pos h2]
      · rw [if_neg h2, if_neg h2]
  rw [hdec, finSumNat_add, finSumNat_scale,
    finSumNat_indicator_val ⟨n - 1, by omega⟩ 1,
    finSumNat_range_lt n i (n - 1) (by omega) (by omega)]
  omega

private theorem corootB_sum_height {n i j : Nat} (hn : 2 ≤ n) (hi : i < j) (hj : j < n) :
    finSumNat (corootB_sum n i j) = 2 * n - 1 - i - j := by
  have hdec : corootB_sum n i j = fun k : Fin n =>
      ((if k.1 = n - 1 then 1 else 0) + (if i ≤ k.1 ∧ k.1 < j then 1 else 0)) +
      2 * (if j ≤ k.1 ∧ k.1 < n - 1 then 1 else 0) := by
    funext k; dsimp [corootB_sum]
    by_cases h1 : k.1 = n - 1
    · rw [if_pos h1, if_pos h1, if_neg (by omega), if_neg (by omega)]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : j ≤ k.1 ∧ k.1 < n - 1
      · rw [if_pos h2, if_pos h2, if_neg (by omega)]
      · rw [if_neg h2, if_neg h2]
        by_cases h3 : i ≤ k.1 ∧ k.1 < j
        · rw [if_pos h3]
        · rw [if_neg h3]
  rw [hdec, finSumNat_add, finSumNat_add, finSumNat_scale,
    finSumNat_indicator_val ⟨n - 1, by omega⟩ 1,
    finSumNat_range_lt n i j (by omega) (by omega),
    finSumNat_range_lt n j (n - 1) (by omega) (by omega)]
  omega

private theorem corootC_diff_mem {n i j : Nat} (hi : i < j) (hj : j < n) :
    corootDiff n i j ∈ posCorootsC n := by
  dsimp [posCorootsC]
  apply List.mem_append_left
  apply List.mem_append_left
  rw [List.mem_flatMap]
  refine ⟨i, mem_range_iff.mpr (by omega), ?_⟩
  rw [List.mem_map]
  refine ⟨j - i - 1, mem_range_iff.mpr (by omega), ?_⟩
  funext k; dsimp [corootDiff]
  have : i + 1 + (j - i - 1) = j := by omega
  rw [this]

private theorem corootC_sgl_mem {n i : Nat} (hi : i < n) :
    corootC_sgl n i ∈ posCorootsC n := by
  dsimp [posCorootsC]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [List.mem_map]
  exact ⟨i, mem_range_iff.mpr hi, rfl⟩

private theorem corootC_sum_mem {n i j : Nat} (hi : i < j) (hj : j < n) :
    corootC_sum n i j ∈ posCorootsC n := by
  dsimp [posCorootsC]
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨i, mem_range_iff.mpr (by omega), ?_⟩
  rw [List.mem_map]
  refine ⟨j - i - 1, mem_range_iff.mpr (by omega), ?_⟩
  funext k; dsimp [corootC_sum]
  have : i + 1 + (j - i - 1) = j := by omega
  rw [this]

private theorem corootC_sgl_height {n i : Nat} (hi : i < n) :
    finSumNat (corootC_sgl n i) = n - i := by
  have h : corootC_sgl n i = fun k : Fin n => if i ≤ k.1 ∧ k.1 < n then 1 else 0 := by
    funext k; dsimp [corootC_sgl]
    by_cases hk : i ≤ k.1
    · rw [if_pos hk, if_pos ⟨hk, k.2⟩]
    · rw [if_neg hk, if_neg (fun h => hk h.1)]
  rw [h, finSumNat_range_lt n i n (by omega) (Nat.le_refl n)]

private theorem corootC_sum_height {n i j : Nat} (hi : i < j) (hj : j < n) :
    finSumNat (corootC_sum n i j) = 2 * n - i - j := by
  have hdec : corootC_sum n i j = fun k : Fin n =>
      (if i ≤ k.1 ∧ k.1 < j then 1 else 0) + 2 * (if j ≤ k.1 ∧ k.1 < n then 1 else 0) := by
    funext k; dsimp [corootC_sum]
    by_cases h1 : j ≤ k.1
    · rw [if_pos h1, if_neg (by omega), if_pos ⟨h1, k.2⟩]
    · rw [if_neg h1]
      by_cases h2 : i ≤ k.1 ∧ k.1 < j
      · rw [if_pos h2, if_neg (fun h => h1 h.1)]
      · rw [if_neg h2, if_neg (fun h => h1 h.1)]
  rw [hdec, finSumNat_add, finSumNat_scale,
    finSumNat_range_lt n i j (by omega) (by omega),
    finSumNat_range_lt n j n (by omega) (Nat.le_refl n)]
  omega

private theorem corootD_diff_mem {n i j : Nat} (hi : i < j) (hj : j < n) :
    corootDiff n i j ∈ posCorootsD n := by
  dsimp [posCorootsD]
  apply List.mem_append_left
  apply List.mem_append_left
  rw [List.mem_flatMap]
  refine ⟨i, mem_range_iff.mpr (by omega), ?_⟩
  rw [List.mem_map]
  refine ⟨j - i - 1, mem_range_iff.mpr (by omega), ?_⟩
  funext k; dsimp [corootDiff]
  have : i + 1 + (j - i - 1) = j := by omega
  rw [this]

private theorem corootD_last_mem {n i : Nat} (hi : i < n - 1) :
    corootD_last n i ∈ posCorootsD n := by
  dsimp [posCorootsD]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [List.mem_map]
  exact ⟨i, mem_range_iff.mpr hi, rfl⟩

private theorem corootD_mid_mem {n i j : Nat} (hi : i < j) (hj : j < n - 1) :
    corootD_mid n i j ∈ posCorootsD n := by
  dsimp [posCorootsD]
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨i, mem_range_iff.mpr (by omega), ?_⟩
  rw [List.mem_map]
  refine ⟨j - i - 1, mem_range_iff.mpr (by omega), ?_⟩
  funext k; dsimp [corootD_mid]
  have : i + 1 + (j - i - 1) = j := by omega
  rw [this]

private theorem corootD_last_height {n i : Nat} (hn : 4 ≤ n) (hi : i < n - 1) :
    finSumNat (corootD_last n i) = n - 1 - i := by
  have hdec : corootD_last n i = fun k : Fin n =>
      (if k.1 = n - 1 then 1 else 0) + (if i ≤ k.1 ∧ k.1 < n - 2 then 1 else 0) := by
    funext k; dsimp [corootD_last]
    by_cases h1 : k.1 = n - 1
    · rw [if_pos h1, if_pos h1, if_neg (by omega)]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : i ≤ k.1 ∧ k.1 < n - 2
      · rw [if_pos h2]
      · rw [if_neg h2]
  rw [hdec, finSumNat_add,
    finSumNat_indicator_val ⟨n - 1, by omega⟩ 1,
    finSumNat_range_lt n i (n - 2) (by omega) (by omega)]
  omega

private theorem corootD_mid_height {n i j : Nat} (hn : 4 ≤ n) (hi : i < j) (hj : j < n - 1) :
    finSumNat (corootD_mid n i j) = 2 * n - 2 - i - j := by
  have hdec : corootD_mid n i j = fun k : Fin n =>
      (((if k.1 = n - 1 then 1 else 0) + (if k.1 = n - 2 then 1 else 0)) +
       (if i ≤ k.1 ∧ k.1 < j then 1 else 0)) +
      2 * (if j ≤ k.1 ∧ k.1 < n - 2 then 1 else 0) := by
    funext k; dsimp [corootD_mid]
    by_cases h1 : k.1 = n - 1
    · rw [if_pos (Or.inl h1), if_pos h1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · by_cases h2 : k.1 = n - 2
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, if_neg (by omega), if_neg (by omega)]
      · rw [if_neg (fun h => h.elim h1 h2), if_neg h1, if_neg h2]
        by_cases h3 : j ≤ k.1 ∧ k.1 < n - 2
        · rw [if_pos h3, if_neg (by omega), if_pos h3]
        · rw [if_neg h3, if_neg h3]
          by_cases h4 : i ≤ k.1 ∧ k.1 < j
          · rw [if_pos h4]
          · rw [if_neg h4]
  rw [hdec, finSumNat_add, finSumNat_add, finSumNat_add, finSumNat_scale,
    finSumNat_indicator_val ⟨n - 1, by omega⟩ 1,
    finSumNat_indicator_val ⟨n - 2, by omega⟩ 1,
    finSumNat_range_lt n i j (by omega) (by omega),
    finSumNat_range_lt n j (n - 2) (by omega) (by omega)]
  omega

private theorem simpleCoroot_mem_posCoroots (X : CartanType) (r : Fin X.rank) :
    simpleCoroot r ∈ posCoroots X := by
  cases X with
  | A n hn =>
    have heq : simpleCoroot r = corootA n r.1 r.1 := by
      funext k; dsimp [simpleCoroot, corootA]
      by_cases hk : k = r
      · subst hk; rw [if_pos rfl, if_pos (by omega)]
      · have hne : k.1 ≠ r.1 := fun h => hk (Fin.ext h)
        rw [if_neg hk, if_neg (by omega)]
    rw [heq]; exact corootA_mem (Nat.le_refl _) r.2
  | B n hn =>
    dsimp [CartanType.rank] at r ⊢
    by_cases hr : r.1 < n - 1
    · have heq : simpleCoroot r = corootDiff n r.1 (r.1 + 1) := by
        funext k; dsimp [simpleCoroot, corootDiff]
        by_cases hk : k = r
        · subst hk; rw [if_pos rfl, if_pos (by omega)]
        · have hne : k.1 ≠ r.1 := fun h => hk (Fin.ext h)
          rw [if_neg hk, if_neg (by omega)]
      rw [heq]; exact corootB_diff_mem (by omega) (by omega)
    · have heq : simpleCoroot r = corootB_dbl n (n - 1) := by
        funext k; dsimp [simpleCoroot, corootB_dbl]
        have hlt_r : r.1 < n := r.2
        have hrval : r.1 = n - 1 := by omega
        by_cases hk : k = r
        · subst hk; rw [if_pos rfl, if_pos hrval]
        · have hne : k.1 ≠ n - 1 := fun h => hk (Fin.ext (h.trans hrval.symm))
          rw [if_neg hk, if_neg hne, if_neg (by omega)]
      rw [heq]; exact corootB_dbl_mem (by omega)
  | C n hn =>
    dsimp [CartanType.rank] at r ⊢
    by_cases hr : r.1 < n - 1
    · have heq : simpleCoroot r = corootDiff n r.1 (r.1 + 1) := by
        funext k; dsimp [simpleCoroot, corootDiff]
        by_cases hk : k = r
        · subst hk; rw [if_pos rfl, if_pos (by omega)]
        · have hne : k.1 ≠ r.1 := fun h => hk (Fin.ext h)
          rw [if_neg hk, if_neg (by omega)]
      rw [heq]; exact corootC_diff_mem (by omega) (by omega)
    · have heq : simpleCoroot r = corootC_sgl n (n - 1) := by
        funext k; dsimp [simpleCoroot, corootC_sgl]
        have hlt_r : r.1 < n := r.2
        have hrval : r.1 = n - 1 := by omega
        by_cases hk : k = r
        · subst hk; rw [if_pos rfl, if_pos (by omega)]
        · have hne : k.1 ≠ n - 1 := fun h => hk (Fin.ext (h.trans hrval.symm))
          have hlt : k.1 < n := k.2
          rw [if_neg hk, if_neg (by omega)]
      rw [heq]; exact corootC_sgl_mem (by omega)
  | D n hn =>
    by_cases hr : r.1 < n - 1
    · have heq : simpleCoroot r = corootDiff n r.1 (r.1 + 1) := by
        funext k; dsimp [simpleCoroot, corootDiff]
        by_cases hk : k = r
        · subst hk; rw [if_pos rfl, if_pos (by omega)]
        · have hne : k.1 ≠ r.1 := fun h => hk (Fin.ext h)
          rw [if_neg hk, if_neg (by omega)]
      rw [heq]; exact corootD_diff_mem (by omega) (by omega)
    · have heq : simpleCoroot r = corootD_last n (n - 2) := by
        funext k; dsimp [simpleCoroot, corootD_last]
        have hlt_r : r.1 < n := r.2
        have hrval : r.1 = n - 1 := by omega
        by_cases hk : k = r
        · subst hk; rw [if_pos rfl, if_pos hrval]
        · have hne : k.1 ≠ n - 1 := fun h => hk (Fin.ext (h.trans hrval.symm))
          rw [if_neg hk, if_neg hne, if_neg (by omega)]
      rw [heq]; exact corootD_last_mem (by omega)
  | G2 => revert r; decide
  | F4 => revert r; decide
  | E6 => revert r; decide
  | E7 => revert r; decide
  | E8 => revert r; decide

private theorem posCoroots_nontrivial (X : CartanType) :
    ∀ c ∈ posCoroots X, ∃ i : Fin X.rank, 0 < c i := by
  cases X with
  | A n hn =>
    intro c hc; dsimp [CartanType.rank]
    dsimp [posCoroots, posCorootsA] at hc
    rcases List.mem_flatMap.mp hc with ⟨i, hi, hc⟩
    rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
    have hi' : i < n := mem_range_iff.mp hi
    exact ⟨⟨i, hi'⟩, by dsimp; rw [if_pos (by omega)]; omega⟩
  | B n hn =>
    intro c hc; dsimp [CartanType.rank]
    dsimp [posCoroots, posCorootsB] at hc
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_flatMap.mp h1 with ⟨i, hi, h1⟩
        rcases List.mem_map.mp h1 with ⟨d, hd, rfl⟩
        have hi' : i < n := mem_range_iff.mp hi
        exact ⟨⟨i, hi'⟩, by dsimp; rw [if_pos (by omega)]; omega⟩
      · rcases List.mem_map.mp h2 with ⟨i, hi, rfl⟩
        exact ⟨⟨n - 1, by omega⟩, by dsimp; rw [if_pos rfl]; omega⟩
    · rcases List.mem_flatMap.mp h3 with ⟨i, hi, h3⟩
      rcases List.mem_map.mp h3 with ⟨d, hd, rfl⟩
      exact ⟨⟨n - 1, by omega⟩, by dsimp; rw [if_pos rfl]; omega⟩
  | C n hn =>
    intro c hc; dsimp [CartanType.rank]
    dsimp [posCoroots, posCorootsC] at hc
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_flatMap.mp h1 with ⟨i, hi, h1⟩
        rcases List.mem_map.mp h1 with ⟨d, hd, rfl⟩
        have hi' : i < n := mem_range_iff.mp hi
        exact ⟨⟨i, hi'⟩, by dsimp; rw [if_pos (by omega)]; omega⟩
      · rcases List.mem_map.mp h2 with ⟨i, hi, rfl⟩
        exact ⟨⟨n - 1, by omega⟩, by dsimp; rw [if_pos (by have := mem_range_iff.mp hi; omega)]; omega⟩
    · rcases List.mem_flatMap.mp h3 with ⟨i, hi, h3⟩
      rcases List.mem_map.mp h3 with ⟨d, hd, rfl⟩
      have hd' : d < n - i - 1 := mem_range_iff.mp hd
      exact ⟨⟨n - 1, by omega⟩, by dsimp; rw [if_pos (by omega)]; omega⟩
  | D n hn =>
    intro c hc; dsimp [CartanType.rank]
    dsimp [posCoroots, posCorootsD] at hc
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_flatMap.mp h1 with ⟨i, hi, h1⟩
        rcases List.mem_map.mp h1 with ⟨d, hd, rfl⟩
        have hi' : i < n := mem_range_iff.mp hi
        exact ⟨⟨i, hi'⟩, by dsimp; rw [if_pos (by omega)]; omega⟩
      · rcases List.mem_map.mp h2 with ⟨i, hi, rfl⟩
        exact ⟨⟨n - 1, by omega⟩, by dsimp; rw [if_pos rfl]; omega⟩
    · rcases List.mem_flatMap.mp h3 with ⟨i, hi, h3⟩
      rcases List.mem_map.mp h3 with ⟨d, hd, rfl⟩
      exact ⟨⟨n - 1, by omega⟩, by dsimp; rw [if_pos (Or.inl rfl)]; omega⟩
  | G2 =>
    have h : posCorootsG2.all (fun c => 0 < finSumNat c) = true := by decide
    intro c hc
    exact (finSumNat_pos_iff c).mp (of_decide_eq_true (List.all_eq_true.mp h c hc))
  | F4 =>
    have h : posCorootsF4.all (fun c => 0 < finSumNat c) = true := by decide
    intro c hc
    exact (finSumNat_pos_iff c).mp (of_decide_eq_true (List.all_eq_true.mp h c hc))
  | E6 =>
    have h : posCorootsE6.all (fun c => 0 < finSumNat c) = true := by decide
    intro c hc
    exact (finSumNat_pos_iff c).mp (of_decide_eq_true (List.all_eq_true.mp h c hc))
  | E7 =>
    have h : posCorootsE7.all (fun c => 0 < finSumNat c) = true := by decide
    intro c hc
    exact (finSumNat_pos_iff c).mp (of_decide_eq_true (List.all_eq_true.mp h c hc))
  | E8 =>
    have h : posCorootsE8.all (fun c => 0 < finSumNat c) = true := by decide
    intro c hc
    exact (finSumNat_pos_iff c).mp (of_decide_eq_true (List.all_eq_true.mp h c hc))

private theorem part1 (X : CartanType) :
    0 < weylDen X ∧
    (∀ m₁ m₂ : Fin X.rank → Nat, (∀ i, m₁ i ≤ m₂ i) → weylNum X m₁ ≤ weylNum X m₂) ∧
    (∀ m₁ m₂ : Fin X.rank → Nat, (∀ i, m₁ i ≤ m₂ i) → (∃ i, m₁ i < m₂ i) →
      weylNum X m₁ < weylNum X m₂) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [weylDen, weylNum]
    apply listProd_pos
    intro a ha
    rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
    exact corootEval_pos c _ (posCoroots_nontrivial X c hc) (fun _ => Nat.zero_lt_one)
  · intro m₁ m₂ hle
    dsimp [weylNum]
    exact listProd_map_le (posCoroots X) _ _ (fun c _ => corootEval_mono c (fun i => Nat.add_le_add_right (hle i) 1))
  · intro m₁ m₂ hle ⟨r, hlt⟩
    dsimp [weylNum]
    apply listProd_map_lt (posCoroots X)
    · intro c hc
      exact corootEval_pos c _ (posCoroots_nontrivial X c hc) (fun _ => Nat.zero_lt_succ _)
    · intro c _
      exact corootEval_mono c (fun i => Nat.add_le_add_right (hle i) 1)
    · refine ⟨simpleCoroot r, simpleCoroot_mem_posCoroots X r, ?_⟩
      rw [corootEval_simple, corootEval_simple]
      omega

/-! ## Section 3: Universal Telescoping Chains, Part 3, and Part 2a (Sharp Lower Bounds) -/

private theorem range_succ_eq (k : Nat) : List.range (k + 1) = List.range k ++ [k] :=
  List.range_succ

private theorem nodup_map_of_injOn {α β : Type} {l : List α} {f : α → β}
    (hl : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons]
    have ⟨ha, ht⟩ := List.nodup_cons.mp hl
    refine ⟨?_, ih ht (fun x hx y hy hxy => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hxy)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hay : y = a := hinj y (List.Mem.tail _ hy) a (List.Mem.head _) hfy
    exact ha (hay ▸ hy)

private theorem nodup_append_of_disjoint {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hdisj : ∀ x ∈ l₁, x ∉ l₂) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h2
  | cons a t ih =>
    rw [List.cons_append, List.nodup_cons]
    have ⟨ha, ht⟩ := List.nodup_cons.mp h1
    refine ⟨?_, ih ht (fun x hx => hdisj x (List.Mem.tail _ hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact ha h
    · exact hdisj a (List.Mem.head _) h

private theorem chain_telescoping_weight {n L : Nat} (hL : 1 ≤ L) (c : Nat → Coroot n)
    (r : Fin n) (m : Fin n → Nat) (hmr : 1 ≤ m r)
    (hht : ∀ k < L, finSumNat (c k) = k + 1)
    (hcr : ∀ k < L, 1 ≤ c k r) :
    (L + m r) * listProd (((List.range L).map c).map (fun x => corootEval x (fun _ => 1))) ≤
    listProd (((List.range L).map c).map (fun x => corootEval x (fun i => m i + 1))) := by
  induction L with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [List.range, List.range.loop, List.map_cons, List.map_nil, listProd]
      rw [Nat.mul_one, Nat.mul_one, corootEval_one, corootEval_succ, hht 0 (by omega)]
      have hge : c 0 r * m r ≤ corootEval (c 0) m := finSumNat_ge_at (fun i => c 0 i * m i) r
      have h1 : m r ≤ c 0 r * m r := by
        have := Nat.mul_le_mul_right (m r) (hcr 0 (by omega)); simpa using this
      omega
    | succ k' =>
      have hk_pos : 1 ≤ k' + 1 := by omega
      have ih' := ih hk_pos (fun j hj => hht j (by omega)) (fun j hj => hcr j (by omega))
      rw [range_succ_eq (k' + 1), List.map_append, List.map_append, List.map_append,
        listProd_append, listProd_append]
      simp only [List.map_cons, List.map_nil, listProd]
      rw [Nat.mul_one, Nat.mul_one, corootEval_one, corootEval_succ, hht (k' + 1) (by omega)]
      have hge : c (k' + 1) r * m r ≤ corootEval (c (k' + 1)) m :=
        finSumNat_ge_at (fun i => c (k' + 1) i * m i) r
      have h1 : m r ≤ c (k' + 1) r * m r := by
        have := Nat.mul_le_mul_right (m r) (hcr (k' + 1) (by omega)); simpa using this
      have hstep : m r + (k' + 1 + 1) ≤ corootEval (c (k' + 1)) m + (k' + 1 + 1) := by omega
      have hprod := Nat.mul_le_mul ih' hstep
      have hcore : (k' + 1 + 1 + m r) * (k' + 1 + 1) ≤ (k' + 1 + m r) * (m r + (k' + 1 + 1)) := by
        have : k' + 1 + 1 ≤ k' + 1 + m r := by omega
        have hmul := Nat.mul_le_mul_right (k' + 1 + 1 + m r) this
        have heq1 : (k' + 1 + 1) * (k' + 1 + 1 + m r) = (k' + 1 + 1 + m r) * (k' + 1 + 1) :=
          Nat.mul_comm _ _
        have heq2 : (k' + 1 + m r) * (k' + 1 + 1 + m r) = (k' + 1 + m r) * (m r + (k' + 1 + 1)) := by
          congr 1; omega
        omega
      have hmul2 := Nat.mul_le_mul_right
        (listProd (((List.range (k' + 1)).map c).map (fun x => corootEval x (fun _ => 1)))) hcore
      have hL_eq : (k' + 1 + 1 + m r) *
          (listProd (((List.range (k' + 1)).map c).map (fun x => corootEval x (fun _ => 1))) *
            (k' + 1 + 1)) =
          (k' + 1 + 1 + m r) * (k' + 1 + 1) *
            listProd (((List.range (k' + 1)).map c).map (fun x => corootEval x (fun _ => 1))) := by
        ac_rfl
      have hR_eq : (k' + 1 + m r) * (m r + (k' + 1 + 1)) *
          listProd (((List.range (k' + 1)).map c).map (fun x => corootEval x (fun _ => 1))) =
          (k' + 1 + m r) *
            listProd (((List.range (k' + 1)).map c).map (fun x => corootEval x (fun _ => 1))) *
            (m r + (k' + 1 + 1)) := by
        ac_rfl
      rw [hL_eq]
      exact Nat.le_trans hmul2 (hR_eq ▸ hprod)

private def otherIndices {n : Nat} (r : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (j ≠ r))

private theorem otherIndices_nodup {n : Nat} (r : Fin n) : (otherIndices r).Nodup :=
  (List.nodup_finRange n).filter _

private theorem finRange_succ_eq (n : Nat) :
    List.finRange (n + 1) = (0 : Fin (n + 1)) :: (List.finRange n).map Fin.succ :=
  List.finRange_succ

private theorem listProd_succ_ge_sum : ∀ {n : Nat} (f : Fin n → Nat),
    1 + finSumNat f ≤ listProd ((List.finRange n).map (fun i => f i + 1))
  | 0, _ => Nat.le_refl 1
  | n + 1, f => by
    rw [finRange_succ_eq, List.map_cons, List.map_map]
    dsimp [finSumNat, listProd, Function.comp]
    have ih := listProd_succ_ge_sum (fun i : Fin n => f i.succ)
    have hmul := Nat.mul_le_mul_left (f 0 + 1) ih
    have h1 : 1 + (f 0 + finSumNat (fun i => f i.succ)) ≤
        (f 0 + 1) * (1 + finSumNat (fun i => f i.succ)) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    exact Nat.le_trans h1 hmul

private theorem otherIndices_prod_ge {n : Nat} (r : Fin n) (m : Fin n → Nat) :
    1 + (weightSum m - m r) ≤ listProd ((otherIndices r).map (fun j => m j + 1)) := by
  let m' : Fin n → Nat := fun j => if j = r then 0 else m j
  have hsum : weightSum m = m r + finSumNat m' := by
    dsimp [weightSum]
    have hdec : m = fun j => (if j = r then m r else 0) + m' j := by
      funext j; dsimp [m']
      by_cases hj : j = r
      · subst hj; simp
      · simp [hj]
    have hfe := congrArg finSumNat hdec
    rw [hfe, finSumNat_add, finSumNat_single]
  have hprod : listProd ((List.finRange n).map (fun j => m' j + 1)) =
      listProd ((otherIndices r).map (fun j => m j + 1)) := by
    have hfilt := listProd_filter_eq (List.finRange n) (fun j => decide (j ≠ r))
      (fun _ => 1) (fun j => m' j + 1) (fun j _ hj => by
        have heq : j = r := by
          by_cases h : j = r
          · exact h
          · rw [decide_eq_true h] at hj; exact absurd hj (by decide)
        subst heq; dsimp [m']; simp)
    have hones : ∀ l : List (Fin n), listProd (l.map (fun _ => 1)) = 1 := by
      intro l; induction l with
      | nil => rfl
      | cons _ t iht => simp only [List.map_cons, listProd]; rw [Nat.one_mul, iht]
    rw [hones, hones, Nat.one_mul, Nat.mul_one] at hfilt
    have hmap : ((otherIndices r).map (fun j => m' j + 1)) =
        ((otherIndices r).map (fun j => m j + 1)) := by
      apply List.map_congr_left
      intro j hj
      have hne : j ≠ r := of_decide_eq_true (List.mem_filter.mp hj).2
      dsimp [m']; rw [if_neg hne]
    rw [← hmap]; exact hfilt
  have hge := listProd_succ_ge_sum m'
  rw [hprod] at hge
  omega

private theorem chain_implies_weightSum_bound (X : CartanType) (r : Fin X.rank)
    (L : Nat) (hL : 1 ≤ L) (c : Nat → Coroot X.rank)
    (hmem : ∀ k < L, c k ∈ posCoroots X)
    (hht : ∀ k < L, finSumNat (c k) = k + 1)
    (hcr : ∀ k < L, 1 ≤ c k r)
    (m : Fin X.rank → Nat) (hmr : 1 ≤ m r) :
    (L + weightSum m) * weylDen X ≤ weylNum X m := by
  let C : List (Coroot X.rank) := (List.range L).map c
  let O : List (Coroot X.rank) := (otherIndices r).map simpleCoroot
  let S : List (Coroot X.rank) := C ++ O
  have hC_nd : C.Nodup := by
    apply nodup_map_of_injOn List.nodup_range
    intro x hx y hy hxy
    have h1 := hht x (mem_range_iff.mp hx)
    have h2 := hht y (mem_range_iff.mp hy)
    have h3 : finSumNat (c x) = finSumNat (c y) := congrArg finSumNat hxy
    omega
  have hO_nd : O.Nodup := by
    apply nodup_map_of_injOn (otherIndices_nodup r)
    intro x _ y _ hxy
    have h1 := congrFun hxy x
    dsimp [simpleCoroot] at h1
    rw [if_pos rfl] at h1
    by_cases h : x = y
    · exact h
    · rw [if_neg h] at h1; omega
  have hS_nd : S.Nodup := by
    apply nodup_append_of_disjoint hC_nd hO_nd
    intro x hxC hxO
    rcases List.mem_map.mp hxC with ⟨k, hk, rfl⟩
    rcases List.mem_map.mp hxO with ⟨j, hj, hjx⟩
    have hne : j ≠ r := of_decide_eq_true (List.mem_filter.mp hj).2
    have h1 := congrFun hjx r
    dsimp [simpleCoroot] at h1
    rw [if_neg hne.symm] at h1
    have h2 := hcr k (mem_range_iff.mp hk)
    omega
  have hS_sub : ∀ x ∈ S, x ∈ posCoroots X := by
    intro x hx
    rcases List.mem_append.mp hx with hC | hO
    · rcases List.mem_map.mp hC with ⟨k, hk, rfl⟩
      exact hmem k (mem_range_iff.mp hk)
    · rcases List.mem_map.mp hO with ⟨j, _, rfl⟩
      exact simpleCoroot_mem_posCoroots X j
  have hratio := listProd_sublist_ratio S (posCoroots X)
    (fun x => corootEval x (fun _ => 1))
    (fun x => corootEval x (fun i => m i + 1))
    hS_nd hS_sub (fun x _ => corootEval_mono x (fun i => by omega))
  have hC_ge := chain_telescoping_weight hL c r m hmr hht hcr
  have hO_den : listProd (O.map (fun x => corootEval x (fun _ => 1))) = 1 := by
    dsimp [O]; rw [List.map_map]
    have h1 : ∀ l : List (Fin X.rank),
        listProd (l.map (fun j => corootEval (simpleCoroot j) (fun _ => 1))) = 1 := by
      intro l; induction l with
      | nil => rfl
      | cons j t iht =>
        simp only [List.map_cons, listProd]; rw [corootEval_simple, Nat.one_mul, iht]
    exact h1 (otherIndices r)
  have hO_num : 1 + (weightSum m - m r) ≤
      listProd (O.map (fun x => corootEval x (fun i => m i + 1))) := by
    dsimp [O]; rw [List.map_map]
    have hmap : (otherIndices r).map ((fun x => corootEval x (fun i => m i + 1)) ∘ simpleCoroot) =
        (otherIndices r).map (fun j => m j + 1) := by
      apply List.map_congr_left
      intro j _; exact corootEval_simple j (fun i => m i + 1)
    rw [hmap]
    exact otherIndices_prod_ge r m
  have hS_den : listProd (S.map (fun x => corootEval x (fun _ => 1))) =
      listProd (C.map (fun x => corootEval x (fun _ => 1))) := by
    dsimp [S]; rw [List.map_append, listProd_append, hO_den, Nat.mul_one]
  have hS_num : (L + weightSum m) * listProd (S.map (fun x => corootEval x (fun _ => 1))) ≤
      listProd (S.map (fun x => corootEval x (fun i => m i + 1))) := by
    rw [hS_den]; dsimp [S]; rw [List.map_append, listProd_append]
    have hprod := Nat.mul_le_mul hC_ge hO_num
    have hmr_le : m r ≤ weightSum m := finSumNat_ge_at m r
    have hcomb : L + weightSum m ≤ (L + m r) * (1 + (weightSum m - m r)) := by
      rw [Nat.mul_add, Nat.mul_one]
      have hge1 : 1 ≤ L + m r := by omega
      have hge2 : weightSum m - m r ≤ (L + m r) * (weightSum m - m r) := by
        have := Nat.mul_le_mul_right (weightSum m - m r) hge1; simpa using this
      omega
    have hmul := Nat.mul_le_mul_right (listProd (C.map (fun x => corootEval x (fun _ => 1)))) hcomb
    have hrearr : (L + m r) * (1 + (weightSum m - m r)) *
        listProd (C.map (fun x => corootEval x (fun _ => 1))) =
        (L + m r) * listProd (C.map (fun x => corootEval x (fun _ => 1))) *
        (1 + (weightSum m - m r)) := by ac_rfl
    exact Nat.le_trans hmul (hrearr ▸ hprod)
  have hden_pos : 0 < listProd (S.map (fun x => corootEval x (fun _ => 1))) := by
    rw [hS_den]
    apply listProd_pos
    intro a ha
    rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    rw [corootEval_one, hht k (mem_range_iff.mp hk)]
    omega
  have hfinal : (L + weightSum m) * weylDen X *
      listProd (S.map (fun x => corootEval x (fun _ => 1))) ≤
      weylNum X m * listProd (S.map (fun x => corootEval x (fun _ => 1))) := by
    have h1 := Nat.mul_le_mul_right (weylDen X) hS_num
    have hL_eq : (L + weightSum m) * weylDen X *
        listProd (S.map (fun x => corootEval x (fun _ => 1))) =
        (L + weightSum m) * listProd (S.map (fun x => corootEval x (fun _ => 1))) * weylDen X := by
      ac_rfl
    rw [hL_eq]
    exact Nat.le_trans h1 hratio
  exact Nat.le_of_mul_le_mul_right hfinal hden_pos

private theorem chain_implies_fund_bound (X : CartanType) (r : Fin X.rank)
    (L : Nat) (hL : 1 ≤ L) (bonus : Nat) (c : Nat → Coroot X.rank)
    (hmem : ∀ k < L, c k ∈ posCoroots X)
    (hht : ∀ k < L, finSumNat (c k) = k + 1)
    (hcr : ∀ k < L, 1 ≤ c k r)
    (hlast : bonus + 1 ≤ c (L - 1) r) :
    (L + 1 + bonus) * weylDen X ≤ weylNum X (fundWeight r) := by
  let C : List (Coroot X.rank) := (List.range L).map c
  have hC_nd : C.Nodup := by
    apply nodup_map_of_injOn List.nodup_range
    intro x hx y hy hxy
    have h1 := hht x (mem_range_iff.mp hx)
    have h2 := hht y (mem_range_iff.mp hy)
    have h3 : finSumNat (c x) = finSumNat (c y) := congrArg finSumNat hxy
    omega
  have hC_sub : ∀ x ∈ C, x ∈ posCoroots X := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    exact hmem k (mem_range_iff.mp hk)
  have hratio := listProd_sublist_ratio C (posCoroots X)
    (fun x => corootEval x (fun _ => 1))
    (fun x => corootEval x (fun i => fundWeight r i + 1))
    hC_nd hC_sub (fun x _ => corootEval_mono x (fun i => by omega))
  cases L with
  | zero => omega
  | succ k =>
    have hprod_ge : (k + 1 + 1 + bonus) * listProd (C.map (fun x => corootEval x (fun _ => 1))) ≤
        listProd (C.map (fun x => corootEval x (fun i => fundWeight r i + 1))) := by
      dsimp [C]
      rw [range_succ_eq k, List.map_append, List.map_append, List.map_append,
        listProd_append, listProd_append]
      simp only [List.map_cons, List.map_nil, listProd]
      rw [Nat.mul_one, Nat.mul_one, corootEval_one, corootEval_succ, corootEval_fundWeight,
        hht k (by omega)]
      have hlast' : bonus + 1 ≤ c k r := by simpa using hlast
      have hstep : k + 1 + 1 + bonus ≤ c k r + (k + 1) := by omega
      cases k with
      | zero =>
        simp only [List.range, List.range.loop, List.map_nil, listProd]
        rw [Nat.one_mul, Nat.one_mul, Nat.mul_one]
        omega
      | succ k' =>
        have hpref := chain_telescoping_weight (by omega : 1 ≤ k' + 1) c r (fundWeight r)
          (by dsimp [fundWeight]; rw [if_pos rfl]; omega)
          (fun j hj => hht j (by omega))
          (fun j hj => hcr j (by omega))
        have hfw : fundWeight r r = 1 := by dsimp [fundWeight]; rw [if_pos rfl]
        rw [hfw] at hpref
        have hmul := Nat.mul_le_mul hpref hstep
        have hL_eq : (k' + 1 + 1 + 1 + bonus) *
            (listProd (((List.range (k' + 1)).map c).map (fun x => corootEval x (fun _ => 1))) *
              (k' + 1 + 1)) =
            (k' + 1 + 1) *
              listProd (((List.range (k' + 1)).map c).map (fun x => corootEval x (fun _ => 1))) *
              (k' + 1 + 1 + 1 + bonus) := by ac_rfl
        rw [hL_eq]
        exact hmul
    have hden_pos : 0 < listProd (C.map (fun x => corootEval x (fun _ => 1))) := by
      apply listProd_pos
      intro a ha
      rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
      rw [corootEval_one, hht j (mem_range_iff.mp hj)]
      omega
    have hfinal : (k + 1 + 1 + bonus) * weylDen X *
        listProd (C.map (fun x => corootEval x (fun _ => 1))) ≤
        weylNum X (fundWeight r) * listProd (C.map (fun x => corootEval x (fun _ => 1))) := by
      have h1 := Nat.mul_le_mul_right (weylDen X) hprod_ge
      have hL_eq : (k + 1 + 1 + bonus) * weylDen X *
          listProd (C.map (fun x => corootEval x (fun _ => 1))) =
          (k + 1 + 1 + bonus) * listProd (C.map (fun x => corootEval x (fun _ => 1))) * weylDen X := by
        ac_rfl
      rw [hL_eq]
      exact Nat.le_trans h1 hratio
    exact Nat.le_of_mul_le_mul_right hfinal hden_pos

private theorem chain_plus_extra_fund_bound (X : CartanType) (r : Fin X.rank)
    (L target he : Nat) (hL : 1 ≤ L) (hhe_pos : 1 ≤ he)
    (c : Nat → Coroot X.rank) (e : Coroot X.rank)
    (hmem : ∀ k < L, c k ∈ posCoroots X)
    (hht : ∀ k < L, finSumNat (c k) = k + 1)
    (hcr : ∀ k < L, 1 ≤ c k r)
    (he_mem : e ∈ posCoroots X)
    (he_ht : finSumNat e = he)
    (he_r : 1 ≤ e r)
    (he_not : ∀ k < L, e ≠ c k)
    (htarget : target * he ≤ (L + 1) * (he + 1)) :
    target * weylDen X ≤ weylNum X (fundWeight r) := by
  let C : List (Coroot X.rank) := (List.range L).map c
  let S : List (Coroot X.rank) := e :: C
  have hC_nd : C.Nodup := by
    apply nodup_map_of_injOn List.nodup_range
    intro x hx y hy hxy
    have h1 := hht x (mem_range_iff.mp hx)
    have h2 := hht y (mem_range_iff.mp hy)
    have h3 : finSumNat (c x) = finSumNat (c y) := congrArg finSumNat hxy
    omega
  have hS_nd : S.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hC_nd⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨k, hk, hke⟩
    exact he_not k (mem_range_iff.mp hk) hke.symm
  have hS_sub : ∀ x ∈ S, x ∈ posCoroots X := by
    intro x hx
    dsimp [S] at hx
    cases hx with
    | head => exact he_mem
    | tail _ hm =>
      rcases List.mem_map.mp hm with ⟨k, hk, rfl⟩
      exact hmem k (mem_range_iff.mp hk)
  have hratio := listProd_sublist_ratio S (posCoroots X)
    (fun x => corootEval x (fun _ => 1))
    (fun x => corootEval x (fun i => fundWeight r i + 1))
    hS_nd hS_sub (fun x _ => corootEval_mono x (fun i => by omega))
  have hC_ge := chain_telescoping_weight hL c r (fundWeight r)
    (by dsimp [fundWeight]; rw [if_pos rfl]; omega) hht hcr
  have hfw : fundWeight r r = 1 := by dsimp [fundWeight]; rw [if_pos rfl]
  rw [hfw] at hC_ge
  have he_eval : he + 1 ≤ corootEval e (fun i => fundWeight r i + 1) := by
    rw [corootEval_succ, corootEval_fundWeight, he_ht]; omega
  have hS_ge : target * listProd (S.map (fun x => corootEval x (fun _ => 1))) ≤
      listProd (S.map (fun x => corootEval x (fun i => fundWeight r i + 1))) := by
    dsimp [S]; simp only [List.map_cons, listProd]
    rw [corootEval_one, he_ht]
    have h1 := Nat.mul_le_mul he_eval hC_ge
    have h2 := Nat.mul_le_mul_right (listProd (C.map (fun x => corootEval x (fun _ => 1)))) htarget
    have hL_eq : target * (he * listProd (C.map (fun x => corootEval x (fun _ => 1)))) =
        target * he * listProd (C.map (fun x => corootEval x (fun _ => 1))) := by ac_rfl
    have hM_eq : (L + 1) * (he + 1) * listProd (C.map (fun x => corootEval x (fun _ => 1))) =
        (he + 1) * ((L + 1) * listProd (C.map (fun x => corootEval x (fun _ => 1)))) := by ac_rfl
    rw [hL_eq]
    exact Nat.le_trans h2 (hM_eq ▸ h1)
  have hden_pos : 0 < listProd (S.map (fun x => corootEval x (fun _ => 1))) := by
    dsimp [S]; simp only [List.map_cons, listProd]
    rw [corootEval_one, he_ht]
    apply Nat.mul_pos (by omega)
    apply listProd_pos
    intro a ha
    rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    rw [corootEval_one, hht j (mem_range_iff.mp hj)]
    omega
  have hfinal : target * weylDen X * listProd (S.map (fun x => corootEval x (fun _ => 1))) ≤
      weylNum X (fundWeight r) * listProd (S.map (fun x => corootEval x (fun _ => 1))) := by
    have h1 := Nat.mul_le_mul_right (weylDen X) hS_ge
    have hL_eq : target * weylDen X * listProd (S.map (fun x => corootEval x (fun _ => 1))) =
        target * listProd (S.map (fun x => corootEval x (fun _ => 1))) * weylDen X := by ac_rfl
    rw [hL_eq]
    exact Nat.le_trans h1 hratio
  exact Nat.le_of_mul_le_mul_right hfinal hden_pos

private def chainA (n : Nat) (r : Fin n) (k : Nat) : Coroot n :=
  if k ≤ r.1 then corootA n (r.1 - k) r.1 else corootA n 0 k

private theorem chainA_props {n : Nat} (r : Fin n) (k : Nat) (hk : k < n) :
    chainA n r k ∈ posCorootsA n ∧ finSumNat (chainA n r k) = k + 1 ∧ 1 ≤ chainA n r k r := by
  dsimp [chainA]
  by_cases hkr : k ≤ r.1
  · rw [if_pos hkr]
    refine ⟨corootA_mem (by omega) r.2, ?_, ?_⟩
    · rw [corootA_height (by omega) r.2]; omega
    · dsimp [corootA]; rw [if_pos (by omega)]; omega
  · rw [if_neg hkr]
    refine ⟨corootA_mem (by omega) hk, ?_, ?_⟩
    · rw [corootA_height (by omega) hk]; omega
    · dsimp [corootA]; rw [if_pos (by omega)]; omega

private def chainB_lt (n : Nat) (r : Fin n) (k : Nat) : Coroot n :=
  let h := k + 1
  if h ≤ n - 1 - r.1 then corootDiff n r.1 (r.1 + h)
  else if h ≤ 2 * n - 2 - 2 * r.1 then corootB_sum n r.1 (2 * n - 1 - r.1 - h)
  else if h = 2 * n - 1 - 2 * r.1 then corootB_dbl n r.1
  else if h ≤ 2 * n - 1 - r.1 then corootB_sum n (2 * n - 1 - r.1 - h) r.1
  else if h ≤ 2 * n - 2 then corootB_sum n 0 (2 * n - 1 - h)
  else corootB_dbl n 0

private theorem chainB_lt_props {n : Nat} (hn : 2 ≤ n) (r : Fin n) (hr : r.1 < n - 1)
    (k : Nat) (hk : k < 2 * n - 1) :
    chainB_lt n r k ∈ posCorootsB n ∧ finSumNat (chainB_lt n r k) = k + 1 ∧
    1 ≤ chainB_lt n r k r := by
  dsimp [chainB_lt]
  by_cases h1 : k + 1 ≤ n - 1 - r.1
  · rw [if_pos h1]
    refine ⟨corootB_diff_mem (by omega) (by omega), ?_, ?_⟩
    · rw [corootDiff_height (by omega) (by omega)]; omega
    · dsimp [corootDiff]; rw [if_pos (by omega)]; omega
  · rw [if_neg h1]
    by_cases h2 : k + 1 ≤ 2 * n - 2 - 2 * r.1
    · rw [if_pos h2]
      refine ⟨corootB_sum_mem (by omega) (by omega), ?_, ?_⟩
      · rw [corootB_sum_height hn (by omega) (by omega)]; omega
      · dsimp [corootB_sum]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
    · rw [if_neg h2]
      by_cases h3 : k + 1 = 2 * n - 1 - 2 * r.1
      · rw [if_pos h3]
        refine ⟨corootB_dbl_mem r.2, ?_, ?_⟩
        · rw [corootB_dbl_height (by omega) r.2]; omega
        · dsimp [corootB_dbl]; rw [if_neg (by omega), if_pos (by omega)]; omega
      · rw [if_neg h3]
        by_cases h4 : k + 1 ≤ 2 * n - 1 - r.1
        · rw [if_pos h4]
          refine ⟨corootB_sum_mem (by omega) r.2, ?_, ?_⟩
          · rw [corootB_sum_height hn (by omega) r.2]; omega
          · dsimp [corootB_sum]; rw [if_neg (by omega), if_pos (by omega)]; omega
        · rw [if_neg h4]
          by_cases h5 : k + 1 ≤ 2 * n - 2
          · rw [if_pos h5]
            refine ⟨corootB_sum_mem (by omega) (by omega), ?_, ?_⟩
            · rw [corootB_sum_height hn (by omega) (by omega)]; omega
            · dsimp [corootB_sum]; rw [if_neg (by omega), if_pos (by omega)]; omega
          · rw [if_neg h5]
            refine ⟨corootB_dbl_mem (by omega), ?_, ?_⟩
            · rw [corootB_dbl_height (by omega) (by omega)]; omega
            · dsimp [corootB_dbl]; rw [if_neg (by omega), if_pos (by omega)]; omega

private theorem chainB_lt_last {n : Nat} (hn : 2 ≤ n) (r : Fin n) (hr : r.1 < n - 1) :
    2 ≤ chainB_lt n r (2 * n - 1 - 1) r := by
  dsimp [chainB_lt]
  have hk : 2 * n - 1 - 1 + 1 = 2 * n - 1 := by omega
  rw [hk]
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases h3 : 2 * n - 1 = 2 * n - 1 - 2 * r.1
  · rw [if_pos h3]; dsimp [corootB_dbl]; rw [if_neg (by omega), if_pos (by omega)]; omega
  · rw [if_neg h3, if_neg (by omega), if_neg (by omega)]
    dsimp [corootB_dbl]; rw [if_neg (by omega), if_pos (by omega)]; omega

private def chainB_last (n : Nat) (k : Nat) : Coroot n :=
  let h := k + 1
  if h % 2 = 1 then corootB_dbl n ((2 * n - 1 - h) / 2)
  else corootB_sum n ((2 * n - 2 - h) / 2) ((2 * n - 2 - h) / 2 + 1)

private theorem chainB_last_props {n : Nat} (hn : 2 ≤ n) (r : Fin n) (hr : r.1 = n - 1)
    (k : Nat) (hk : k < 2 * n - 1) :
    chainB_last n k ∈ posCorootsB n ∧ finSumNat (chainB_last n k) = k + 1 ∧
    1 ≤ chainB_last n k r := by
  dsimp [chainB_last]
  by_cases hodd : (k + 1) % 2 = 1
  · rw [if_pos hodd]
    refine ⟨corootB_dbl_mem (by omega), ?_, ?_⟩
    · rw [corootB_dbl_height (by omega) (by omega)]; omega
    · dsimp [corootB_dbl]; rw [if_pos hr]; omega
  · rw [if_neg hodd]
    refine ⟨corootB_sum_mem (by omega) (by omega), ?_, ?_⟩
    · rw [corootB_sum_height hn (by omega) (by omega)]; omega
    · dsimp [corootB_sum]; rw [if_pos hr]; omega

private def chainC_last (n : Nat) (k : Nat) : Coroot n :=
  let h := k + 1
  if h ≤ n then corootC_sgl n (n - h)
  else corootC_sum n 0 (2 * n - h)

private theorem chainC_last_props {n : Nat} (hn : 3 ≤ n) (r : Fin n) (hr : r.1 = n - 1)
    (k : Nat) (hk : k < 2 * n - 1) :
    chainC_last n k ∈ posCorootsC n ∧ finSumNat (chainC_last n k) = k + 1 ∧
    1 ≤ chainC_last n k r := by
  dsimp [chainC_last]
  by_cases h1 : k + 1 ≤ n
  · rw [if_pos h1]
    refine ⟨corootC_sgl_mem (by omega), ?_, ?_⟩
    · rw [corootC_sgl_height (by omega)]; omega
    · dsimp [corootC_sgl]; rw [if_pos (by omega)]; omega
  · rw [if_neg h1]
    refine ⟨corootC_sum_mem (by omega) (by omega), ?_, ?_⟩
    · rw [corootC_sum_height (by omega) (by omega)]; omega
    · dsimp [corootC_sum]; rw [if_pos (by omega)]; omega

private def chainC_lt (n : Nat) (r : Fin n) (k : Nat) : Coroot n :=
  let h := k + 1
  if h ≤ n - 1 - r.1 then corootDiff n r.1 (r.1 + h)
  else if h = n - r.1 then corootC_sgl n r.1
  else if h ≤ 2 * n - 1 - 2 * r.1 then corootC_sum n r.1 (2 * n - r.1 - h)
  else if h = 2 * n - 2 * r.1 then corootC_sum n (r.1 - 1) (r.1 + 1)
  else if h ≤ 2 * n - r.1 then corootC_sum n (2 * n - r.1 - h) r.1
  else corootC_sum n 0 (2 * n - h)

private theorem chainC_lt_props {n : Nat} (hn : 3 ≤ n) (r : Fin n) (hr : r.1 < n - 1)
    (k : Nat) (hk : k < 2 * n - 1) :
    chainC_lt n r k ∈ posCorootsC n ∧ finSumNat (chainC_lt n r k) = k + 1 ∧
    1 ≤ chainC_lt n r k r := by
  dsimp [chainC_lt]
  by_cases h1 : k + 1 ≤ n - 1 - r.1
  · rw [if_pos h1]
    refine ⟨corootC_diff_mem (by omega) (by omega), ?_, ?_⟩
    · rw [corootDiff_height (by omega) (by omega)]; omega
    · dsimp [corootDiff]; rw [if_pos (by omega)]; omega
  · rw [if_neg h1]
    by_cases h2 : k + 1 = n - r.1
    · rw [if_pos h2]
      refine ⟨corootC_sgl_mem r.2, ?_, ?_⟩
      · rw [corootC_sgl_height r.2]; omega
      · dsimp [corootC_sgl]; rw [if_pos (by omega)]; omega
    · rw [if_neg h2]
      by_cases h3 : k + 1 ≤ 2 * n - 1 - 2 * r.1
      · rw [if_pos h3]
        refine ⟨corootC_sum_mem (by omega) (by omega), ?_, ?_⟩
        · rw [corootC_sum_height (by omega) (by omega)]; omega
        · dsimp [corootC_sum]; rw [if_neg (by omega), if_pos (by omega)]; omega
      · rw [if_neg h3]
        by_cases h4 : k + 1 = 2 * n - 2 * r.1
        · rw [if_pos h4]
          refine ⟨corootC_sum_mem (by omega) (by omega), ?_, ?_⟩
          · rw [corootC_sum_height (by omega) (by omega)]; omega
          · dsimp [corootC_sum]; rw [if_neg (by omega), if_pos (by omega)]; omega
        · rw [if_neg h4]
          by_cases h5 : k + 1 ≤ 2 * n - r.1
          · rw [if_pos h5]
            refine ⟨corootC_sum_mem (by omega) r.2, ?_, ?_⟩
            · rw [corootC_sum_height (by omega) r.2]; omega
            · dsimp [corootC_sum]; rw [if_pos (by omega)]; omega
          · rw [if_neg h5]
            refine ⟨corootC_sum_mem (by omega) (by omega), ?_, ?_⟩
            · rw [corootC_sum_height (by omega) (by omega)]; omega
            · dsimp [corootC_sum]; rw [if_pos (by omega)]; omega

private def chainD_last (n : Nat) (k : Nat) : Coroot n :=
  let h := k + 1
  if h ≤ n - 1 then corootD_last n (n - 1 - h)
  else corootD_mid n 0 (2 * n - 2 - h)

private theorem chainD_last_props {n : Nat} (hn : 4 ≤ n) (r : Fin n) (hr : r.1 = n - 1)
    (k : Nat) (hk : k < 2 * n - 3) :
    chainD_last n k ∈ posCorootsD n ∧ finSumNat (chainD_last n k) = k + 1 ∧
    1 ≤ chainD_last n k r := by
  dsimp [chainD_last]
  by_cases h1 : k + 1 ≤ n - 1
  · rw [if_pos h1]
    refine ⟨corootD_last_mem (by omega), ?_, ?_⟩
    · rw [corootD_last_height hn (by omega)]; omega
    · dsimp [corootD_last]; rw [if_pos hr]; omega
  · rw [if_neg h1]
    refine ⟨corootD_mid_mem (by omega) (by omega), ?_, ?_⟩
    · rw [corootD_mid_height hn (by omega) (by omega)]; omega
    · dsimp [corootD_mid]; rw [if_pos (Or.inl hr)]; omega

private def chainD_penult (n : Nat) (k : Nat) : Coroot n :=
  let h := k + 1
  if h ≤ n - 1 then corootDiff n (n - 1 - h) (n - 1)
  else corootD_mid n 0 (2 * n - 2 - h)

private theorem chainD_penult_props {n : Nat} (hn : 4 ≤ n) (r : Fin n) (hr : r.1 = n - 2)
    (k : Nat) (hk : k < 2 * n - 3) :
    chainD_penult n k ∈ posCorootsD n ∧ finSumNat (chainD_penult n k) = k + 1 ∧
    1 ≤ chainD_penult n k r := by
  dsimp [chainD_penult]
  by_cases h1 : k + 1 ≤ n - 1
  · rw [if_pos h1]
    refine ⟨corootD_diff_mem (by omega) (by omega), ?_, ?_⟩
    · rw [corootDiff_height (by omega) (by omega)]; omega
    · dsimp [corootDiff]; rw [if_pos (by omega)]; omega
  · rw [if_neg h1]
    refine ⟨corootD_mid_mem (by omega) (by omega), ?_, ?_⟩
    · rw [corootD_mid_height hn (by omega) (by omega)]; omega
    · dsimp [corootD_mid]; rw [if_pos (Or.inr hr)]; omega

private def chainD_lt (n : Nat) (r : Fin n) (k : Nat) : Coroot n :=
  let h := k + 1
  if h ≤ n - 1 - r.1 then corootDiff n r.1 (r.1 + h)
  else if h ≤ 2 * n - 3 - 2 * r.1 then corootD_mid n r.1 (2 * n - 2 - r.1 - h)
  else if h = 2 * n - 2 - 2 * r.1 then corootD_mid n (r.1 - 1) (r.1 + 1)
  else if h ≤ 2 * n - 2 - r.1 then corootD_mid n (2 * n - 2 - r.1 - h) r.1
  else corootD_mid n 0 (2 * n - 2 - h)

private theorem chainD_lt_props {n : Nat} (hn : 4 ≤ n) (r : Fin n) (hr : r.1 < n - 2)
    (k : Nat) (hk : k < 2 * n - 3) :
    chainD_lt n r k ∈ posCorootsD n ∧ finSumNat (chainD_lt n r k) = k + 1 ∧
    1 ≤ chainD_lt n r k r := by
  dsimp [chainD_lt]
  by_cases h1 : k + 1 ≤ n - 1 - r.1
  · rw [if_pos h1]
    refine ⟨corootD_diff_mem (by omega) (by omega), ?_, ?_⟩
    · rw [corootDiff_height (by omega) (by omega)]; omega
    · dsimp [corootDiff]; rw [if_pos (by omega)]; omega
  · rw [if_neg h1]
    by_cases h2 : k + 1 ≤ 2 * n - 3 - 2 * r.1
    · rw [if_pos h2]
      refine ⟨corootD_mid_mem (by omega) (by omega), ?_, ?_⟩
      · rw [corootD_mid_height hn (by omega) (by omega)]; omega
      · dsimp [corootD_mid]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
    · rw [if_neg h2]
      by_cases h3 : k + 1 = 2 * n - 2 - 2 * r.1
      · rw [if_pos h3]
        refine ⟨corootD_mid_mem (by omega) (by omega), ?_, ?_⟩
        · rw [corootD_mid_height hn (by omega) (by omega)]; omega
        · dsimp [corootD_mid]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
      · rw [if_neg h3]
        by_cases h4 : k + 1 ≤ 2 * n - 2 - r.1
        · rw [if_pos h4]
          refine ⟨corootD_mid_mem (by omega) (by omega), ?_, ?_⟩
          · rw [corootD_mid_height hn (by omega) (by omega)]; omega
          · dsimp [corootD_mid]; rw [if_neg (by omega), if_pos (by omega)]; omega
        · rw [if_neg h4]
          refine ⟨corootD_mid_mem (by omega) (by omega), ?_, ?_⟩
          · rw [corootD_mid_height hn (by omega) (by omega)]; omega
          · dsimp [corootD_mid]; rw [if_neg (by omega), if_pos (by omega)]; omega

private def excChainOf {n : Nat} (L : List (Coroot n)) (idxs : List Nat) (k : Nat) : Coroot n :=
  L.getD (idxs.getD k 0) (fun _ => 0)

private theorem excChain_valid {n : Nat} (L : List (Coroot n)) (r : Fin n) (idxs : List Nat)
    (hcheck : (List.range n).all (fun k =>
      decide (excChainOf L idxs k ∈ L ∧ finSumNat (excChainOf L idxs k) = k + 1 ∧
        1 ≤ excChainOf L idxs k r)) = true) :
    ∀ k < n, excChainOf L idxs k ∈ L ∧ finSumNat (excChainOf L idxs k) = k + 1 ∧
      1 ≤ excChainOf L idxs k r := by
  intro k hk
  exact of_decide_eq_true (List.all_eq_true.mp hcheck k (mem_range_iff.mpr hk))

private def g2ChainIdxs (r : Fin 2) : List Nat :=
  match r.1 with | 0 => [1, 2] | _ => [0, 2]

private def f4ChainIdxs (r : Fin 4) : List Nat :=
  match r.1 with
  | 0 => [3, 6, 9, 11] | 1 => [2, 5, 7, 10]
  | 2 => [1, 4, 7, 10] | _ => [0, 4, 7, 10]

private def e6ChainIdxs (r : Fin 6) : List Nat :=
  match r.1 with
  | 0 => [5, 10, 15, 19, 23, 26] | 1 => [4, 9, 13, 17, 21, 25]
  | 2 => [3, 8, 12, 16, 21, 25]  | 3 => [2, 7, 11, 16, 21, 25]
  | 4 => [1, 6, 11, 16, 21, 25]  | _ => [0, 6, 11, 16, 21, 25]

private def e7ChainIdxs (r : Fin 7) : List Nat :=
  match r.1 with
  | 0 => [6, 12, 18, 23, 29, 33, 38] | 1 => [5, 11, 16, 21, 26, 31, 36]
  | 2 => [4, 10, 15, 20, 25, 31, 36] | 3 => [3, 9, 14, 19, 25, 31, 36]
  | 4 => [2, 8, 13, 19, 25, 31, 36]  | 5 => [1, 7, 13, 19, 25, 31, 36]
  | _ => [0, 7, 13, 19, 25, 31, 36]

private def e8ChainIdxs (r : Fin 8) : List Nat :=
  match r.1 with
  | 0 => [7, 14, 21, 27, 34, 40, 46, 52] | 1 => [6, 13, 19, 25, 31, 37, 43, 50]
  | 2 => [5, 12, 18, 24, 30, 36, 43, 50] | 3 => [4, 11, 17, 23, 29, 36, 43, 50]
  | 4 => [3, 10, 16, 22, 29, 36, 43, 50] | 5 => [2, 9, 15, 22, 29, 36, 43, 50]
  | 6 => [1, 8, 15, 22, 29, 36, 43, 50]  | _ => [0, 8, 15, 22, 29, 36, 43, 50]

private theorem part3 (X : CartanType) (m : Fin X.rank → Nat) (hm : IsNontrivialWeight m) :
    (X.rank + weightSum m) * weylDen X ≤ weylNum X m := by
  rcases hm with ⟨r, hmr⟩
  cases X with
  | A n hn =>
    exact chain_implies_weightSum_bound (.A n hn) r n hn (chainA n r)
      (fun k hk => (chainA_props r k hk).1)
      (fun k hk => (chainA_props r k hk).2.1)
      (fun k hk => (chainA_props r k hk).2.2) m hmr
  | B n hn =>
    dsimp [CartanType.rank] at r ⊢
    by_cases hr : r.1 < n - 1
    · exact chain_implies_weightSum_bound (.B n hn) r n (by omega) (chainB_lt n r)
        (fun k hk => (chainB_lt_props hn r hr k (by omega)).1)
        (fun k hk => (chainB_lt_props hn r hr k (by omega)).2.1)
        (fun k hk => (chainB_lt_props hn r hr k (by omega)).2.2) m hmr
    · have hr' : r.1 = n - 1 := by omega
      exact chain_implies_weightSum_bound (.B n hn) r n (by omega) (chainB_last n)
        (fun k hk => (chainB_last_props hn r hr' k (by omega)).1)
        (fun k hk => (chainB_last_props hn r hr' k (by omega)).2.1)
        (fun k hk => (chainB_last_props hn r hr' k (by omega)).2.2) m hmr
  | C n hn =>
    dsimp [CartanType.rank] at r ⊢
    by_cases hr : r.1 < n - 1
    · exact chain_implies_weightSum_bound (.C n hn) r n (by omega) (chainC_lt n r)
        (fun k hk => (chainC_lt_props hn r hr k (by omega)).1)
        (fun k hk => (chainC_lt_props hn r hr k (by omega)).2.1)
        (fun k hk => (chainC_lt_props hn r hr k (by omega)).2.2) m hmr
    · have hr' : r.1 = n - 1 := by omega
      exact chain_implies_weightSum_bound (.C n hn) r n (by omega) (chainC_last n)
        (fun k hk => (chainC_last_props hn r hr' k (by omega)).1)
        (fun k hk => (chainC_last_props hn r hr' k (by omega)).2.1)
        (fun k hk => (chainC_last_props hn r hr' k (by omega)).2.2) m hmr
  | D n hn =>
    dsimp [CartanType.rank] at r ⊢
    by_cases hr1 : r.1 = n - 1
    · exact chain_implies_weightSum_bound (.D n hn) r n (by omega) (chainD_last n)
        (fun k hk => (chainD_last_props hn r hr1 k (by omega)).1)
        (fun k hk => (chainD_last_props hn r hr1 k (by omega)).2.1)
        (fun k hk => (chainD_last_props hn r hr1 k (by omega)).2.2) m hmr
    · by_cases hr2 : r.1 = n - 2
      · exact chain_implies_weightSum_bound (.D n hn) r n (by omega) (chainD_penult n)
          (fun k hk => (chainD_penult_props hn r hr2 k (by omega)).1)
          (fun k hk => (chainD_penult_props hn r hr2 k (by omega)).2.1)
          (fun k hk => (chainD_penult_props hn r hr2 k (by omega)).2.2) m hmr
      · have hr3 : r.1 < n - 2 := by omega
        exact chain_implies_weightSum_bound (.D n hn) r n (by omega) (chainD_lt n r)
          (fun k hk => (chainD_lt_props hn r hr3 k (by omega)).1)
          (fun k hk => (chainD_lt_props hn r hr3 k (by omega)).2.1)
          (fun k hk => (chainD_lt_props hn r hr3 k (by omega)).2.2) m hmr
  | G2 =>
    have hch : ∀ r : Fin 2, ∀ k < 2,
        excChainOf posCorootsG2 (g2ChainIdxs r) k ∈ posCorootsG2 ∧
        finSumNat (excChainOf posCorootsG2 (g2ChainIdxs r) k) = k + 1 ∧
        1 ≤ excChainOf posCorootsG2 (g2ChainIdxs r) k r :=
      fun r => excChain_valid posCorootsG2 r (g2ChainIdxs r) (by revert r; decide)
    exact chain_implies_weightSum_bound .G2 r 2 (by omega) (excChainOf posCorootsG2 (g2ChainIdxs r))
      (fun k hk => (hch r k hk).1) (fun k hk => (hch r k hk).2.1) (fun k hk => (hch r k hk).2.2) m hmr
  | F4 =>
    have hch : ∀ r : Fin 4, ∀ k < 4,
        excChainOf posCorootsF4 (f4ChainIdxs r) k ∈ posCorootsF4 ∧
        finSumNat (excChainOf posCorootsF4 (f4ChainIdxs r) k) = k + 1 ∧
        1 ≤ excChainOf posCorootsF4 (f4ChainIdxs r) k r :=
      fun r => excChain_valid posCorootsF4 r (f4ChainIdxs r) (by revert r; decide)
    exact chain_implies_weightSum_bound .F4 r 4 (by omega) (excChainOf posCorootsF4 (f4ChainIdxs r))
      (fun k hk => (hch r k hk).1) (fun k hk => (hch r k hk).2.1) (fun k hk => (hch r k hk).2.2) m hmr
  | E6 =>
    have hch : ∀ r : Fin 6, ∀ k < 6,
        excChainOf posCorootsE6 (e6ChainIdxs r) k ∈ posCorootsE6 ∧
        finSumNat (excChainOf posCorootsE6 (e6ChainIdxs r) k) = k + 1 ∧
        1 ≤ excChainOf posCorootsE6 (e6ChainIdxs r) k r :=
      fun r => excChain_valid posCorootsE6 r (e6ChainIdxs r) (by revert r; decide)
    exact chain_implies_weightSum_bound .E6 r 6 (by omega) (excChainOf posCorootsE6 (e6ChainIdxs r))
      (fun k hk => (hch r k hk).1) (fun k hk => (hch r k hk).2.1) (fun k hk => (hch r k hk).2.2) m hmr
  | E7 =>
    have hch : ∀ r : Fin 7, ∀ k < 7,
        excChainOf posCorootsE7 (e7ChainIdxs r) k ∈ posCorootsE7 ∧
        finSumNat (excChainOf posCorootsE7 (e7ChainIdxs r) k) = k + 1 ∧
        1 ≤ excChainOf posCorootsE7 (e7ChainIdxs r) k r :=
      fun r => excChain_valid posCorootsE7 r (e7ChainIdxs r) (by revert r; decide)
    exact chain_implies_weightSum_bound .E7 r 7 (by omega) (excChainOf posCorootsE7 (e7ChainIdxs r))
      (fun k hk => (hch r k hk).1) (fun k hk => (hch r k hk).2.1) (fun k hk => (hch r k hk).2.2) m hmr
  | E8 =>
    have hch : ∀ r : Fin 8, ∀ k < 8,
        excChainOf posCorootsE8 (e8ChainIdxs r) k ∈ posCorootsE8 ∧
        finSumNat (excChainOf posCorootsE8 (e8ChainIdxs r) k) = k + 1 ∧
        1 ≤ excChainOf posCorootsE8 (e8ChainIdxs r) k r :=
      fun r => excChain_valid posCorootsE8 r (e8ChainIdxs r) (by revert r; decide)
    exact chain_implies_weightSum_bound .E8 r 8 (by omega) (excChainOf posCorootsE8 (e8ChainIdxs r))
      (fun k hk => (hch r k hk).1) (fun k hk => (hch r k hk).2.1) (fun k hk => (hch r k hk).2.2) m hmr

/-! ## Section 4: Part 2 — Exact Sharp Minimal Nontrivial Dimension Bounds & Attainment -/

/-- For `E8`, exact attainment at `r = 7` via `listProd_filter_eq` on the 57 active coroots. -/
private theorem e8_attain_7_aux :
    listProd (posCorootsE8.map (fun c => corootEval c (fun i => fundWeight (⟨7, by decide⟩ : Fin 8) i + 1))) =
    248 * listProd (posCorootsE8.map (fun c => corootEval c (fun _ => 1))) := by
  let r : Fin 8 := ⟨7, by decide⟩
  let p : Coroot 8 → Bool := fun c => decide (0 < c r)
  have hfilt := listProd_filter_eq posCorootsE8 p
    (fun c => corootEval c (fun _ => 1))
    (fun c => corootEval c (fun i => fundWeight r i + 1))
    (fun c _ hc => by
      have h0 : c r = 0 := by
        by_cases hpos : 0 < c r
        · rw [show p c = true from decide_eq_true hpos] at hc; exact absurd hc (by decide)
        · omega
      rw [corootEval_succ, corootEval_fundWeight, h0, Nat.zero_add, corootEval_one])
  have hratio : listProd ((posCorootsE8.filter p).map (fun c => corootEval c (fun i => fundWeight r i + 1))) =
      248 * listProd ((posCorootsE8.filter p).map (fun c => corootEval c (fun _ => 1))) := by
    decide
  have hden_pos : 0 < listProd ((posCorootsE8.filter p).map (fun c => corootEval c (fun _ => 1))) := by
    decide
  rw [hratio] at hfilt
  generalize listProd ((posCorootsE8.filter p).map (fun c => corootEval c (fun _ => 1))) = A at hfilt hden_pos
  generalize listProd (posCorootsE8.map (fun c => corootEval c (fun i => fundWeight r i + 1))) = N at hfilt ⊢
  generalize listProd (posCorootsE8.map (fun c => corootEval c (fun _ => 1))) = D at hfilt ⊢
  have hL : A * N = A * (248 * D) := by
    calc A * N = 248 * A * D := hfilt
      _ = A * (248 * D) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
  exact Nat.eq_of_mul_eq_mul_left hden_pos hL

private theorem weylNum_E8 (m : Fin CartanType.E8.rank → Nat) :
    weylNum .E8 m = listProd (posCorootsE8.map (fun c => corootEval c (fun i => m i + 1))) := rfl

private theorem weylDen_E8 :
    weylDen .E8 = listProd (posCorootsE8.map (fun c => corootEval c (fun _ => 1))) := rfl

private theorem e8_attain_7 :
    weylNum .E8 (fundWeight (⟨7, by decide⟩ : Fin CartanType.E8.rank)) = 248 * weylDen .E8 :=
  (weylNum_E8 (fundWeight (⟨7, by decide⟩ : Fin CartanType.E8.rank))).trans
    (e8_attain_7_aux.trans (congrArg (248 * ·) weylDen_E8.symm))

private theorem posCorootsE8_length : posCorootsE8.length = 120 := rfl

private theorem list_getD_mem {α : Type} : ∀ (l : List α) (k : Nat) (d : α), k < l.length → l.getD k d ∈ l
  | [], _, _, hk => nomatch hk
  | _ :: _, 0, _, _ => List.Mem.head _
  | _ :: t, k + 1, d, hk => List.Mem.tail _ (list_getD_mem t k d (Nat.lt_of_succ_lt_succ hk))

/-- Helper: verify `248 * weylDen .E8 ≤ weylNum .E8 (fundWeight r)` via a tiny index sublist. -/
private theorem e8_sublist_bound (r : Fin 8) (idxs : List Nat)
    (hnd : (idxs.map (fun k => posCorootsE8.getD k (fun _ => 0))).Nodup)
    (hsub : idxs.all (fun k => decide (k < 120)) = true)
    (hge : 248 * listProd ((idxs.map (fun k => posCorootsE8.getD k (fun _ => 0))).map
        (fun c => corootEval c (fun _ => 1))) ≤
      listProd ((idxs.map (fun k => posCorootsE8.getD k (fun _ => 0))).map
        (fun c => corootEval c (fun i => fundWeight r i + 1))))
    (hpos : 0 < listProd ((idxs.map (fun k => posCorootsE8.getD k (fun _ => 0))).map
        (fun c => corootEval c (fun _ => 1)))) :
    248 * weylDen .E8 ≤ weylNum .E8 (fundWeight r) := by
  let S := idxs.map (fun k => posCorootsE8.getD k (fun _ => 0))
  have hS_sub : ∀ c ∈ S, c ∈ posCorootsE8 := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨k, hk, rfl⟩
    exact list_getD_mem posCorootsE8 k (fun _ => 0) (posCorootsE8_length ▸ of_decide_eq_true (List.all_eq_true.mp hsub k hk))
  have hratio := listProd_sublist_ratio S posCorootsE8
    (fun c => corootEval c (fun _ => 1))
    (fun c => corootEval c (fun i => fundWeight r i + 1))
    hnd hS_sub (fun c _ => corootEval_mono c (fun i => by omega))
  have hfinal : 248 * weylDen .E8 * listProd (S.map (fun c => corootEval c (fun _ => 1))) ≤
      weylNum .E8 (fundWeight r) * listProd (S.map (fun c => corootEval c (fun _ => 1))) := by
    have h1 := Nat.mul_le_mul_right (weylDen .E8) hge
    have hL : 248 * weylDen .E8 * listProd (S.map (fun c => corootEval c (fun _ => 1))) =
        248 * listProd (S.map (fun c => corootEval c (fun _ => 1))) * weylDen .E8 := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (weylDen .E8)]
    rw [hL]
    exact Nat.le_trans h1 hratio
  exact Nat.le_of_mul_le_mul_right hfinal hpos

private theorem part2_lower_fund (X : CartanType) (r : Fin X.rank) :
    minNontrivialDim X * weylDen X ≤ weylNum X (fundWeight r) := by
  cases X with
  | A n hn =>
    have h := part3 (.A n hn) (fundWeight r) ⟨r, by dsimp [fundWeight]; rw [if_pos rfl]; omega⟩
    have hw : weightSum (fundWeight r) = 1 := finSumNat_single r 1
    rw [hw] at h
    exact h
  | B n hn =>
    dsimp [CartanType.rank] at r ⊢
    by_cases hr : r.1 < n - 1
    · have h := chain_implies_fund_bound (.B n hn) r (2 * n - 1) (by omega) 1 (chainB_lt n r)
        (fun k hk => (chainB_lt_props hn r hr k hk).1)
        (fun k hk => (chainB_lt_props hn r hr k hk).2.1)
        (fun k hk => (chainB_lt_props hn r hr k hk).2.2)
        (chainB_lt_last hn r hr)
      have hle : minNontrivialDim (.B n hn) ≤ 2 * n - 1 + 1 + 1 := by
        dsimp [minNontrivialDim]; split <;> omega
      exact Nat.le_trans (Nat.mul_le_mul_right (weylDen (.B n hn)) hle) h
    · have hr' : r.1 = n - 1 := by omega
      by_cases hn2 : n = 2
      · subst hn2
        have h := chain_implies_fund_bound (.B 2 hn) r 3 (by omega) 0 (chainB_last 2)
          (fun k hk => (chainB_last_props hn r hr' k hk).1)
          (fun k hk => (chainB_last_props hn r hr' k hk).2.1)
          (fun k hk => (chainB_last_props hn r hr' k hk).2.2)
          ((chainB_last_props hn r hr' 2 (by omega)).2.2)
        dsimp [minNontrivialDim]; exact h
      · have hn3 : 3 ≤ n := by omega
        have hmin : minNontrivialDim (.B n hn) = 2 * n + 1 := by
          dsimp [minNontrivialDim]; rw [if_neg hn2]
        rw [hmin]
        refine chain_plus_extra_fund_bound (.B n hn) r (2 * n - 1) (2 * n + 1) (2 * n - 3)
          (by omega) (by omega) (chainB_last n) (corootB_sum n 0 2)
          (fun k hk => (chainB_last_props hn r hr' k hk).1)
          (fun k hk => (chainB_last_props hn r hr' k hk).2.1)
          (fun k hk => (chainB_last_props hn r hr' k hk).2.2)
          (corootB_sum_mem (by omega) (by omega))
          (by dsimp [CartanType.rank]; rw [corootB_sum_height hn (by omega) (by omega)]; omega)
          (by dsimp [corootB_sum]; rw [if_pos hr']; omega)
          (fun k hk heq => by
            dsimp [CartanType.rank] at heq
            have hht1 : finSumNat (corootB_sum n 0 2) = 2 * n - 3 := by
              rw [corootB_sum_height hn (by omega) (by omega)]; omega
            have hht2 : finSumNat (chainB_last n k) = k + 1 :=
              (chainB_last_props hn r hr' k hk).2.1
            have hkval : k + 1 = 2 * n - 3 := by
              have := congrArg finSumNat heq; omega
            have h0 := congrFun heq ⟨0, by omega⟩
            dsimp [corootB_sum, chainB_last] at h0
            have hodd : (k + 1) % 2 = 1 := by omega
            rw [if_pos hodd] at h0
            have hdiv : (2 * n - 1 - (k + 1)) / 2 = 1 := by omega
            rw [hdiv] at h0
            dsimp [corootB_dbl] at h0
            rw [if_neg (by omega), if_neg (by omega)] at h0
            omega)
          (by
            have : (2 * n + 1) * (2 * n - 3) + 3 = (2 * n) * (2 * n - 2) := by
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
              have h1 : 2 * (m + 3) - 3 = 2 * m + 3 := by omega
              have h2 : 2 * (m + 3) - 2 = 2 * m + 4 := by omega
              rw [h1, h2]
              simp only [Nat.add_mul, Nat.mul_add]
              omega
            have h1 : 2 * n - 1 + 1 = 2 * n := by omega
            have h2 : 2 * n - 3 + 1 = 2 * n - 2 := by omega
            rw [h1, h2]; omega)
  | C n hn =>
    dsimp [minNontrivialDim, CartanType.rank] at r ⊢
    have h2n : 2 * n - 1 + 1 + 0 = 2 * n := by omega
    rw [← h2n]
    by_cases hr : r.1 < n - 1
    · exact chain_implies_fund_bound (.C n hn) r (2 * n - 1) (by omega) 0 (chainC_lt n r)
        (fun k hk => (chainC_lt_props hn r hr k hk).1)
        (fun k hk => (chainC_lt_props hn r hr k hk).2.1)
        (fun k hk => (chainC_lt_props hn r hr k hk).2.2)
        ((chainC_lt_props hn r hr (2 * n - 1 - 1) (by omega)).2.2)
    · have hr' : r.1 = n - 1 := by omega
      exact chain_implies_fund_bound (.C n hn) r (2 * n - 1) (by omega) 0 (chainC_last n)
        (fun k hk => (chainC_last_props hn r hr' k hk).1)
        (fun k hk => (chainC_last_props hn r hr' k hk).2.1)
        (fun k hk => (chainC_last_props hn r hr' k hk).2.2)
        ((chainC_last_props hn r hr' (2 * n - 1 - 1) (by omega)).2.2)
  | D n hn =>
    dsimp [minNontrivialDim, CartanType.rank] at r ⊢
    by_cases hr1 : r.1 = n - 1
    · refine chain_plus_extra_fund_bound (.D n hn) r (2 * n - 3) (2 * n) 3
        (by omega) (by omega) (chainD_last n) (corootD_mid n (n - 3) (n - 2))
        (fun k hk => (chainD_last_props hn r hr1 k hk).1)
        (fun k hk => (chainD_last_props hn r hr1 k hk).2.1)
        (fun k hk => (chainD_last_props hn r hr1 k hk).2.2)
        (corootD_mid_mem (by omega) (by omega))
        (by dsimp [CartanType.rank]; rw [corootD_mid_height hn (by omega) (by omega)]; omega)
        (by dsimp [corootD_mid]; rw [if_pos (Or.inl hr1)]; omega)
        (fun k hk heq => by
          dsimp [CartanType.rank] at heq
          have hht1 : finSumNat (corootD_mid n (n - 3) (n - 2)) = 3 := by
            rw [corootD_mid_height hn (by omega) (by omega)]; omega
          have hht2 := (chainD_last_props hn r hr1 k hk).2.1
          have hkval : k + 1 = 3 := by have := congrArg finSumNat heq; omega
          have hpen := congrFun heq ⟨n - 2, by omega⟩
          dsimp [corootD_mid, chainD_last] at hpen
          have hcond : k + 1 ≤ n - 1 := by omega
          rw [if_pos (Or.inr rfl), if_pos hcond] at hpen
          dsimp [corootD_last] at hpen
          rw [if_neg (by omega), if_neg (by omega)] at hpen
          omega)
        (by omega)
    · by_cases hr2 : r.1 = n - 2
      · refine chain_plus_extra_fund_bound (.D n hn) r (2 * n - 3) (2 * n) 3
          (by omega) (by omega) (chainD_penult n) (corootD_mid n (n - 3) (n - 2))
          (fun k hk => (chainD_penult_props hn r hr2 k hk).1)
          (fun k hk => (chainD_penult_props hn r hr2 k hk).2.1)
          (fun k hk => (chainD_penult_props hn r hr2 k hk).2.2)
          (corootD_mid_mem (by omega) (by omega))
          (by dsimp [CartanType.rank]; rw [corootD_mid_height hn (by omega) (by omega)]; omega)
          (by dsimp [corootD_mid]; rw [if_pos (Or.inr hr2)]; omega)
          (fun k hk heq => by
            dsimp [CartanType.rank] at heq
            have hht1 : finSumNat (corootD_mid n (n - 3) (n - 2)) = 3 := by
              rw [corootD_mid_height hn (by omega) (by omega)]; omega
            have hht2 := (chainD_penult_props hn r hr2 k hk).2.1
            have hkval : k + 1 = 3 := by have := congrArg finSumNat heq; omega
            have hlast := congrFun heq ⟨n - 1, by omega⟩
            dsimp [corootD_mid, chainD_penult] at hlast
            have hcond : k + 1 ≤ n - 1 := by omega
            rw [if_pos (Or.inl rfl), if_pos hcond] at hlast
            dsimp [corootDiff] at hlast
            rw [if_neg (by omega)] at hlast
            omega)
          (by omega)
      · have hr3 : r.1 < n - 2 := by omega
        refine chain_plus_extra_fund_bound (.D n hn) r (2 * n - 3) (2 * n) (n - 1 - r.1)
          (by omega) (by omega) (chainD_lt n r) (corootD_last n r.1)
          (fun k hk => (chainD_lt_props hn r hr3 k hk).1)
          (fun k hk => (chainD_lt_props hn r hr3 k hk).2.1)
          (fun k hk => (chainD_lt_props hn r hr3 k hk).2.2)
          (corootD_last_mem (by omega))
          (by dsimp [CartanType.rank]; exact corootD_last_height hn (by omega))
          (by dsimp [corootD_last]; rw [if_neg (by omega), if_pos (by omega)]; omega)
          (fun k hk heq => by
            dsimp [CartanType.rank] at heq
            have hht1 := corootD_last_height hn (by omega : r.1 < n - 1)
            have hht2 := (chainD_lt_props hn r hr3 k hk).2.1
            have hkval : k + 1 = n - 1 - r.1 := by have := congrArg finSumNat heq; omega
            have hlast := congrFun heq ⟨n - 1, by omega⟩
            dsimp [corootD_last, chainD_lt] at hlast
            have hcond : k + 1 ≤ n - 1 - r.1 := by omega
            rw [if_pos rfl, if_pos hcond] at hlast
            dsimp [corootDiff] at hlast
            rw [if_neg (by omega)] at hlast
            omega)
          (by
            have h1 : 2 * n - 3 + 1 = 2 * (n - 1) := by omega
            have h2 : n - 1 - r.1 ≤ n - 1 := by omega
            rw [h1]
            have h3 : 2 * n * (n - 1 - r.1) + 2 * r.1 ≤ 2 * (n - 1) * (n - 1 - r.1 + 1) := by
              have h4 : (2 * n) * (n - 1 - r.1) = 2 * (n - 1) * (n - 1 - r.1) + 2 * (n - 1 - r.1) := by
                rw [show 2 * n = 2 * (n - 1) + 2 by omega, Nat.add_mul]
              rw [h4, Nat.mul_add, Nat.mul_one]
              omega
            omega)
  | G2 => revert r; decide
  | F4 => revert r; decide
  | E6 => revert r; decide
  | E7 => revert r; decide
  | E8 =>
    dsimp [minNontrivialDim]
    match r with
    | ⟨0, _⟩ =>
      exact e8_sublist_bound ⟨0, by decide⟩
        [7, 14, 21, 27, 28, 34, 35, 40, 41, 42, 46, 47, 48, 49, 52, 53, 54, 55, 58, 59, 60, 61,
         63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80]
        (by decide) (by decide) (by decide) (by decide)
    | ⟨1, _⟩ =>
      exact e8_sublist_bound ⟨1, by decide⟩
        [6, 13, 19, 20, 25, 26, 28, 31, 32, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 47, 48, 49,
         50, 51, 52, 53, 54, 55, 56, 57]
        (by decide) (by decide) (by decide) (by decide)
    | ⟨2, _⟩ =>
      exact e8_sublist_bound ⟨2, by decide⟩
        [5, 12, 14, 18, 20, 21, 24, 26, 27, 28, 30, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43,
         44, 45, 46]
        (by decide) (by decide) (by decide) (by decide)
    | ⟨3, _⟩ =>
      exact e8_sublist_bound ⟨3, by decide⟩
        [4, 11, 12, 13, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
        (by decide) (by decide) (by decide) (by decide)
    | ⟨4, _⟩ =>
      exact e8_sublist_bound ⟨4, by decide⟩
        [3, 10, 11, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37]
        (by decide) (by decide) (by decide) (by decide)
    | ⟨5, _⟩ =>
      exact e8_sublist_bound ⟨5, by decide⟩
        [2, 9, 10, 15, 16, 17, 22, 23, 24, 25, 29, 30, 31, 32, 34, 36, 37, 38, 39, 40, 41, 43,
         44, 45, 46]
        (by decide) (by decide) (by decide) (by decide)
    | ⟨6, _⟩ =>
      exact e8_sublist_bound ⟨6, by decide⟩
        [1, 8, 9, 15, 16, 22, 23, 29, 30, 31, 36, 37, 38, 40, 43, 44, 46, 47, 50, 51, 52, 53,
         56, 57, 58, 59, 60, 62, 63, 64, 65]
        (by decide) (by decide) (by decide) (by decide)
    | ⟨7, _⟩ => exact Nat.le_of_eq e8_attain_7.symm

private theorem part2_lower (X : CartanType) (m : Fin X.rank → Nat) (hm : IsNontrivialWeight m) :
    minNontrivialDim X * weylDen X ≤ weylNum X m := by
  rcases hm with ⟨r, hmr⟩
  have hle : ∀ i : Fin X.rank, fundWeight r i ≤ m i := by
    intro i; dsimp [fundWeight]
    by_cases hi : i = r
    · subst hi; rw [if_pos rfl]; omega
    · rw [if_neg hi]; omega
  exact Nat.le_trans (part2_lower_fund X r) ((part1 X).2.1 (fundWeight r) m hle)

/-! ### Part 2b: Exact Attainment via Active-Set Telescoping -/

/-- Exact telescoping product `prod_{d < k} (a + d + 1) * ...`:
`a * prod_{d < k} (a + d + 1) = (a + k) * prod_{d < k} (a + d)`. -/
private theorem range_telescope_up (a : Nat) : ∀ k : Nat,
    a * listProd ((List.range k).map (fun d => a + d + 1)) =
    (a + k) * listProd ((List.range k).map (fun d => a + d))
  | 0 => by simp only [List.range, List.range.loop, List.map_nil, listProd]; omega
  | k + 1 => by
    rw [range_succ_eq k, List.map_append, List.map_append, listProd_append, listProd_append]
    simp only [List.map_cons, List.map_nil, listProd]
    rw [Nat.mul_one, Nat.mul_one]
    have ih := range_telescope_up a k
    have hL : a * (listProd ((List.range k).map (fun d => a + d + 1)) * (a + k + 1)) =
        (a * listProd ((List.range k).map (fun d => a + d + 1))) * (a + k + 1) := by ac_rfl
    have hR : (a + (k + 1)) * (listProd ((List.range k).map (fun d => a + d)) * (a + k)) =
        (a + k) * listProd ((List.range k).map (fun d => a + d)) * (a + k + 1) := by
      have : a + (k + 1) = a + k + 1 := by omega
      rw [this]; ac_rfl
    rw [hL, ih, hR]

/-- Exact descending telescoping product:
`(b - k) * prod_{d < k} (b - d) = b * prod_{d < k} (b - 1 - d)` when `k < b`. -/
private theorem range_telescope_down (b : Nat) : ∀ k : Nat, k < b →
    (b - k) * listProd ((List.range k).map (fun d => b - d)) =
    b * listProd ((List.range k).map (fun d => b - 1 - d))
  | 0, _ => by simp only [List.range, List.range.loop, List.map_nil, listProd]; omega
  | k + 1, hk => by
    rw [range_succ_eq k, List.map_append, List.map_append, listProd_append, listProd_append]
    simp only [List.map_cons, List.map_nil, listProd]
    rw [Nat.mul_one, Nat.mul_one]
    have ih := range_telescope_down b k (by omega)
    have hsub : b - (k + 1) = b - 1 - k := by omega
    have hL : (b - (k + 1)) * (listProd ((List.range k).map (fun d => b - d)) * (b - k)) =
        ((b - k) * listProd ((List.range k).map (fun d => b - d))) * (b - 1 - k) := by
      rw [hsub]; ac_rfl
    have hR : b * (listProd ((List.range k).map (fun d => b - 1 - d)) * (b - 1 - k)) =
        (b * listProd ((List.range k).map (fun d => b - 1 - d))) * (b - 1 - k) := by ac_rfl
    rw [hL, ih, hR]

private theorem filter_flatMap_eq {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).filter p = l.flatMap (fun a => (f a).filter p) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.filter_append, ih]

private theorem filter_eq_nil_of_false {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ x ∈ l, p x = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (List.Mem.head _)
    rw [List.filter_cons_of_neg (by rw [ha]; decide)]
    exact ih (fun x hx => h x (List.Mem.tail _ hx))

private theorem filter_eq_self_of_true {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ x ∈ l, p x = true) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (List.Mem.head _)
    rw [List.filter_cons_of_pos ha, ih (fun x hx => h x (List.Mem.tail _ hx))]

private theorem range_pos_eq_cons (n : Nat) (hn : 1 ≤ n) :
    List.range n = 0 :: (List.range (n - 1)).map (fun i => i + 1) := by
  cases n with
  | zero => omega
  | succ m =>
    dsimp
    have h : ∀ k, List.range (k + 1) = 0 :: (List.range k).map (fun i => i + 1) := by
      intro k; induction k with
      | zero => rfl
      | succ k' ih =>
        calc List.range (k' + 2)
            = List.range (k' + 1) ++ [k' + 1] := range_succ_eq (k' + 1)
          _ = (0 :: (List.range k').map (fun i => i + 1)) ++ [k' + 1] := by rw [ih]
          _ = 0 :: ((List.range k' ++ [k']).map (fun i => i + 1)) := by rw [List.map_append]; rfl
          _ = 0 :: (List.range (k' + 1)).map (fun i => i + 1) := by rw [← range_succ_eq k']
    exact h m

/-- Exact attainment for `A_n`, `B_n`, `C_n`, `D_n` at `fundWeight 0` (and `B_2` at `fundWeight 1`). -/
private theorem attain_from_filter (X : CartanType) (r : Fin X.rank) (K : Nat)
    (hfilt_eq : listProd (((posCoroots X).filter (fun c => decide (0 < c r))).map
        (fun c => corootEval c (fun i => fundWeight r i + 1))) =
      K * listProd (((posCoroots X).filter (fun c => decide (0 < c r))).map
        (fun c => corootEval c (fun _ => 1)))) :
    weylNum X (fundWeight r) = K * weylDen X := by
  let p : Coroot X.rank → Bool := fun c => decide (0 < c r)
  have hfeq := listProd_filter_eq (posCoroots X) p
    (fun c => corootEval c (fun _ => 1))
    (fun c => corootEval c (fun i => fundWeight r i + 1))
    (fun c _ hc => by
      have h0 : c r = 0 := by
        by_cases hpos : 0 < c r
        · rw [show p c = true from decide_eq_true hpos] at hc; exact absurd hc (by decide)
        · omega
      rw [corootEval_succ, corootEval_fundWeight, h0, Nat.zero_add, corootEval_one])
  have hden_pos : 0 < listProd (((posCoroots X).filter p).map (fun c => corootEval c (fun _ => 1))) := by
    apply listProd_pos
    intro a ha
    rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
    have hcpos := posCoroots_nontrivial X c (List.mem_filter.mp hc).1
    exact corootEval_pos c _ hcpos (fun _ => Nat.zero_lt_one)
  rw [hfilt_eq] at hfeq
  dsimp [weylNum, weylDen]
  have hL : listProd (((posCoroots X).filter p).map (fun c => corootEval c (fun _ => 1))) *
      listProd ((posCoroots X).map (fun c => corootEval c (fun i => fundWeight r i + 1))) =
      listProd (((posCoroots X).filter p).map (fun c => corootEval c (fun _ => 1))) *
      (K * listProd ((posCoroots X).map (fun c => corootEval c (fun _ => 1)))) := by
    have hR : K * listProd (((posCoroots X).filter p).map (fun c => corootEval c (fun _ => 1))) *
        listProd ((posCoroots X).map (fun c => corootEval c (fun _ => 1))) =
        listProd (((posCoroots X).filter p).map (fun c => corootEval c (fun _ => 1))) *
        (K * listProd ((posCoroots X).map (fun c => corootEval c (fun _ => 1)))) := by ac_rfl
    exact hfeq.trans hR
  exact Nat.eq_of_mul_eq_mul_left hden_pos hL

private theorem part2_attain (X : CartanType) :
    ∃ m : Fin X.rank → Nat, IsNontrivialWeight m ∧
      weylNum X m = minNontrivialDim X * weylDen X := by
  cases X with
  | A n hn =>
    dsimp [CartanType.rank]
    let r0 : Fin n := ⟨0, by omega⟩
    refine ⟨fundWeight r0, ⟨r0, by dsimp [fundWeight]; omega⟩, ?_⟩
    apply attain_from_filter (.A n hn) r0 (n + 1)
    let p : Coroot n → Bool := fun c => decide (0 < c r0)
    have hf : (posCorootsA n).filter p = (List.range n).map (fun d => corootA n 0 d) := by
      dsimp [posCorootsA]
      rw [filter_flatMap_eq]
      rw [show (List.range n).flatMap (fun i => ((List.range (n - i)).map (fun d (k : Fin n) => if i ≤ k.1 ∧ k.1 ≤ i + d then 1 else 0)).filter p) = ((0 :: (List.range (n - 1)).map (fun i => i + 1)).flatMap (fun i => ((List.range (n - i)).map (fun d (k : Fin n) => if i ≤ k.1 ∧ k.1 ≤ i + d then 1 else 0)).filter p)) by rw [← range_pos_eq_cons n hn]]
      rw [List.flatMap_cons]
      have htail : ((List.range (n - 1)).map (fun i => i + 1)).flatMap (fun i =>
          ((List.range (n - i)).map (fun d (k : Fin n) => if i ≤ k.1 ∧ k.1 ≤ i + d then 1 else 0)).filter p) = [] := by
        have hnil : ∀ l : List Nat, (∀ i ∈ l, 1 ≤ i) →
            l.flatMap (fun i => ((List.range (n - i)).map
              (fun d (k : Fin n) => if i ≤ k.1 ∧ k.1 ≤ i + d then 1 else 0)).filter p) = [] := by
          intro l hl; induction l with
          | nil => rfl
          | cons a t ih =>
            rw [List.flatMap_cons, filter_eq_nil_of_false, List.nil_append,
              ih (fun x hx => hl x (List.Mem.tail _ hx))]
            intro c hc
            rcases List.mem_map.mp hc with ⟨d, _, rfl⟩
            have ha := hl a (List.Mem.head _)
            dsimp [p, r0]; exact decide_eq_false (by rw [if_neg (by omega)]; omega)
        exact hnil _ (fun i hi => by rcases List.mem_map.mp hi with ⟨j, _, rfl⟩; omega)
      rw [htail, List.append_nil, Nat.sub_zero]
      rw [filter_eq_self_of_true]
      · apply List.map_congr_left; intro d _; funext k; dsimp [corootA]; simp
      · intro c hc; rcases List.mem_map.mp hc with ⟨d, _, rfl⟩
        dsimp [p, r0]; rfl
    dsimp [posCoroots]
    change listProd (((posCorootsA n).filter p).map (fun c => corootEval c (fun i => fundWeight r0 i + 1))) = (n + 1) * listProd (((posCorootsA n).filter p).map (fun c => corootEval c (fun _ => 1)))
    rw [hf, List.map_map, List.map_map]
    have hnum : (List.range n).map ((fun c => corootEval c (fun i => fundWeight r0 i + 1)) ∘ (fun d => corootA n 0 d)) =
        (List.range n).map (fun d => 1 + d + 1) := by
      apply List.map_congr_left; intro d hd
      have hd' : d < n := mem_range_iff.mp hd
      dsimp [Function.comp]
      rw [corootEval_succ, corootEval_fundWeight, corootA_height (by omega) hd']
      dsimp [corootA, r0]; omega
    have hden : (List.range n).map ((fun c => corootEval c (fun _ => 1)) ∘ (fun d => corootA n 0 d)) =
        (List.range n).map (fun d => 1 + d) := by
      apply List.map_congr_left; intro d hd
      have hd' : d < n := mem_range_iff.mp hd
      dsimp [Function.comp]
      rw [corootEval_one, corootA_height (by omega) hd']; omega
    rw [hnum, hden]
    have htel := range_telescope_up 1 n
    rw [Nat.one_mul, Nat.add_comm 1 n] at htel
    exact htel
  | B n hn =>
    dsimp [CartanType.rank]
    by_cases hn2 : n = 2
    · subst hn2
      let r1 : Fin 2 := ⟨1, by omega⟩
      refine ⟨fundWeight r1, ⟨r1, by dsimp [fundWeight]; omega⟩, ?_⟩
      rfl
    · have hn3 : 3 ≤ n := by omega
      let r0 : Fin n := ⟨0, by omega⟩
      refine ⟨fundWeight r0, ⟨r0, by dsimp [fundWeight]; omega⟩, ?_⟩
      have hmin : minNontrivialDim (.B n hn) = 2 * n + 1 := by dsimp [minNontrivialDim]; rw [if_neg hn2]
      rw [hmin]
      apply attain_from_filter (.B n hn) r0 (2 * n + 1)
      let p : Coroot n → Bool := fun c => decide (0 < c r0)
      have hf : (posCorootsB n).filter p =
          ((List.range (n - 1)).map (fun d => corootDiff n 0 (1 + d))) ++
          [corootB_dbl n 0] ++
          ((List.range (n - 1)).map (fun d => corootB_sum n 0 (1 + d))) := by
        dsimp [posCorootsB]
        rw [List.filter_append, List.filter_append]
        have hf1 : ((List.range n).flatMap fun i => (List.range (n - i - 1)).map fun d =>
            fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p =
            (List.range (n - 1)).map (fun d => corootDiff n 0 (1 + d)) := by
          rw [filter_flatMap_eq, range_pos_eq_cons n (by omega), List.flatMap_cons]
          have ht : ((List.range (n - 1)).map (fun i => i + 1)).flatMap (fun i =>
              ((List.range (n - i - 1)).map fun d (k : Fin n) =>
                if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p) = [] := by
            have hnil : ∀ l : List Nat, (∀ i ∈ l, 1 ≤ i) →
                l.flatMap (fun i => ((List.range (n - i - 1)).map fun d (k : Fin n) =>
                  if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p) = [] := by
              intro l hl; induction l with
              | nil => rfl
              | cons a t ih =>
                rw [List.flatMap_cons, filter_eq_nil_of_false, List.nil_append,
                  ih (fun x hx => hl x (List.Mem.tail _ hx))]
                intro c hc; rcases List.mem_map.mp hc with ⟨d, _, rfl⟩
                have ha := hl a (List.Mem.head _)
                dsimp [p, r0]; exact decide_eq_false (by rw [if_neg (by omega)]; omega)
            exact hnil _ (fun i hi => by rcases List.mem_map.mp hi with ⟨j, _, rfl⟩; omega)
          rw [ht, List.append_nil, Nat.sub_zero, filter_eq_self_of_true]
          · apply List.map_congr_left; intro d _; funext k; dsimp [corootDiff]
          · intro c hc; rcases List.mem_map.mp hc with ⟨d, _, rfl⟩
            dsimp [p, r0]; exact decide_eq_true (by rw [if_pos (by omega)]; omega)
        have hf2 : ((List.range n).map fun i (k : Fin n) =>
            if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 1 then 2 else 0).filter p =
            [corootB_dbl n 0] := by
          rw [range_pos_eq_cons n (by omega), List.map_cons, List.filter_cons_of_pos]
          · rw [filter_eq_nil_of_false]
            · rfl
            · intro c hc
              rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
              rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
              dsimp [p, r0]; exact decide_eq_false (by rw [if_neg (by omega)]; omega)
          · dsimp [p, r0]; exact decide_eq_true (by rw [if_neg (by omega), if_pos (by omega)]; omega)
        have hf3 : ((List.range n).flatMap fun i => (List.range (n - i - 1)).map fun d (k : Fin n) =>
            if k.1 = n - 1 then 1 else if i + 1 + d ≤ k.1 ∧ k.1 < n - 1 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p =
            (List.range (n - 1)).map (fun d => corootB_sum n 0 (1 + d)) := by
          rw [filter_flatMap_eq, range_pos_eq_cons n (by omega), List.flatMap_cons]
          have ht : ((List.range (n - 1)).map (fun i => i + 1)).flatMap (fun i =>
              ((List.range (n - i - 1)).map fun d (k : Fin n) =>
                if k.1 = n - 1 then 1 else if i + 1 + d ≤ k.1 ∧ k.1 < n - 1 then 2
                else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p) = [] := by
            have hnil : ∀ l : List Nat, (∀ i ∈ l, 1 ≤ i) →
                l.flatMap (fun i => ((List.range (n - i - 1)).map fun d (k : Fin n) =>
                  if k.1 = n - 1 then 1 else if i + 1 + d ≤ k.1 ∧ k.1 < n - 1 then 2
                  else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p) = [] := by
              intro l hl; induction l with
              | nil => rfl
              | cons a t ih =>
                rw [List.flatMap_cons, filter_eq_nil_of_false, List.nil_append,
                  ih (fun x hx => hl x (List.Mem.tail _ hx))]
                intro c hc; rcases List.mem_map.mp hc with ⟨d, _, rfl⟩
                have ha := hl a (List.Mem.head _)
                dsimp [p, r0]; exact decide_eq_false (by rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega)
            exact hnil _ (fun i hi => by rcases List.mem_map.mp hi with ⟨j, _, rfl⟩; omega)
          rw [ht, List.append_nil, Nat.sub_zero, filter_eq_self_of_true]
          · apply List.map_congr_left; intro d _; funext k; dsimp [corootB_sum]
          · intro c hc; rcases List.mem_map.mp hc with ⟨d, _, rfl⟩
            dsimp [p, r0]; exact decide_eq_true (by rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega)
        rw [hf1, hf2, hf3]
      dsimp [posCoroots]
      change listProd (((posCorootsB n).filter p).map (fun c => corootEval c (fun i => fundWeight r0 i + 1))) = (2 * n + 1) * listProd (((posCorootsB n).filter p).map (fun c => corootEval c (fun _ => 1)))
      rw [hf, List.map_append, List.map_append, List.map_append, List.map_append,
        listProd_append, listProd_append, listProd_append, listProd_append,
        List.map_map, List.map_map, List.map_map, List.map_map]
      simp only [List.map_cons, List.map_nil, listProd]
      rw [Nat.mul_one, Nat.mul_one]
      have h1n : (List.range (n - 1)).map ((fun c => corootEval c (fun i => fundWeight r0 i + 1)) ∘
          (fun d => corootDiff n 0 (1 + d))) = (List.range (n - 1)).map (fun d => 1 + d + 1) := by
        apply List.map_congr_left; intro d hd; have hd' := mem_range_iff.mp hd
        dsimp [Function.comp]; rw [corootEval_succ, corootEval_fundWeight, corootDiff_height (by omega) (by omega)]
        dsimp [corootDiff, r0]; rw [if_pos (by omega)]; omega
      have h1d : (List.range (n - 1)).map ((fun c => corootEval c (fun _ => 1)) ∘
          (fun d => corootDiff n 0 (1 + d))) = (List.range (n - 1)).map (fun d => 1 + d) := by
        apply List.map_congr_left; intro d hd; have hd' := mem_range_iff.mp hd
        dsimp [Function.comp]; rw [corootEval_one, corootDiff_height (by omega) (by omega)]; omega
      have h2n : corootEval (corootB_dbl n 0) (fun i => fundWeight r0 i + 1) = 2 * n + 1 := by
        rw [corootEval_succ, corootEval_fundWeight, corootB_dbl_height (by omega) (by omega)]
        dsimp [corootB_dbl, r0]; rw [if_neg (by omega), if_pos (by omega)]; omega
      have h2d : corootEval (corootB_dbl n 0) (fun _ => 1) = 2 * n - 1 := by
        rw [corootEval_one, corootB_dbl_height (by omega) (by omega)]; omega
      have h3n : (List.range (n - 1)).map ((fun c => corootEval c (fun i => fundWeight r0 i + 1)) ∘
          (fun d => corootB_sum n 0 (1 + d))) = (List.range (n - 1)).map (fun d => (2 * n - 1) - d) := by
        apply List.map_congr_left; intro d hd; have hd' := mem_range_iff.mp hd
        dsimp [Function.comp]; rw [corootEval_succ, corootEval_fundWeight, corootB_sum_height hn (by omega) (by omega)]
        dsimp [corootB_sum, r0]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
      have h3d : (List.range (n - 1)).map ((fun c => corootEval c (fun _ => 1)) ∘
          (fun d => corootB_sum n 0 (1 + d))) = (List.range (n - 1)).map (fun d => (2 * n - 1) - 1 - d) := by
        apply List.map_congr_left; intro d hd; have hd' := mem_range_iff.mp hd
        dsimp [Function.comp]; rw [corootEval_one, corootB_sum_height hn (by omega) (by omega)]; omega
      rw [h1n, h1d, h2n, h2d, h3n, h3d]
      have ht1 := range_telescope_up 1 (n - 1)
      have ht3 := range_telescope_down (2 * n - 1) (n - 1) (by omega)
      rw [Nat.one_mul, show 1 + (n - 1) = n by omega] at ht1
      rw [show 2 * n - 1 - (n - 1) = n by omega] at ht3
      rw [ht1]
      have hL : n * listProd ((List.range (n - 1)).map (fun d => 1 + d)) * (2 * n + 1) *
          listProd ((List.range (n - 1)).map (fun d => 2 * n - 1 - d)) =
          (2 * n + 1) * listProd ((List.range (n - 1)).map (fun d => 1 + d)) *
          (n * listProd ((List.range (n - 1)).map (fun d => 2 * n - 1 - d))) := by ac_rfl
      rw [hL, ht3]; ac_rfl
  | C n hn =>
    dsimp [CartanType.rank]
    let r0 : Fin n := ⟨0, by omega⟩
    refine ⟨fundWeight r0, ⟨r0, by dsimp [fundWeight]; omega⟩, ?_⟩
    dsimp [minNontrivialDim]
    apply attain_from_filter (.C n hn) r0 (2 * n)
    let p : Coroot n → Bool := fun c => decide (0 < c r0)
    have hf : (posCorootsC n).filter p =
        ((List.range (n - 1)).map (fun d => corootDiff n 0 (1 + d))) ++
        [corootC_sgl n 0] ++
        ((List.range (n - 1)).map (fun d => corootC_sum n 0 (1 + d))) := by
      dsimp [posCorootsC]
      rw [List.filter_append, List.filter_append]
      have hf1 : ((List.range n).flatMap fun i => (List.range (n - i - 1)).map fun d =>
          fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p =
          (List.range (n - 1)).map (fun d => corootDiff n 0 (1 + d)) := by
        rw [filter_flatMap_eq, range_pos_eq_cons n (by omega), List.flatMap_cons]
        have ht : ((List.range (n - 1)).map (fun i => i + 1)).flatMap (fun i =>
            ((List.range (n - i - 1)).map fun d (k : Fin n) =>
              if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p) = [] := by
          have hnil : ∀ l : List Nat, (∀ i ∈ l, 1 ≤ i) →
              l.flatMap (fun i => ((List.range (n - i - 1)).map fun d (k : Fin n) =>
                if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p) = [] := by
            intro l hl; induction l with
            | nil => rfl
            | cons a t ih =>
              rw [List.flatMap_cons, filter_eq_nil_of_false, List.nil_append,
                ih (fun x hx => hl x (List.Mem.tail _ hx))]
              intro c hc; rcases List.mem_map.mp hc with ⟨d, _, rfl⟩
              have ha := hl a (List.Mem.head _)
              dsimp [p, r0]; exact decide_eq_false (by rw [if_neg (by omega)]; omega)
          exact hnil _ (fun i hi => by rcases List.mem_map.mp hi with ⟨j, _, rfl⟩; omega)
        rw [ht, List.append_nil, Nat.sub_zero, filter_eq_self_of_true]
        · apply List.map_congr_left; intro d _; funext k; dsimp [corootDiff]
        · intro c hc; rcases List.mem_map.mp hc with ⟨d, _, rfl⟩
          dsimp [p, r0]; exact decide_eq_true (by rw [if_pos (by omega)]; omega)
      have hf2 : ((List.range n).map fun i (k : Fin n) => if i ≤ k.1 then 1 else 0).filter p =
          [corootC_sgl n 0] := by
        rw [range_pos_eq_cons n (by omega), List.map_cons, List.filter_cons_of_pos]
        · rw [filter_eq_nil_of_false]
          · rfl
          · intro c hc
            rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
            rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
            dsimp [p, r0]; rfl
        · dsimp [p, r0]; rfl
      have hf3 : ((List.range n).flatMap fun i => (List.range (n - i - 1)).map fun d (k : Fin n) =>
          if i + 1 + d ≤ k.1 then 2 else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p =
          (List.range (n - 1)).map (fun d => corootC_sum n 0 (1 + d)) := by
        rw [filter_flatMap_eq, range_pos_eq_cons n (by omega), List.flatMap_cons]
        have ht : ((List.range (n - 1)).map (fun i => i + 1)).flatMap (fun i =>
            ((List.range (n - i - 1)).map fun d (k : Fin n) =>
              if i + 1 + d ≤ k.1 then 2 else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p) = [] := by
          have hnil : ∀ l : List Nat, (∀ i ∈ l, 1 ≤ i) →
              l.flatMap (fun i => ((List.range (n - i - 1)).map fun d (k : Fin n) =>
                if i + 1 + d ≤ k.1 then 2 else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p) = [] := by
            intro l hl; induction l with
            | nil => rfl
            | cons a t ih =>
              rw [List.flatMap_cons, filter_eq_nil_of_false, List.nil_append,
                ih (fun x hx => hl x (List.Mem.tail _ hx))]
              intro c hc; rcases List.mem_map.mp hc with ⟨d, _, rfl⟩
              have ha := hl a (List.Mem.head _)
              dsimp [p, r0]; exact decide_eq_false (by split; { omega }; { split; { omega }; { omega } })
          exact hnil _ (fun i hi => by rcases List.mem_map.mp hi with ⟨j, _, rfl⟩; omega)
        rw [ht, List.append_nil, Nat.sub_zero, filter_eq_self_of_true]
        · apply List.map_congr_left; intro d _; funext k; dsimp [corootC_sum]
        · intro c hc; rcases List.mem_map.mp hc with ⟨d, _, rfl⟩
          dsimp [p, r0]; exact decide_eq_true (by rw [if_neg (by omega), if_pos (by omega)]; omega)
      rw [hf1, hf2, hf3]
    dsimp [posCoroots]
    change listProd (((posCorootsC n).filter p).map (fun c => corootEval c (fun i => fundWeight r0 i + 1))) = 2 * n * listProd (((posCorootsC n).filter p).map (fun c => corootEval c (fun _ => 1)))
    rw [hf, List.map_append, List.map_append, List.map_append, List.map_append,
      listProd_append, listProd_append, listProd_append, listProd_append,
      List.map_map, List.map_map, List.map_map, List.map_map]
    simp only [List.map_cons, List.map_nil, listProd]
    rw [Nat.mul_one, Nat.mul_one]
    have h1n : (List.range (n - 1)).map ((fun c => corootEval c (fun i => fundWeight r0 i + 1)) ∘
        (fun d => corootDiff n 0 (1 + d))) = (List.range (n - 1)).map (fun d => 1 + d + 1) := by
      apply List.map_congr_left; intro d hd; have hd' := mem_range_iff.mp hd
      dsimp [Function.comp]; rw [corootEval_succ, corootEval_fundWeight, corootDiff_height (by omega) (by omega)]
      dsimp [corootDiff, r0]; rw [if_pos (by omega)]; omega
    have h1d : (List.range (n - 1)).map ((fun c => corootEval c (fun _ => 1)) ∘
        (fun d => corootDiff n 0 (1 + d))) = (List.range (n - 1)).map (fun d => 1 + d) := by
      apply List.map_congr_left; intro d hd; have hd' := mem_range_iff.mp hd
      dsimp [Function.comp]; rw [corootEval_one, corootDiff_height (by omega) (by omega)]; omega
    have h2n : corootEval (corootC_sgl n 0) (fun i => fundWeight r0 i + 1) = n + 1 := by
      rw [corootEval_succ, corootEval_fundWeight, corootC_sgl_height (by omega)]
      dsimp [corootC_sgl, r0]; omega
    have h2d : corootEval (corootC_sgl n 0) (fun _ => 1) = n := by
      rw [corootEval_one, corootC_sgl_height (by omega)]; omega
    have h3n : (List.range (n - 1)).map ((fun c => corootEval c (fun i => fundWeight r0 i + 1)) ∘
        (fun d => corootC_sum n 0 (1 + d))) = (List.range (n - 1)).map (fun d => 2 * n - d) := by
      apply List.map_congr_left; intro d hd; have hd' := mem_range_iff.mp hd
      dsimp [Function.comp]; rw [corootEval_succ, corootEval_fundWeight, corootC_sum_height (by omega) (by omega)]
      dsimp [corootC_sum, r0]; rw [if_neg (by omega), if_pos (by omega)]; omega
    have h3d : (List.range (n - 1)).map ((fun c => corootEval c (fun _ => 1)) ∘
        (fun d => corootC_sum n 0 (1 + d))) = (List.range (n - 1)).map (fun d => 2 * n - 1 - d) := by
      apply List.map_congr_left; intro d hd; have hd' := mem_range_iff.mp hd
      dsimp [Function.comp]; rw [corootEval_one, corootC_sum_height (by omega) (by omega)]; omega
    rw [h1n, h1d, h2n, h2d, h3n, h3d]
    have ht1 := range_telescope_up 1 (n - 1)
    have ht3 := range_telescope_down (2 * n) (n - 1) (by omega)
    rw [Nat.one_mul, show 1 + (n - 1) = n by omega] at ht1
    rw [show 2 * n - (n - 1) = n + 1 by omega] at ht3
    rw [ht1]
    have hL : n * listProd ((List.range (n - 1)).map (fun d => 1 + d)) * (n + 1) *
        listProd ((List.range (n - 1)).map (fun d => 2 * n - d)) =
        n * listProd ((List.range (n - 1)).map (fun d => 1 + d)) *
        ((n + 1) * listProd ((List.range (n - 1)).map (fun d => 2 * n - d))) := by ac_rfl
    rw [hL, ht3]; ac_rfl
  | D n hn =>
    dsimp [CartanType.rank]
    let r0 : Fin n := ⟨0, by omega⟩
    refine ⟨fundWeight r0, ⟨r0, by dsimp [fundWeight]; omega⟩, ?_⟩
    dsimp [minNontrivialDim]
    apply attain_from_filter (.D n hn) r0 (2 * n)
    let p : Coroot n → Bool := fun c => decide (0 < c r0)
    have hf : (posCorootsD n).filter p =
        ((List.range (n - 1)).map (fun d => corootDiff n 0 (1 + d))) ++
        [corootD_last n 0] ++
        ((List.range (n - 2)).map (fun d => corootD_mid n 0 (1 + d))) := by
      dsimp [posCorootsD]
      rw [List.filter_append, List.filter_append]
      have hf1 : ((List.range n).flatMap fun i => (List.range (n - i - 1)).map fun d =>
          fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p =
          (List.range (n - 1)).map (fun d => corootDiff n 0 (1 + d)) := by
        rw [filter_flatMap_eq, range_pos_eq_cons n (by omega), List.flatMap_cons]
        have ht : ((List.range (n - 1)).map (fun i => i + 1)).flatMap (fun i =>
            ((List.range (n - i - 1)).map fun d (k : Fin n) =>
              if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p) = [] := by
          have hnil : ∀ l : List Nat, (∀ i ∈ l, 1 ≤ i) →
              l.flatMap (fun i => ((List.range (n - i - 1)).map fun d (k : Fin n) =>
                if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p) = [] := by
            intro l hl; induction l with
            | nil => rfl
            | cons a t ih =>
              rw [List.flatMap_cons, filter_eq_nil_of_false, List.nil_append,
                ih (fun x hx => hl x (List.Mem.tail _ hx))]
              intro c hc; rcases List.mem_map.mp hc with ⟨d, _, rfl⟩
              have ha := hl a (List.Mem.head _)
              dsimp [p, r0]; exact decide_eq_false (by rw [if_neg (by omega)]; omega)
          exact hnil _ (fun i hi => by rcases List.mem_map.mp hi with ⟨j, _, rfl⟩; omega)
        rw [ht, List.append_nil, Nat.sub_zero, filter_eq_self_of_true]
        · apply List.map_congr_left; intro d _; funext k; dsimp [corootDiff]
        · intro c hc; rcases List.mem_map.mp hc with ⟨d, _, rfl⟩
          dsimp [p, r0]; exact decide_eq_true (by rw [if_pos (by omega)]; omega)
      have hf2 : ((List.range (n - 1)).map fun i (k : Fin n) =>
          if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 2 then 1 else 0).filter p =
          [corootD_last n 0] := by
        rw [range_pos_eq_cons (n - 1) (by omega), List.map_cons, List.filter_cons_of_pos]
        · rw [filter_eq_nil_of_false]
          · rfl
          · intro c hc
            rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
            rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
            dsimp [p, r0]; exact decide_eq_false (by split; { omega }; { omega })
        · dsimp [p, r0]; exact decide_eq_true (by rw [if_neg (by omega), if_pos (by omega)]; omega)
      have hf3 : ((List.range (n - 1)).flatMap fun i => (List.range (n - 2 - i)).map fun d (k : Fin n) =>
          if k.1 = n - 1 ∨ k.1 = n - 2 then 1
          else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
          else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p =
          (List.range (n - 2)).map (fun d => corootD_mid n 0 (1 + d)) := by
        rw [filter_flatMap_eq, range_pos_eq_cons (n - 1) (by omega), List.flatMap_cons]
        have ht : ((List.range (n - 1 - 1)).map (fun i => i + 1)).flatMap (fun i =>
            ((List.range (n - 2 - i)).map fun d (k : Fin n) =>
              if k.1 = n - 1 ∨ k.1 = n - 2 then 1
              else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
              else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p) = [] := by
          have hnil : ∀ l : List Nat, (∀ i ∈ l, 1 ≤ i) →
              l.flatMap (fun i => ((List.range (n - 2 - i)).map fun d (k : Fin n) =>
                if k.1 = n - 1 ∨ k.1 = n - 2 then 1
                else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
                else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0).filter p) = [] := by
            intro l hl; induction l with
            | nil => rfl
            | cons a t ih =>
              rw [List.flatMap_cons, filter_eq_nil_of_false, List.nil_append,
                ih (fun x hx => hl x (List.Mem.tail _ hx))]
              intro c hc; rcases List.mem_map.mp hc with ⟨d, _, rfl⟩
              have ha := hl a (List.Mem.head _)
              dsimp [p, r0]; exact decide_eq_false (by rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega)
          exact hnil _ (fun i hi => by rcases List.mem_map.mp hi with ⟨j, _, rfl⟩; omega)
        rw [ht, List.append_nil, Nat.sub_zero, filter_eq_self_of_true]
        · apply List.map_congr_left; intro d _; funext k; dsimp [corootD_mid]
        · intro c hc; rcases List.mem_map.mp hc with ⟨d, _, rfl⟩
          dsimp [p, r0]; exact decide_eq_true (by rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega)
      rw [hf1, hf2, hf3]
    dsimp [posCoroots]
    change listProd (((posCorootsD n).filter p).map (fun c => corootEval c (fun i => fundWeight r0 i + 1))) = 2 * n * listProd (((posCorootsD n).filter p).map (fun c => corootEval c (fun _ => 1)))
    rw [hf, List.map_append, List.map_append, List.map_append, List.map_append,
      listProd_append, listProd_append, listProd_append, listProd_append,
      List.map_map, List.map_map, List.map_map, List.map_map]
    simp only [List.map_cons, List.map_nil, listProd]
    rw [Nat.mul_one, Nat.mul_one]
    have h1n : (List.range (n - 1)).map ((fun c => corootEval c (fun i => fundWeight r0 i + 1)) ∘
        (fun d => corootDiff n 0 (1 + d))) = (List.range (n - 1)).map (fun d => 1 + d + 1) := by
      apply List.map_congr_left; intro d hd; have hd' := mem_range_iff.mp hd
      dsimp [Function.comp]; rw [corootEval_succ, corootEval_fundWeight, corootDiff_height (by omega) (by omega)]
      dsimp [corootDiff, r0]; rw [if_pos (by omega)]; omega
    have h1d : (List.range (n - 1)).map ((fun c => corootEval c (fun _ => 1)) ∘
        (fun d => corootDiff n 0 (1 + d))) = (List.range (n - 1)).map (fun d => 1 + d) := by
      apply List.map_congr_left; intro d hd; have hd' := mem_range_iff.mp hd
      dsimp [Function.comp]; rw [corootEval_one, corootDiff_height (by omega) (by omega)]; omega
    have h2n : corootEval (corootD_last n 0) (fun i => fundWeight r0 i + 1) = n := by
      rw [corootEval_succ, corootEval_fundWeight, corootD_last_height hn (by omega)]
      dsimp [corootD_last, r0]; rw [if_neg (by omega), if_pos (by omega)]; omega
    have h2d : corootEval (corootD_last n 0) (fun _ => 1) = n - 1 := by
      rw [corootEval_one, corootD_last_height hn (by omega)]; omega
    have h3n : (List.range (n - 2)).map ((fun c => corootEval c (fun i => fundWeight r0 i + 1)) ∘
        (fun d => corootD_mid n 0 (1 + d))) = (List.range (n - 2)).map (fun d => (2 * n - 2) - d) := by
      apply List.map_congr_left; intro d hd; have hd' := mem_range_iff.mp hd
      dsimp [Function.comp]; rw [corootEval_succ, corootEval_fundWeight, corootD_mid_height hn (by omega) (by omega)]
      dsimp [corootD_mid, r0]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
    have h3d : (List.range (n - 2)).map ((fun c => corootEval c (fun _ => 1)) ∘
        (fun d => corootD_mid n 0 (1 + d))) = (List.range (n - 2)).map (fun d => (2 * n - 2) - 1 - d) := by
      apply List.map_congr_left; intro d hd; have hd' := mem_range_iff.mp hd
      dsimp [Function.comp]; rw [corootEval_one, corootD_mid_height hn (by omega) (by omega)]; omega
    rw [h1n, h1d, h2n, h2d, h3n, h3d]
    have ht1 := range_telescope_up 1 (n - 1)
    have ht3 := range_telescope_down (2 * n - 2) (n - 2) (by omega)
    rw [Nat.one_mul, show 1 + (n - 1) = n by omega] at ht1
    rw [show 2 * n - 2 - (n - 2) = n by omega] at ht3
    rw [ht1]
    have h2n2 : 2 * n - 2 = 2 * (n - 1) := by omega
    have hL : n * listProd ((List.range (n - 1)).map (fun d => 1 + d)) * n *
        listProd ((List.range (n - 2)).map (fun d => 2 * n - 2 - d)) =
        n * listProd ((List.range (n - 1)).map (fun d => 1 + d)) *
        (n * listProd ((List.range (n - 2)).map (fun d => 2 * n - 2 - d))) := by ac_rfl
    rw [hL, ht3, h2n2]; ac_rfl
  | G2 =>
    exact ⟨fundWeight (⟨0, by decide⟩ : Fin CartanType.G2.rank), ⟨⟨0, by decide⟩, by decide⟩, by decide⟩
  | F4 =>
    exact ⟨fundWeight (⟨3, by decide⟩ : Fin CartanType.F4.rank), ⟨⟨3, by decide⟩, by decide⟩, by decide⟩
  | E6 =>
    exact ⟨fundWeight (⟨0, by decide⟩ : Fin CartanType.E6.rank), ⟨⟨0, by decide⟩, by decide⟩, by decide⟩
  | E7 =>
    exact ⟨fundWeight (⟨6, by decide⟩ : Fin CartanType.E7.rank), ⟨⟨6, by decide⟩, by decide⟩, by decide⟩
  | E8 =>
    dsimp [minNontrivialDim]
    exact ⟨fundWeight (⟨7, by decide⟩ : Fin CartanType.E8.rank), ⟨⟨7, by decide⟩, by decide⟩, e8_attain_7⟩

/-! ## Section 5: Constructive Finite Enumeration (`enumLevel`, `enum`), Parts 4 & 5, and `OMA.solution` -/

private theorem cartan_rank_pos (X : CartanType) : 1 ≤ X.rank := by
  cases X with
  | A n hn => exact hn
  | B n hn => dsimp [CartanType.rank]; omega
  | C n hn => dsimp [CartanType.rank]; omega
  | D n hn => dsimp [CartanType.rank]; omega
  | E6 => decide
  | E7 => decide
  | E8 => decide
  | F4 => decide
  | G2 => decide

private def cartansOfRank (n : Nat) : List CartanType :=
  (if h1 : 1 ≤ n then [CartanType.A n h1] else []) ++
  (if h2 : 2 ≤ n then [CartanType.B n h2] else []) ++
  (if h3 : 3 ≤ n then [CartanType.C n h3] else []) ++
  (if h4 : 4 ≤ n then [CartanType.D n h4] else []) ++
  (if n = 2 then [CartanType.G2] else []) ++
  (if n = 4 then [CartanType.F4] else []) ++
  (if n = 6 then [CartanType.E6] else []) ++
  (if n = 7 then [CartanType.E7] else []) ++
  (if n = 8 then [CartanType.E8] else [])

private theorem cartansOfRank_sound (n : Nat) (X : CartanType) (hX : X ∈ cartansOfRank n) :
    X.rank = n := by
  dsimp [cartansOfRank] at hX
  simp only [List.mem_append] at hX
  rcases hX with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · split at h
    · cases h with | head => rfl | tail _ hm => nomatch hm
    · nomatch h
  · split at h
    · cases h with | head => rfl | tail _ hm => nomatch hm
    · nomatch h
  · split at h
    · cases h with | head => rfl | tail _ hm => nomatch hm
    · nomatch h
  · split at h
    · cases h with | head => rfl | tail _ hm => nomatch hm
    · nomatch h
  · split at h
    · rename_i heq; cases h with | head => exact heq.symm | tail _ hm => nomatch hm
    · nomatch h
  · split at h
    · rename_i heq; cases h with | head => exact heq.symm | tail _ hm => nomatch hm
    · nomatch h
  · split at h
    · rename_i heq; cases h with | head => exact heq.symm | tail _ hm => nomatch hm
    · nomatch h
  · split at h
    · rename_i heq; cases h with | head => exact heq.symm | tail _ hm => nomatch hm
    · nomatch h
  · split at h
    · rename_i heq; cases h with | head => exact heq.symm | tail _ hm => nomatch hm
    · nomatch h

private theorem cartansOfRank_complete (n : Nat) (X : CartanType) (hX : X.rank = n) :
    X ∈ cartansOfRank n := by
  dsimp [cartansOfRank]
  simp only [List.mem_append]
  cases X with
  | A m hm =>
    dsimp [CartanType.rank] at hX; subst hX
    left; left; left; left; left; left; left; left
    rw [dif_pos hm]; exact List.Mem.head _
  | B m hm =>
    dsimp [CartanType.rank] at hX; subst hX
    left; left; left; left; left; left; left; right
    rw [dif_pos hm]; exact List.Mem.head _
  | C m hm =>
    dsimp [CartanType.rank] at hX; subst hX
    left; left; left; left; left; left; right
    rw [dif_pos hm]; exact List.Mem.head _
  | D m hm =>
    dsimp [CartanType.rank] at hX; subst hX
    left; left; left; left; left; right
    rw [dif_pos hm]; exact List.Mem.head _
  | G2 =>
    dsimp [CartanType.rank] at hX; subst hX
    left; left; left; left; right
    rw [if_pos rfl]; exact List.Mem.head _
  | F4 =>
    dsimp [CartanType.rank] at hX; subst hX
    left; left; left; right
    rw [if_pos rfl]; exact List.Mem.head _
  | E6 =>
    dsimp [CartanType.rank] at hX; subst hX
    left; left; right
    rw [if_pos rfl]; exact List.Mem.head _
  | E7 =>
    dsimp [CartanType.rank] at hX; subst hX
    left; right
    rw [if_pos rfl]; exact List.Mem.head _
  | E8 =>
    dsimp [CartanType.rank] at hX; subst hX
    right
    rw [if_pos rfl]; exact List.Mem.head _

private theorem cartansOfRank_nodup (n : Nat) : (cartansOfRank n).Nodup := by
  dsimp [cartansOfRank]
  have hdisj : ∀ {l₁ l₂ : List CartanType}, l₁.Nodup → l₂.Nodup →
      (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup := fun h1 h2 hd => nodup_append_of_disjoint h1 h2 hd
  have h1 : (if h : 1 ≤ n then [CartanType.A n h] else []).Nodup := by
    split <;> simp
  have h2 : (if h : 2 ≤ n then [CartanType.B n h] else []).Nodup := by
    split <;> simp
  have h3 : (if h : 3 ≤ n then [CartanType.C n h] else []).Nodup := by
    split <;> simp
  have h4 : (if h : 4 ≤ n then [CartanType.D n h] else []).Nodup := by
    split <;> simp
  have h5 : (if n = 2 then [CartanType.G2] else []).Nodup := by split <;> simp
  have h6 : (if n = 4 then [CartanType.F4] else []).Nodup := by split <;> simp
  have h7 : (if n = 6 then [CartanType.E6] else []).Nodup := by split <;> simp
  have h8 : (if n = 7 then [CartanType.E7] else []).Nodup := by split <;> simp
  have h9 : (if n = 8 then [CartanType.E8] else []).Nodup := by split <;> simp
  refine hdisj ?_ h9 ?_
  · refine hdisj ?_ h8 ?_
    · refine hdisj ?_ h7 ?_
      · refine hdisj ?_ h6 ?_
        · refine hdisj ?_ h5 ?_
          · refine hdisj ?_ h4 ?_
            · refine hdisj ?_ h3 ?_
              · refine hdisj h1 h2 ?_
                intro x hx1 hx2; split at hx1 <;> split at hx2 <;> simp_all
              · intro x hx1 hx2; simp only [List.mem_append] at hx1
                rcases hx1 with h | h <;> (split at h <;> split at hx2 <;> simp_all)
            · intro x hx1 hx2; simp only [List.mem_append] at hx1
              rcases hx1 with (h | h) | h <;> (split at h <;> split at hx2 <;> simp_all)
          · intro x hx1 hx2; simp only [List.mem_append] at hx1
            rcases hx1 with ((h | h) | h) | h <;> (split at h <;> split at hx2 <;> simp_all)
        · intro x hx1 hx2; simp only [List.mem_append] at hx1
          rcases hx1 with (((h | h) | h) | h) | h <;> (split at h <;> split at hx2 <;> simp_all)
      · intro x hx1 hx2; simp only [List.mem_append] at hx1
        rcases hx1 with ((((h | h) | h) | h) | h) | h <;> (split at h <;> split at hx2 <;> simp_all)
    · intro x hx1 hx2; simp only [List.mem_append] at hx1
      rcases hx1 with (((((h | h) | h) | h) | h) | h) | h <;> (split at h <;> split at hx2 <;> simp_all)
  · intro x hx1 hx2; simp only [List.mem_append] at hx1
    rcases hx1 with ((((((h | h) | h) | h) | h) | h) | h) | h <;> (split at h <;> split at hx2 <;> simp_all)

private def finConsNat {n : Nat} (a : Nat) (w : Fin n → Nat) : Fin (n + 1) → Nat :=
  Fin.cases a w

private theorem finConsNat_eta {n : Nat} (w : Fin (n + 1) → Nat) :
    finConsNat (w 0) (fun i => w i.succ) = w := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private theorem nodup_flatMap_of_disjoint {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.flatMap_cons]
    have ⟨ha, ht⟩ := List.nodup_cons.mp hl
    apply nodup_append_of_disjoint (hf a (List.Mem.head _))
    · exact ih ht (fun b hb => hf b (List.Mem.tail _ hb))
        (fun b hb c hc hbc => hdisj b (List.Mem.tail _ hb) c (List.Mem.tail _ hc) hbc)
    · intro x hxa hxt
      rcases List.mem_flatMap.mp hxt with ⟨b, hb, hxb⟩
      have hab : a ≠ b := fun heq => ha (heq ▸ hb)
      exact hdisj a (List.Mem.head _) b (List.Mem.tail _ hb) hab x hxa hxb

private def weightsOfSum : (n S : Nat) → List (Fin n → Nat)
  | 0, 0 => [Fin.elim0]
  | 0, _ + 1 => []
  | n + 1, S =>
    (List.range (S + 1)).flatMap fun a =>
      (weightsOfSum n (S - a)).map (finConsNat a)

private theorem weightsOfSum_sound : ∀ (n S : Nat) (w : Fin n → Nat),
    w ∈ weightsOfSum n S → weightSum w = S
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, hw => nomatch hw
  | n + 1, S, w, hw => by
    dsimp [weightsOfSum] at hw
    rcases List.mem_flatMap.mp hw with ⟨a, ha, hw⟩
    rcases List.mem_map.mp hw with ⟨w', hw', rfl⟩
    have ha' : a < S + 1 := mem_range_iff.mp ha
    have ih := weightsOfSum_sound n (S - a) w' hw'
    dsimp [weightSum, finSumNat]
    change a + weightSum w' = S
    rw [ih]; omega

private theorem weightsOfSum_complete : ∀ (n S : Nat) (w : Fin n → Nat),
    weightSum w = S → w ∈ weightsOfSum n S
  | 0, 0, w, _ => by
    dsimp [weightsOfSum]
    have heq : w = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [heq]; exact List.Mem.head _
  | 0, _ + 1, w, h => by dsimp [weightSum, finSumNat] at h; omega
  | n + 1, S, w, h => by
    dsimp [weightsOfSum]
    rw [List.mem_flatMap]
    dsimp [weightSum, finSumNat] at h
    refine ⟨w 0, mem_range_iff.mpr (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨fun i => w i.succ, weightsOfSum_complete n (S - w 0) (fun i => w i.succ) (by
      dsimp [weightSum]; omega), finConsNat_eta w⟩

private theorem weightsOfSum_nodup : ∀ (n S : Nat), (weightsOfSum n S).Nodup
  | 0, 0 => by dsimp [weightsOfSum]; simp
  | 0, _ + 1 => List.nodup_nil
  | n + 1, S => by
    dsimp [weightsOfSum]
    apply nodup_flatMap_of_disjoint List.nodup_range
    · intro a _
      apply nodup_map_of_injOn (weightsOfSum_nodup n (S - a))
      intro u _ v _ huv
      funext i
      exact congrFun huv i.succ
    · intro a _ b _ hab w hwa hwb
      rcases List.mem_map.mp hwa with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hwb with ⟨v, _, hvu⟩
      have h0 := congrFun hvu 0
      exact hab h0.symm

/-- Level-by-level constructive enumeration of all nontrivial simple irreps of complexity `N`. -/
private def enumLevel (N : Nat) : List IrrepSpec :=
  (List.range N).flatMap fun n =>
    if 1 ≤ n then
      (cartansOfRank n).flatMap fun X =>
        (weightsOfSum X.rank (N - n)).map fun w => ⟨X, w⟩
    else []

private theorem enumLevel_sound (N : Nat) (r : IrrepSpec) (hr : r ∈ enumLevel N) :
    IsNontrivialWeight r.weight ∧ r.complexity = N := by
  dsimp [enumLevel] at hr
  rcases List.mem_flatMap.mp hr with ⟨n, hn, hr⟩
  have hn' : n < N := mem_range_iff.mp hn
  by_cases h1 : 1 ≤ n
  · rw [if_pos h1] at hr
    rcases List.mem_flatMap.mp hr with ⟨X, hX, hr⟩
    rcases List.mem_map.mp hr with ⟨w, hw, rfl⟩
    have hrank : X.rank = n := cartansOfRank_sound n X hX
    have hsum : weightSum w = N - n := weightsOfSum_sound X.rank (N - n) w hw
    have hpos : 0 < finSumNat w := by dsimp [weightSum] at hsum; omega
    exact ⟨(finSumNat_pos_iff w).mp hpos, by dsimp [IrrepSpec.complexity]; omega⟩
  · rw [if_neg h1] at hr; nomatch hr

private theorem enumLevel_complete (N : Nat) (r : IrrepSpec)
    (hnt : IsNontrivialWeight r.weight) (hc : r.complexity = N) :
    r ∈ enumLevel N := by
  rcases r with ⟨X, w⟩
  dsimp [IrrepSpec.complexity] at hc
  have hrpos : 1 ≤ X.rank := cartan_rank_pos X
  have hwpos : 1 ≤ weightSum w := by
    have := (finSumNat_pos_iff w).mpr hnt; dsimp [weightSum]; omega
  dsimp [enumLevel]
  rw [List.mem_flatMap]
  refine ⟨X.rank, mem_range_iff.mpr (by omega), ?_⟩
  rw [if_pos hrpos, List.mem_flatMap]
  refine ⟨X, cartansOfRank_complete X.rank X rfl, ?_⟩
  rw [List.mem_map]
  refine ⟨w, weightsOfSum_complete X.rank (N - X.rank) w (by omega), rfl⟩

private theorem enumLevel_nodup (N : Nat) : (enumLevel N).Nodup := by
  dsimp [enumLevel]
  apply nodup_flatMap_of_disjoint List.nodup_range
  · intro n _
    by_cases h1 : 1 ≤ n
    · rw [if_pos h1]
      apply nodup_flatMap_of_disjoint (cartansOfRank_nodup n)
      · intro X _
        apply nodup_map_of_injOn (weightsOfSum_nodup X.rank (N - n))
        intro u _ v _ huv
        cases huv; rfl
      · intro X _ Y _ hXY r hrX hrY
        rcases List.mem_map.mp hrX with ⟨u, _, rfl⟩
        rcases List.mem_map.mp hrY with ⟨v, _, hvu⟩
        exact hXY (congrArg IrrepSpec.cartan hvu).symm
    · rw [if_neg h1]; exact List.nodup_nil
  · intro n₁ _ n₂ _ hne r hr1 hr2
    by_cases h1 : 1 ≤ n₁
    · rw [if_pos h1] at hr1
      rcases List.mem_flatMap.mp hr1 with ⟨X₁, hX₁, hr1⟩
      rcases List.mem_map.mp hr1 with ⟨w₁, _, rfl⟩
      by_cases h2 : 1 ≤ n₂
      · rw [if_pos h2] at hr2
        rcases List.mem_flatMap.mp hr2 with ⟨X₂, hX₂, hr2⟩
        rcases List.mem_map.mp hr2 with ⟨w₂, _, heq⟩
        have hXeq : X₂ = X₁ := congrArg IrrepSpec.cartan heq
        have hrk1 := cartansOfRank_sound n₁ X₁ hX₁
        have hrk2 := cartansOfRank_sound n₂ X₂ hX₂
        rw [hXeq] at hrk2
        exact hne (hrk1.symm.trans hrk2)
      · rw [if_neg h2] at hr2; nomatch hr2
    · rw [if_neg h1] at hr1; nomatch hr1

/-- Constructive dimension-bounded enumeration of all nontrivial simple irreps of dim `≤ D`. -/
private def enumDim (D : Nat) : List IrrepSpec :=
  ((List.range (D + 1)).flatMap enumLevel).filter fun r =>
    decide (weylNum r.cartan r.weight ≤ D * weylDen r.cartan)

private theorem part4 :
    ∃ enum : Nat → List IrrepSpec,
      (∀ D r, r ∈ enum D →
        IsNontrivialWeight r.weight ∧ weylNum r.cartan r.weight ≤ D * weylDen r.cartan) ∧
      (∀ D r, IsNontrivialWeight r.weight → weylNum r.cartan r.weight ≤ D * weylDen r.cartan →
        r ∈ enum D) ∧
      (∀ D, (enum D).Nodup) ∧
      (∀ D₁ D₂, D₁ ≤ D₂ → ∀ r, r ∈ enum D₁ → r ∈ enum D₂) := by
  refine ⟨enumDim, ?_, ?_, ?_, ?_⟩
  · intro D r hr
    have ⟨hmem, hdec⟩ := List.mem_filter.mp hr
    rcases List.mem_flatMap.mp hmem with ⟨N, _, hrN⟩
    exact ⟨(enumLevel_sound N r hrN).1, of_decide_eq_true hdec⟩
  · intro D r hnt hdim
    have hcomp_mul : r.complexity * weylDen r.cartan ≤ weylNum r.cartan r.weight :=
      part3 r.cartan r.weight hnt
    have hcomp_le : r.complexity ≤ D :=
      Nat.le_of_mul_le_mul_right (Nat.le_trans hcomp_mul hdim) (part1 r.cartan).1
    dsimp [enumDim]
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true hdim⟩
    rw [List.mem_flatMap]
    exact ⟨r.complexity, mem_range_iff.mpr (by omega), enumLevel_complete r.complexity r hnt rfl⟩
  · intro D
    dsimp [enumDim]
    apply List.Pairwise.filter
    apply nodup_flatMap_of_disjoint List.nodup_range
    · intro N _; exact enumLevel_nodup N
    · intro N₁ _ N₂ _ hne r hr1 hr2
      have h1 := (enumLevel_sound N₁ r hr1).2
      have h2 := (enumLevel_sound N₂ r hr2).2
      exact hne (h1.symm.trans h2)
  · intro D₁ D₂ hle r hr
    have ⟨hmem, hdec⟩ := List.mem_filter.mp hr
    have hdim1 : weylNum r.cartan r.weight ≤ D₁ * weylDen r.cartan := of_decide_eq_true hdec
    have hdim2 : weylNum r.cartan r.weight ≤ D₂ * weylDen r.cartan :=
      Nat.le_trans hdim1 (Nat.mul_le_mul_right (weylDen r.cartan) hle)
    rcases List.mem_flatMap.mp hmem with ⟨N, hN, hrN⟩
    have hN' : N < D₁ + 1 := mem_range_iff.mp hN
    dsimp [enumDim]
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true hdim2⟩
    rw [List.mem_flatMap]
    exact ⟨N, mem_range_iff.mpr (by omega), hrN⟩

private theorem part5 :
    ∃ enumLevel_fn : Nat → List IrrepSpec,
      (∀ N r, r ∈ enumLevel_fn N → IsNontrivialWeight r.weight ∧ r.complexity = N) ∧
      (∀ N r, IsNontrivialWeight r.weight → r.complexity = N → r ∈ enumLevel_fn N) ∧
      (∀ N, (enumLevel_fn N).Nodup) ∧
      (∀ D r, IsNontrivialWeight r.weight → weylNum r.cartan r.weight ≤ D * weylDen r.cartan →
        ∃ N ≤ D, r ∈ enumLevel_fn N) := by
  refine ⟨enumLevel, enumLevel_sound, enumLevel_complete, enumLevel_nodup, ?_⟩
  intro D r hnt hdim
  have hcomp_mul : r.complexity * weylDen r.cartan ≤ weylNum r.cartan r.weight :=
    part3 r.cartan r.weight hnt
  have hcomp_le : r.complexity ≤ D :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans hcomp_mul hdim) (part1 r.cartan).1
  exact ⟨r.complexity, hcomp_le, enumLevel_complete r.complexity r hnt rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_154556.main :=
  ⟨part1, fun X => ⟨part2_lower X, part2_attain X⟩, part3, part4, part5⟩
