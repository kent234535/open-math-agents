import OMAStatements.S_mo_373102

open OMA.S_mo_373102

namespace OMA.P_mo_373102

private lemma add_zero_mod (N : ZModule) (a : N.Carrier) : N.add a N.zero = a := by
  rw [N.add_comm, N.zero_add]

private def sumMod (N : ZModule) : ∀ n : Nat, (Fin n → N.Carrier) → N.Carrier
  | 0, _ => N.zero
  | n + 1, F => N.add (sumMod N n (fun i => F ⟨i.val, by omega⟩)) (F ⟨n, by omega⟩)

private lemma sumMod_zero (N : ZModule) : ∀ n : Nat, sumMod N n (fun _ => N.zero) = N.zero
  | 0 => rfl
  | n + 1 => by
    dsimp only [sumMod]
    rw [sumMod_zero N n, N.zero_add]

private lemma sumMod_congr (N : ZModule) :
    ∀ (n : Nat) (F G : Fin n → N.Carrier), (∀ i, F i = G i) → sumMod N n F = sumMod N n G
  | 0, _, _, _ => rfl
  | n + 1, F, G, h => by
    dsimp only [sumMod]
    rw [sumMod_congr N n _ _ (fun i => h ⟨i.val, by omega⟩), h ⟨n, by omega⟩]

private lemma sumMod_add (N : ZModule) :
    ∀ (n : Nat) (F G : Fin n → N.Carrier),
      sumMod N n (fun i => N.add (F i) (G i)) = N.add (sumMod N n F) (sumMod N n G)
  | 0, _, _ => (N.zero_add N.zero).symm
  | n + 1, F, G => by
    dsimp only [sumMod]
    rw [sumMod_add N n]
    let a := sumMod N n (fun i => F ⟨i.val, by omega⟩)
    let b := sumMod N n (fun i => G ⟨i.val, by omega⟩)
    let c := F ⟨n, by omega⟩
    let d := G ⟨n, by omega⟩
    calc
      N.add (N.add a b) (N.add c d)
          = N.add a (N.add b (N.add c d)) := N.add_assoc a b (N.add c d)
      _ = N.add a (N.add (N.add b c) d) := by rw [← N.add_assoc b c d]
      _ = N.add a (N.add (N.add c b) d) := by rw [N.add_comm b c]
      _ = N.add a (N.add c (N.add b d)) := by rw [N.add_assoc c b d]
      _ = N.add (N.add a c) (N.add b d) := (N.add_assoc a c (N.add b d)).symm

private lemma sumMod_smul (N : ZModule) (c : Int) :
    ∀ (n : Nat) (F : Fin n → N.Carrier),
      sumMod N n (fun i => N.smul c (F i)) = N.smul c (sumMod N n F)
  | 0, _ => (N.smul_zero c).symm
  | n + 1, F => by
    dsimp only [sumMod]
    rw [sumMod_smul N c n, N.smul_add]

private lemma sumMod_single (N : ZModule) :
    ∀ (n : Nat) (k : Fin n) (F : Fin n → N.Carrier),
      (∀ i : Fin n, i ≠ k → F i = N.zero) → sumMod N n F = F k
  | 0, k, _, _ => absurd k.isLt (by omega)
  | n + 1, k, F, h => by
    dsimp only [sumMod]
    by_cases hk : k.val = n
    · have hk_eq : k = ⟨n, by omega⟩ := Fin.ext hk
      have hpre : sumMod N n (fun i => F ⟨i.val, by omega⟩) = N.zero := by
        rw [sumMod_congr N n _ (fun _ => N.zero)]
        · exact sumMod_zero N n
        · intro i
          apply h ⟨i.val, by omega⟩
          intro heq
          have hv : i.val = k.val := congrArg Fin.val heq
          have hi : i.val < n := i.isLt
          omega
      rw [hpre, N.zero_add, hk_eq]
    · have hlt : k.val < n := by have := k.isLt; omega
      have hlast : F ⟨n, by omega⟩ = N.zero := by
        apply h ⟨n, by omega⟩
        intro heq
        have hv : n = k.val := congrArg Fin.val heq
        omega
      rw [hlast, add_zero_mod]
      exact sumMod_single N n ⟨k.val, hlt⟩ (fun i => F ⟨i.val, by omega⟩) (fun i hi => by
        apply h ⟨i.val, by omega⟩
        intro heq
        apply hi
        apply Fin.ext
        have hv : i.val = k.val := congrArg Fin.val heq
        exact hv)

private def deltaFin {n : Nat} (i : Fin n) : H0 (Fin n) :=
  fun j => if j = i then 1 else 0

private def intZMod : ZModule where
  Carrier := Int
  zero := 0
  add := Int.add
  smul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  smul_zero := Int.mul_zero
  zero_smul := Int.zero_mul
  one_smul := Int.one_mul
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  smul_smul := Int.mul_assoc

private def sumH0 {Z : Type} : ∀ n : Nat, (Fin n → H0 Z) → H0 Z
  | 0, _ => fun _ => 0
  | n + 1, F => fun p => sumH0 n (fun i => F ⟨i.val, by omega⟩) p + F ⟨n, by omega⟩ p

private lemma sumH0_eval {Z : Type} :
    ∀ (n : Nat) (F : Fin n → H0 Z) (p : Z),
      sumH0 n F p = sumMod intZMod n (fun i => F i p)
  | 0, _, _ => rfl
  | n + 1, F, p => by
    dsimp only [sumH0, sumMod, intZMod]
    exact congrArg (fun z => z + F ⟨n, by omega⟩ p) (sumH0_eval n _ p)

private lemma h0_decomp {m : Nat} (φ : H0 (Fin m)) :
    φ = sumH0 m (fun x => fun j => φ x * deltaFin x j) := by
  funext j
  rw [sumH0_eval]
  have hsingle := sumMod_single intZMod m j (fun x => φ x * deltaFin x j) (fun i hi => by
    unfold deltaFin
    rw [if_neg (fun h => hi h.symm), Int.mul_zero]
    rfl)
  rw [hsingle]
  unfold deltaFin
  rw [if_pos rfl, Int.mul_one]

private lemma linear_map_sumH0 {Z : Type} {N : ZModule} (L : H0 Z → N.Carrier)
    (hL : IsZLinear L) :
    ∀ (n : Nat) (F : Fin n → H0 Z),
      L (sumH0 n F) = sumMod N n (fun i => L (F i))
  | 0, _ => by
    dsimp only [sumH0, sumMod]
    have hz : (fun _ : Z => (0 : Int)) = (fun p => (0 : Int) * (0 : Int)) := rfl
    rw [hz, hL.2 0 (fun _ => 0), N.zero_smul]
  | n + 1, F => by
    dsimp only [sumH0, sumMod]
    rw [hL.1, linear_map_sumH0 L hL n]

private lemma balanced_left_linear {m n k : Nat} {f : Fin m → Fin k} {g : Fin n → Fin k}
    {N : ZModule} {β : H0 (Fin m) → H0 (Fin n) → N.Carrier}
    (hβ : IsBalancedBilinear f g β) (ψ : H0 (Fin n)) :
    IsZLinear (fun φ => β φ ψ) :=
  ⟨fun φ₁ φ₂ => hβ.1 φ₁ φ₂ ψ, fun c φ => hβ.2.2.1 c φ ψ⟩

private lemma balanced_right_linear {m n k : Nat} {f : Fin m → Fin k} {g : Fin n → Fin k}
    {N : ZModule} {β : H0 (Fin m) → H0 (Fin n) → N.Carrier}
    (hβ : IsBalancedBilinear f g β) (φ : H0 (Fin m)) :
    IsZLinear (fun ψ => β φ ψ) :=
  ⟨fun ψ₁ ψ₂ => hβ.2.1 φ ψ₁ ψ₂, fun c ψ => hβ.2.2.2.1 c φ ψ⟩

private lemma balanced_vanishes_off_fiber {m n k : Nat} {f : Fin m → Fin k} {g : Fin n → Fin k}
    {N : ZModule} {β : H0 (Fin m) → H0 (Fin n) → N.Carrier}
    (hβ : IsBalancedBilinear f g β) (x : Fin m) (y : Fin n) (hne : f x ≠ g y) :
    β (deltaFin x) (deltaFin y) = N.zero := by
  have hL : pullbackAct f (deltaFin (f x)) (deltaFin x) = deltaFin x := by
    funext i
    unfold pullbackAct deltaFin
    by_cases hi : i = x
    · rw [hi, if_pos rfl, if_pos rfl, Int.one_mul]
    · rw [if_neg hi, Int.mul_zero]
  have hR : pullbackAct g (deltaFin (f x)) (deltaFin y) = fun _ => 0 := by
    funext j
    unfold pullbackAct deltaFin
    by_cases hj : j = y
    · rw [hj, if_neg (fun heq => hne heq.symm), Int.zero_mul]
    · rw [if_neg hj, Int.mul_zero]
  have hzero : β (deltaFin x) (fun _ => 0) = N.zero := by
    have hz : (fun _ : Fin n => (0 : Int)) = (fun j => (0 : Int) * deltaFin y j) :=
      funext (fun _ => (Int.zero_mul _).symm)
    rw [hz, hβ.2.2.2.1 0, N.zero_smul]
  calc
    β (deltaFin x) (deltaFin y)
        = β (pullbackAct f (deltaFin (f x)) (deltaFin x)) (deltaFin y) := by rw [hL]
    _ = β (deltaFin x) (pullbackAct g (deltaFin (f x)) (deltaFin y)) := hβ.2.2.2.2 _ _ _
    _ = β (deltaFin x) (fun _ => 0) := by rw [hR]
    _ = N.zero := hzero

private def liftMap {m n k : Nat} (f : Fin m → Fin k) (g : Fin n → Fin k)
    {N : ZModule} (β : H0 (Fin m) → H0 (Fin n) → N.Carrier)
    (h : H0 (FiberProd f g)) : N.Carrier :=
  sumMod N m (fun x => sumMod N n (fun y =>
    if hfg : f x = g y then
      N.smul (h ⟨(x, y), hfg⟩) (β (deltaFin x) (deltaFin y))
    else
      N.zero))

private lemma liftMap_linear {m n k : Nat} (f : Fin m → Fin k) (g : Fin n → Fin k)
    {N : ZModule} (β : H0 (Fin m) → H0 (Fin n) → N.Carrier) :
    IsZLinear (liftMap f g β) := by
  constructor
  · intro h₁ h₂
    unfold liftMap
    rw [← sumMod_add]
    apply sumMod_congr
    intro x
    rw [← sumMod_add]
    apply sumMod_congr
    intro y
    by_cases hfg : f x = g y
    · rw [dif_pos hfg, dif_pos hfg, dif_pos hfg, N.add_smul]
    · rw [dif_neg hfg, dif_neg hfg, dif_neg hfg, N.zero_add]
  · intro c h
    unfold liftMap
    rw [← sumMod_smul]
    apply sumMod_congr
    intro x
    rw [← sumMod_smul]
    apply sumMod_congr
    intro y
    by_cases hfg : f x = g y
    · rw [dif_pos hfg, dif_pos hfg, N.smul_smul]
    · rw [dif_neg hfg, dif_neg hfg, N.smul_zero]

private lemma liftMap_kunneth {m n k : Nat} (f : Fin m → Fin k) (g : Fin n → Fin k)
    {N : ZModule} (β : H0 (Fin m) → H0 (Fin n) → N.Carrier)
    (hβ : IsBalancedBilinear f g β) (φ : H0 (Fin m)) (ψ : H0 (Fin n)) :
    liftMap f g β (kunnethMap f g φ ψ) = β φ ψ := by
  have hβ_expand : β φ ψ =
      sumMod N m (fun x => N.smul (φ x) (β (deltaFin x) ψ)) := by
    calc
      β φ ψ = β (sumH0 m (fun x => fun j => φ x * deltaFin x j)) ψ :=
        congrArg (fun u => β u ψ) (h0_decomp φ)
      _ = sumMod N m (fun x => β (fun j => φ x * deltaFin x j) ψ) :=
        linear_map_sumH0 (fun u => β u ψ) (balanced_left_linear hβ ψ) m _
      _ = sumMod N m (fun x => N.smul (φ x) (β (deltaFin x) ψ)) :=
        sumMod_congr N m _ _ (fun x => hβ.2.2.1 (φ x) (deltaFin x) ψ)
  rw [hβ_expand]
  unfold liftMap
  apply sumMod_congr
  intro x
  have hψ_expand : β (deltaFin x) ψ =
      sumMod N n (fun y => N.smul (ψ y) (β (deltaFin x) (deltaFin y))) := by
    calc
      β (deltaFin x) ψ =
          β (deltaFin x) (sumH0 n (fun y => fun j => ψ y * deltaFin y j)) :=
        congrArg (fun v => β (deltaFin x) v) (h0_decomp ψ)
      _ = sumMod N n (fun y => β (deltaFin x) (fun j => ψ y * deltaFin y j)) :=
        linear_map_sumH0 (fun v => β (deltaFin x) v) (balanced_right_linear hβ (deltaFin x)) n _
      _ = sumMod N n (fun y => N.smul (ψ y) (β (deltaFin x) (deltaFin y))) :=
        sumMod_congr N n _ _ (fun y => hβ.2.2.2.1 (ψ y) (deltaFin x) (deltaFin y))
  rw [hψ_expand, ← sumMod_smul]
  apply sumMod_congr
  intro y
  by_cases hfg : f x = g y
  · rw [dif_pos hfg]
    unfold kunnethMap
    dsimp only
    rw [N.smul_smul]
  · rw [dif_neg hfg, balanced_vanishes_off_fiber hβ x y hfg, N.smul_zero, N.smul_zero]

private lemma fiber_h0_decomp {m n k : Nat} (f : Fin m → Fin k) (g : Fin n → Fin k)
    (h : H0 (FiberProd f g)) :
    h = sumH0 m (fun x =>
          sumH0 n (fun y =>
            if hfg : f x = g y then
              fun p => h ⟨(x, y), hfg⟩ * kunnethMap f g (deltaFin x) (deltaFin y) p
            else
              fun _ => 0)) := by
  funext p
  rcases p with ⟨⟨x₀, y₀⟩, hp⟩
  dsimp only at hp
  rw [sumH0_eval]
  have houter := sumMod_single intZMod m x₀
    (fun x => sumH0 n (fun y =>
      if hfg : f x = g y then
        fun q => h ⟨(x, y), hfg⟩ * kunnethMap f g (deltaFin x) (deltaFin y) q
      else
        fun _ => 0) ⟨(x₀, y₀), hp⟩)
    (fun x hx => by
      rw [sumH0_eval]
      refine Eq.trans (sumMod_congr intZMod n _ (fun _ => intZMod.zero) ?_) (sumMod_zero intZMod n)
      intro y
      by_cases hfg : f x = g y
      · rw [dif_pos hfg]
        unfold kunnethMap deltaFin
        dsimp only
        rw [if_neg (fun heq => hx heq.symm), Int.zero_mul, Int.mul_zero]
        rfl
      · rw [dif_neg hfg]; rfl)
  rw [houter, sumH0_eval]
  have hinner := sumMod_single intZMod n y₀
    (fun y => (if hfg : f x₀ = g y then
      fun q => h ⟨(x₀, y), hfg⟩ * kunnethMap f g (deltaFin x₀) (deltaFin y) q
    else
      fun _ => 0) ⟨(x₀, y₀), hp⟩)
    (fun y hy => by
      by_cases hfg : f x₀ = g y
      · rw [dif_pos hfg]
        unfold kunnethMap deltaFin
        dsimp only
        rw [if_pos rfl, if_neg (fun heq => hy heq.symm), Int.mul_zero, Int.mul_zero]
        rfl
      · rw [dif_neg hfg]; rfl)
  rw [hinner, dif_pos hp]
  unfold kunnethMap deltaFin
  dsimp only
  rw [if_pos rfl, if_pos rfl, Int.mul_one, Int.mul_one]

private lemma liftMap_unique {m n k : Nat} (f : Fin m → Fin k) (g : Fin n → Fin k)
    {N : ZModule} (β : H0 (Fin m) → H0 (Fin n) → N.Carrier)
    (L' : H0 (FiberProd f g) → N.Carrier) (hL' : IsZLinear L')
    (hfac : ∀ φ ψ, L' (kunnethMap f g φ ψ) = β φ ψ) (h : H0 (FiberProd f g)) :
    L' h = liftMap f g β h := by
  have hdecomp := congrArg L' (fiber_h0_decomp f g h)
  rw [hdecomp, linear_map_sumH0 L' hL']
  unfold liftMap
  apply sumMod_congr
  intro x
  rw [linear_map_sumH0 L' hL']
  apply sumMod_congr
  intro y
  by_cases hfg : f x = g y
  · rw [dif_pos hfg, dif_pos hfg, hL'.2, hfac]
  · rw [dif_neg hfg, dif_neg hfg]
    have hz : (fun _ : FiberProd f g => (0 : Int)) = (fun p => (0 : Int) * (0 : Int)) := rfl
    rw [hz, hL'.2 0 (fun _ => 0), N.zero_smul]

private lemma sumNat_congr :
    ∀ (n : Nat) (F G : Fin n → Nat), (∀ i, F i = G i) → sumNat n F = sumNat n G
  | 0, _, _, _ => rfl
  | n + 1, F, G, h => by
    dsimp only [sumNat]
    rw [sumNat_congr n _ _ (fun i => h ⟨i.val, by omega⟩), h ⟨n, by omega⟩]

private lemma sumNat_zero : ∀ n : Nat, sumNat n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    dsimp only [sumNat]
    rw [sumNat_zero n]

private lemma sumNat_add :
    ∀ (n : Nat) (F G : Fin n → Nat),
      sumNat n (fun i => F i + G i) = sumNat n F + sumNat n G
  | 0, _, _ => rfl
  | n + 1, F, G => by
    dsimp only [sumNat]
    rw [sumNat_add n]
    omega

private lemma sumNat_mul_right (c : Nat) :
    ∀ (n : Nat) (F : Fin n → Nat),
      sumNat n (fun i => F i * c) = sumNat n F * c
  | 0, _ => by dsimp only [sumNat]; omega
  | n + 1, F => by
    dsimp only [sumNat]
    rw [sumNat_mul_right c n, Nat.add_mul]

private lemma sumNat_swap :
    ∀ (m n : Nat) (F : Fin m → Fin n → Nat),
      sumNat m (fun x => sumNat n (fun y => F x y)) =
        sumNat n (fun y => sumNat m (fun x => F x y))
  | 0, n, _ => by
    dsimp only [sumNat]
    exact (sumNat_zero n).symm
  | m + 1, n, F => by
    dsimp only [sumNat]
    rw [sumNat_swap m n, ← sumNat_add]

private lemma sumNat_indicator_eq :
    ∀ (k : Nat) (a : Fin k) (F : Fin k → Nat),
      sumNat k (fun s => (if decide (a = s) then 1 else 0) * F s) = F a
  | 0, a, _ => absurd a.isLt (by omega)
  | k + 1, a, F => by
    dsimp only [sumNat]
    by_cases ha : a.val = k
    · have ha_eq : a = ⟨k, by omega⟩ := Fin.ext ha
      have hzero : sumNat k (fun s => (if decide (a = ⟨s.val, by omega⟩) then 1 else 0) *
          F ⟨s.val, by omega⟩) = 0 := by
        rw [sumNat_congr k _ (fun _ => 0)]
        · exact sumNat_zero k
        · intro s
          have hne : a ≠ ⟨s.val, by omega⟩ := by
            intro heq
            have hv : a.val = s.val := congrArg Fin.val heq
            have hs : s.val < k := s.isLt
            omega
          simp [hne]
      rw [hzero, Nat.zero_add, ha_eq]
      simp
    · have hlt : a.val < k := by have := a.isLt; omega
      have hne : a ≠ ⟨k, by omega⟩ := by
        intro heq
        have hv : a.val = k := congrArg Fin.val heq
        omega
      have hlast : (if decide (a = ⟨k, by omega⟩) then 1 else 0) * F ⟨k, by omega⟩ = 0 := by
        simp [hne]
      rw [hlast, Nat.add_zero]
      have ih := sumNat_indicator_eq k ⟨a.val, hlt⟩ (fun s => F ⟨s.val, by omega⟩)
      have heq : sumNat k (fun s => (if decide (a = ⟨s.val, by omega⟩) then 1 else 0) *
          F ⟨s.val, by omega⟩) =
          sumNat k (fun s => (if decide ((⟨a.val, hlt⟩ : Fin k) = s) then 1 else 0) *
          F ⟨s.val, by omega⟩) := by
        apply sumNat_congr
        intro s
        by_cases hval : a.val = s.val
        · have h1 : a = ⟨s.val, by omega⟩ := Fin.ext hval
          simp [h1]
        · have h1 : a ≠ ⟨s.val, by omega⟩ := fun h => hval (congrArg Fin.val h)
          have h2 : (⟨a.val, hlt⟩ : Fin k) ≠ s := fun h => hval (congrArg Fin.val h)
          simp [h1, h2]
      rw [heq, ih]

private lemma fiberwise_kunneth_count (m n k : Nat) (f : Fin m → Fin k) (g : Fin n → Fin k) :
    sumNat m (fun x => countFin n (fun y => decide (f x = g y))) =
      sumNat k (fun s =>
        countFin m (fun x => decide (f x = s)) * countFin n (fun y => decide (g y = s))) := by
  calc
    sumNat m (fun x => countFin n (fun y => decide (f x = g y)))
        = sumNat m (fun x => sumNat k (fun s =>
            (if decide (f x = s) then 1 else 0) * countFin n (fun y => decide (g y = s)))) := by
          apply sumNat_congr
          intro x
          have h1 := sumNat_indicator_eq k (f x) (fun s => countFin n (fun y => decide (g y = s)))
          rw [h1]
          unfold countFin
          apply sumNat_congr
          intro y
          by_cases heq : f x = g y
          · simp [heq]
          · have hne : g y ≠ f x := fun h => heq h.symm
            simp [heq, hne]
    _ = sumNat k (fun s => sumNat m (fun x =>
          (if decide (f x = s) then 1 else 0) * countFin n (fun y => decide (g y = s)))) :=
        sumNat_swap m k _
    _ = sumNat k (fun s =>
          countFin m (fun x => decide (f x = s)) * countFin n (fun y => decide (g y = s))) := by
        apply sumNat_congr
        intro s
        unfold countFin
        exact sumNat_mul_right _ m _

end OMA.P_mo_373102

theorem OMA.solution : type_of% @OMA.S_mo_373102.main := by
  refine ⟨?_, OMA.P_mo_373102.fiberwise_kunneth_count, ?_⟩
  · intro m n k f g
    refine ⟨?_, ?_⟩
    · intro a φ ψ
      funext p
      unfold kunnethMap pullbackAct
      rcases p with ⟨⟨x, y⟩, hfg⟩
      dsimp only at hfg ⊢
      rw [hfg, ← Int.mul_assoc, Int.mul_comm (a (g y)) (φ x), Int.mul_assoc]
    · intro N β hβ
      exact ⟨OMA.P_mo_373102.liftMap f g β,
        OMA.P_mo_373102.liftMap_linear f g β,
        OMA.P_mo_373102.liftMap_kunneth f g β hβ,
        OMA.P_mo_373102.liftMap_unique f g β⟩
  · refine ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => true, ?_, ?_⟩
    · exact ⟨⟨((), ()), rfl⟩⟩
    · rintro ⟨_, h⟩
      cases h
