import OMAStatements.S_mo_486415

open OMA.S_mo_486415

/-!
# Proof of MathOverflow 486415: What characterizes "every new real is generic"?

All helper definitions and lemmas are `private` and proved from first principles.
-/

namespace OMA.P_mo_486415

/-! ### Prefix, List, and Tree Helpers -/

private theorem isPrefix_refl (s : List Bool) : IsPrefix s s :=
  ⟨[], (List.append_nil s).symm⟩

private theorem isPrefix_trans {s t u : List Bool}
    (h₁ : IsPrefix s t) (h₂ : IsPrefix t u) : IsPrefix s u := by
  rcases h₁ with ⟨v₁, rfl⟩
  rcases h₂ with ⟨v₂, rfl⟩
  exact ⟨v₁ ++ v₂, List.append_assoc s v₁ v₂⟩

private theorem isPrefix_append_singleton (s : List Bool) (b : Bool) :
    IsPrefix s (s ++ [b]) :=
  ⟨[b], rfl⟩

private theorem mem_of_append (T : BinTree) : ∀ (u s : List Bool), T.mem (s ++ u) → T.mem s
  | [], s, h => by rw [List.append_nil] at h; exact h
  | b :: us, s, h => by
    have h' : T.mem ((s ++ [b]) ++ us) := by
      rw [List.append_assoc]
      exact h
    exact T.prefix_closed s b (mem_of_append T us (s ++ [b]) h')

private theorem mem_of_isPrefix (T : BinTree) {s t : List Bool}
    (ht : T.mem t) (h : IsPrefix s t) : T.mem s := by
  rcases h with ⟨u, rfl⟩
  exact mem_of_append T u s ht

private theorem list_getD_append_left {l₁ l₂ : List Bool} {i : Nat} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  induction l₁ generalizing i with
  | nil => cases h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ h)

private theorem list_getD_append_right {l₁ l₂ : List Bool} {i : Nat} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i false = l₂.getD (i - l₁.length) false := by
  induction l₁ generalizing i with
  | nil => simp only [List.nil_append, List.length_nil, Nat.sub_zero]
  | cons x xs ih =>
    cases i with
    | zero => cases h
    | succ j =>
      have hj : xs.length ≤ j := Nat.le_of_succ_le_succ h
      change (xs ++ l₂).getD j false = l₂.getD (j + 1 - (xs.length + 1)) false
      have hsub : j + 1 - (xs.length + 1) = j - xs.length := by omega
      rw [hsub]
      exact ih hj

private theorem getD_eq_of_isPrefix {s t : List Bool} {i : Nat}
    (h : IsPrefix s t) (hi : i < s.length) : t.getD i false = s.getD i false := by
  rcases h with ⟨u, rfl⟩
  exact list_getD_append_left hi

private theorem incomparable_diverges :
    ∀ (u v : List Bool), Incomparable u v →
      ∃ w, (IsPrefix (w ++ [false]) u ∧ IsPrefix (w ++ [true]) v) ∨
           (IsPrefix (w ++ [true]) u ∧ IsPrefix (w ++ [false]) v)
  | [], v, h => absurd ⟨v, rfl⟩ h.1
  | a :: us, [], h => absurd ⟨a :: us, rfl⟩ h.2
  | a :: us, b :: vs, h => by
    cases a with
    | false =>
      cases b with
      | false =>
        have hin : Incomparable us vs := by
          refine ⟨fun ⟨w, hw⟩ => h.1 ⟨w, by rw [hw]; rfl⟩,
                  fun ⟨w, hw⟩ => h.2 ⟨w, by rw [hw]; rfl⟩⟩
        rcases incomparable_diverges us vs hin with ⟨w, hw⟩
        refine ⟨false :: w, ?_⟩
        cases hw with
        | inl h1 =>
          rcases h1.1 with ⟨r₁, hr₁⟩
          rcases h1.2 with ⟨r₂, hr₂⟩
          exact Or.inl ⟨⟨r₁, by rw [hr₁]; rfl⟩, ⟨r₂, by rw [hr₂]; rfl⟩⟩
        | inr h2 =>
          rcases h2.1 with ⟨r₁, hr₁⟩
          rcases h2.2 with ⟨r₂, hr₂⟩
          exact Or.inr ⟨⟨r₁, by rw [hr₁]; rfl⟩, ⟨r₂, by rw [hr₂]; rfl⟩⟩
      | true =>
        exact ⟨[], Or.inl ⟨⟨us, rfl⟩, ⟨vs, rfl⟩⟩⟩
    | true =>
      cases b with
      | false =>
        exact ⟨[], Or.inr ⟨⟨us, rfl⟩, ⟨vs, rfl⟩⟩⟩
      | true =>
        have hin : Incomparable us vs := by
          refine ⟨fun ⟨w, hw⟩ => h.1 ⟨w, by rw [hw]; rfl⟩,
                  fun ⟨w, hw⟩ => h.2 ⟨w, by rw [hw]; rfl⟩⟩
        rcases incomparable_diverges us vs hin with ⟨w, hw⟩
        refine ⟨true :: w, ?_⟩
        cases hw with
        | inl h1 =>
          rcases h1.1 with ⟨r₁, hr₁⟩
          rcases h1.2 with ⟨r₂, hr₂⟩
          exact Or.inl ⟨⟨r₁, by rw [hr₁]; rfl⟩, ⟨r₂, by rw [hr₂]; rfl⟩⟩
        | inr h2 =>
          rcases h2.1 with ⟨r₁, hr₁⟩
          rcases h2.2 with ⟨r₂, hr₂⟩
          exact Or.inr ⟨⟨r₁, by rw [hr₁]; rfl⟩, ⟨r₂, by rw [hr₂]; rfl⟩⟩

private theorem incomparable_diverges_above {p u v : List Bool}
    (hpu : IsPrefix p u) (hpv : IsPrefix p v) (hin : Incomparable u v) :
    ∃ w, IsPrefix p w ∧
      ((IsPrefix (w ++ [false]) u ∧ IsPrefix (w ++ [true]) v) ∨
       (IsPrefix (w ++ [true]) u ∧ IsPrefix (w ++ [false]) v)) := by
  rcases hpu with ⟨u', rfl⟩
  rcases hpv with ⟨v', rfl⟩
  have hin' : Incomparable u' v' := by
    refine ⟨fun ⟨r, hr⟩ => hin.1 ⟨r, by rw [hr, List.append_assoc]⟩,
            fun ⟨r, hr⟩ => hin.2 ⟨r, by rw [hr, List.append_assoc]⟩⟩
  rcases incomparable_diverges u' v' hin' with ⟨w', hw'⟩
  refine ⟨p ++ w', ⟨w', rfl⟩, ?_⟩
  cases hw' with
  | inl h1 =>
    rcases h1.1 with ⟨r₁, hr₁⟩
    rcases h1.2 with ⟨r₂, hr₂⟩
    exact Or.inl ⟨⟨r₁, by simp [hr₁, List.append_assoc]⟩,
                  ⟨r₂, by simp [hr₂, List.append_assoc]⟩⟩
  | inr h2 =>
    rcases h2.1 with ⟨r₁, hr₁⟩
    rcases h2.2 with ⟨r₂, hr₂⟩
    exact Or.inr ⟨⟨r₁, by simp [hr₁, List.append_assoc]⟩,
                  ⟨r₂, by simp [hr₂, List.append_assoc]⟩⟩

/-! ### Properties of `dupPad` -/

private theorem dupPad_append (s t : List Bool) :
    dupPad (s ++ t) = dupPad s ++ dupPad t := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    change b :: b :: dupPad (bs ++ t) = b :: b :: (dupPad bs ++ dupPad t)
    rw [ih]

private theorem dupPad_length (s : List Bool) : (dupPad s).length = 2 * s.length := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    change (dupPad bs).length + 2 = 2 * (bs.length + 1)
    omega

private theorem dupPad_getD_pair (s : List Bool) :
    ∀ k, k < s.length →
      (dupPad s).getD (2 * k) false = s.getD k false ∧
      (dupPad s).getD (2 * k + 1) false = s.getD k false := by
  induction s with
  | nil => intro k hk; cases hk
  | cons b bs ih =>
    intro k hk
    cases k with
    | zero => exact ⟨rfl, rfl⟩
    | succ j =>
      have hj : j < bs.length := Nat.lt_of_succ_lt_succ hk
      have h2j : 2 * (j + 1) = (2 * j) + 2 := by omega
      have h2j1 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [h2j1, h2j]
      exact ih j hj

private theorem imageTree_dupPad_pair_eq {T : BinTree} {u : List Bool}
    (hu : (imageTree dupPad T).mem u) (k : Nat) (hk : 2 * k + 1 < u.length) :
    u.getD (2 * k) false = u.getD (2 * k + 1) false := by
  rcases hu with ⟨s, _, hpref⟩
  have hlen : u.length ≤ (dupPad s).length := by
    rcases hpref with ⟨r, hr⟩
    rw [hr, List.length_append]; omega
  rw [dupPad_length] at hlen
  have hks : k < s.length := by omega
  have he1 : (dupPad s).getD (2 * k) false = u.getD (2 * k) false :=
    getD_eq_of_isPrefix hpref (by omega)
  have he2 : (dupPad s).getD (2 * k + 1) false = u.getD (2 * k + 1) false :=
    getD_eq_of_isPrefix hpref hk
  rcases dupPad_getD_pair s k hks with ⟨hp1, hp2⟩
  rw [← he1, ← he2, hp1, hp2]

private def unDup : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | b :: _ :: rest => b :: unDup rest

private theorem dupPad_unDup_of_pair_eq :
    ∀ (u : List Bool),
      u.length % 2 = 0 →
      (∀ k, 2 * k + 1 < u.length → u.getD (2 * k) false = u.getD (2 * k + 1) false) →
      dupPad (unDup u) = u
  | [], _, _ => rfl
  | [b], heven, _ => by simp only [List.length_cons, List.length_nil] at heven; omega
  | a :: b :: rest, heven, hpair => by
    have hab : a = b := hpair 0 (by simp only [List.length_cons]; omega)
    subst hab
    have hrest_even : rest.length % 2 = 0 := by
      simp only [List.length_cons] at heven; omega
    have hrest_pair : ∀ k, 2 * k + 1 < rest.length →
        rest.getD (2 * k) false = rest.getD (2 * k + 1) false := by
      intro k hk
      have h1 := hpair (k + 1) (by simp only [List.length_cons]; omega)
      have h2k : 2 * (k + 1) = (2 * k) + 2 := by omega
      have h2k1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h2k1, h2k] at h1
      exact h1
    change a :: a :: dupPad (unDup rest) = a :: a :: rest
    rw [dupPad_unDup_of_pair_eq rest hrest_even hrest_pair]

private theorem isPrefix_of_dupPad_isPrefix :
    ∀ (s t : List Bool), IsPrefix (dupPad s) (dupPad t) → IsPrefix s t
  | [], t, _ => ⟨t, rfl⟩
  | a :: as, [], ⟨r, hr⟩ => by cases hr
  | a :: as, b :: bs, ⟨r, hr⟩ => by
    change b :: b :: dupPad bs = a :: a :: (dupPad as ++ r) at hr
    have hab : b = a := List.cons.inj hr |>.1
    have htail : dupPad bs = dupPad as ++ r := List.cons.inj (List.cons.inj hr).2 |>.2
    subst hab
    rcases isPrefix_of_dupPad_isPrefix as bs ⟨r, htail⟩ with ⟨u, hu⟩
    exact ⟨u, by rw [hu]; rfl⟩

private theorem dupPad_mono : IsMonotoneTreeMap dupPad := by
  rintro s t ⟨u, rfl⟩
  exact ⟨dupPad u, dupPad_append s u⟩

private theorem dupPad_incomp : PreservesIncomp dupPad := by
  intro s
  have h1 : dupPad (s ++ [false]) = dupPad s ++ [false, false] := dupPad_append s [false]
  have h2 : dupPad (s ++ [true]) = dupPad s ++ [true, true] := dupPad_append s [true]
  rw [h1, h2]
  refine ⟨fun ⟨r, hr⟩ => ?_, fun ⟨r, hr⟩ => ?_⟩
  · rw [List.append_assoc] at hr
    have hcancel := List.append_cancel_left hr
    cases hcancel
  · rw [List.append_assoc] at hr
    have hcancel := List.append_cancel_left hr
    cases hcancel

/-! ### Part 1: General Tree-Forcing Obstruction -/

private theorem perfect_has_long_node {T : BinTree} (hT : IsPerfect T) :
    ∀ n, ∃ s, T.mem s ∧ n ≤ s.length
  | 0 => ⟨[], T.root_mem, Nat.le_refl 0⟩
  | n + 1 => by
    rcases perfect_has_long_node hT n with ⟨s, hs, hlen⟩
    rcases hT s hs with ⟨t, ⟨u, rfl⟩, htf, _⟩
    refine ⟨(s ++ u) ++ [false], htf, ?_⟩
    rw [List.length_append, List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem not_forcesPairMismatch_of_dupPad {Q R : BinTree}
    (hQ : IsPerfect Q) (hsub : SubTree (imageTree dupPad Q) R) :
    ¬ ForcesPairMismatch R := by
  rintro ⟨k, hk⟩
  rcases perfect_has_long_node hQ (k + 1) with ⟨s, hs, hlen⟩
  have hmem : (imageTree dupPad Q).mem (dupPad s) := ⟨s, hs, isPrefix_refl (dupPad s)⟩
  have hRmem : R.mem (dupPad s) := hsub (dupPad s) hmem
  have hlt : 2 * k + 1 < (dupPad s).length := by rw [dupPad_length]; omega
  have hne := hk (dupPad s) hRmem hlt
  have heq := imageTree_dupPad_pair_eq hmem k hlt
  exact hne heq

private theorem general_obstruction (P : BinTree → Prop)
    (hnonempty : ∃ T, P T) (hperf : ∀ T, P T → IsPerfect T)
    (hdp : DupPadDensePullback P) (D : BinTree → Prop) (hD : IsTreeDense P D) :
    ¬ (∀ R, P R → D R → ForcesPairMismatch R) := by
  intro hall
  rcases hnonempty with ⟨T, hT⟩
  rcases hdp T hT D hD with ⟨Q, R, hQ, _, hR, hDR, hsub⟩
  exact not_forcesPairMismatch_of_dupPad (hperf Q hQ) hsub (hall R hR hDR)

/-! ### Part 2: Sacks Forcing Closure and Dense Pullback -/

private theorem isPerfect_fullTree : IsPerfect fullTree :=
  fun s _ => ⟨s, isPrefix_refl s, trivial, trivial⟩

private theorem isPerfect_imageTree (f : List Bool → List Bool)
    (hmono : IsMonotoneTreeMap f) (hincomp : PreservesIncomp f)
    (T : BinTree) (hT : IsPerfect T) : IsPerfect (imageTree f T) := by
  intro u ⟨s, hs, hpref⟩
  rcases hT s hs with ⟨t, hst, htf, htt⟩
  have hft : IsPrefix (f s) (f t) := hmono s t hst
  have huf : IsPrefix u (f t) := isPrefix_trans hpref hft
  have hft0 : IsPrefix (f t) (f (t ++ [false])) := hmono t (t ++ [false]) (isPrefix_append_singleton t false)
  have hft1 : IsPrefix (f t) (f (t ++ [true])) := hmono t (t ++ [true]) (isPrefix_append_singleton t true)
  rcases incomparable_diverges_above hft0 hft1 (hincomp t) with ⟨w, hftw, hdiv⟩
  refine ⟨w, isPrefix_trans huf hftw, ?_, ?_⟩
  · cases hdiv with
    | inl h => exact ⟨t ++ [false], htf, h.1⟩
    | inr h => exact ⟨t ++ [true], htt, h.2⟩
  · cases hdiv with
    | inl h => exact ⟨t ++ [true], htt, h.2⟩
    | inr h => exact ⟨t ++ [false], htf, h.1⟩

private theorem sacks_dupPadDensePullback : DupPadDensePullback IsPerfect := by
  intro T hT D hD
  have himg : IsPerfect (imageTree dupPad T) :=
    isPerfect_imageTree dupPad dupPad_mono dupPad_incomp T hT
  rcases hD (imageTree dupPad T) himg with ⟨R, hR, hRsub, hDR⟩
  let Q : BinTree :=
    { mem := fun s => T.mem s ∧ R.mem (dupPad s)
      root_mem := ⟨T.root_mem, R.root_mem⟩
      prefix_closed := fun s b h => by
        refine ⟨T.prefix_closed s b h.1, ?_⟩
        have h2 : R.mem ((dupPad s ++ [b]) ++ [b]) := by
          have heq : dupPad (s ++ [b]) = (dupPad s ++ [b]) ++ [b] := by
            rw [dupPad_append, List.append_assoc]; rfl
          rw [← heq]
          exact h.2
        exact R.prefix_closed (dupPad s) b (R.prefix_closed (dupPad s ++ [b]) b h2) }
  have hQsub : SubTree Q T := fun _ h => h.1
  have hQimg : SubTree (imageTree dupPad Q) R := fun u ⟨s, hs, hpref⟩ =>
    mem_of_isPrefix R hs.2 hpref
  have hQperf : IsPerfect Q := by
    intro s hs
    rcases hR (dupPad s) hs.2 with ⟨w, hsw, hwf, hwt⟩
    have hweven : w.length % 2 = 0 := by
      refine if hev : w.length % 2 = 0 then hev else ?_
      exfalso
      let k := w.length / 2
      have hlenw : w.length = 2 * k + 1 := by omega
      have hltf : 2 * k + 1 < (w ++ [false]).length := by rw [List.length_append]; simp; omega
      have hltt : 2 * k + 1 < (w ++ [true]).length := by rw [List.length_append]; simp; omega
      have hpf := imageTree_dupPad_pair_eq (hRsub (w ++ [false]) hwf) k hltf
      have hpt := imageTree_dupPad_pair_eq (hRsub (w ++ [true]) hwt) k hltt
      have hl1 : (w ++ [false]).getD (2 * k) false = w.getD (2 * k) false :=
        list_getD_append_left (by omega)
      have hl2 : (w ++ [true]).getD (2 * k) false = w.getD (2 * k) false :=
        list_getD_append_left (by omega)
      have hr1 : (w ++ [false]).getD (2 * k + 1) false = false := by
        rw [list_getD_append_right (by omega)]
        have hz : 2 * k + 1 - w.length = 0 := by omega
        rw [hz]; rfl
      have hr2 : (w ++ [true]).getD (2 * k + 1) false = true := by
        rw [list_getD_append_right (by omega)]
        have hz : 2 * k + 1 - w.length = 0 := by omega
        rw [hz]; rfl
      rw [hl1, hr1] at hpf
      rw [hl2, hr2] at hpt
      rw [hpf] at hpt
      cases hpt
    have hwpair : ∀ k, 2 * k + 1 < w.length → w.getD (2 * k) false = w.getD (2 * k + 1) false :=
      fun k hk => imageTree_dupPad_pair_eq (hRsub w (R.prefix_closed w false hwf)) k hk
    let t := unDup w
    have hwt_eq : dupPad t = w := dupPad_unDup_of_pair_eq w hweven hwpair
    have hst : IsPrefix s t := by
      apply isPrefix_of_dupPad_isPrefix s t
      rw [hwt_eq]; exact hsw
    have hbranch : ∀ b : Bool, R.mem (w ++ [b]) → Q.mem (t ++ [b]) := by
      intro b hwb
      rcases hR (w ++ [b]) hwb with ⟨v, ⟨u, rfl⟩, hvf, _⟩
      let ext := ((w ++ [b]) ++ u) ++ [false]
      have hext_mem : R.mem ext := hvf
      have hext_img : (imageTree dupPad T).mem ext := hRsub ext hext_mem
      have hlen_ext : 2 * t.length + 1 < ext.length := by
        have hwl : w.length = 2 * t.length := by rw [← hwt_eq, dupPad_length]
        simp only [ext, List.length_append, List.length_cons, List.length_nil]
        omega
      have hpair_ext := imageTree_dupPad_pair_eq hext_img t.length hlen_ext
      have hwl : w.length = 2 * t.length := by rw [← hwt_eq, dupPad_length]
      have hget_even : ext.getD (2 * t.length) false = b := by
        simp only [ext]
        rw [List.append_assoc, List.append_assoc]
        rw [list_getD_append_right (by omega)]
        have hz : 2 * t.length - w.length = 0 := by omega
        rw [hz]; rfl
      have hrest_nonempty : (u ++ [false]) ≠ [] := by
        cases u <;> simp
      cases hrest : (u ++ [false]) with
      | nil => exact absurd hrest hrest_nonempty
      | cons c cs =>
        have hget_odd : ext.getD (2 * t.length + 1) false = c := by
          simp only [ext]
          rw [List.append_assoc, List.append_assoc]
          have hcat : [b] ++ (u ++ [false]) = b :: c :: cs := by rw [hrest]; rfl
          rw [hcat]
          rw [list_getD_append_right (by omega)]
          have h1 : 2 * t.length + 1 - w.length = 1 := by omega
          rw [h1]; rfl
        rw [hget_even, hget_odd] at hpair_ext
        subst hpair_ext
        have hpref_dup : IsPrefix (dupPad (t ++ [b])) ext := by
          refine ⟨cs, ?_⟩
          rw [dupPad_append, hwt_eq]
          simp only [ext, dupPad]
          simp [List.append_assoc, hrest]
        have hRdup : R.mem (dupPad (t ++ [b])) := mem_of_isPrefix R hext_mem hpref_dup
        rcases hRsub (dupPad (t ++ [b])) hRdup with ⟨t', ht'T, ht'pref⟩
        have hTmem : T.mem (t ++ [b]) :=
          mem_of_isPrefix T ht'T (isPrefix_of_dupPad_isPrefix (t ++ [b]) t' ht'pref)
        exact ⟨hTmem, hRdup⟩
    exact ⟨t, hst, hbranch false hwf, hbranch true hwt⟩
  exact ⟨Q, R, hQperf, hQsub, hR, hDR, hQimg⟩

/-! ### Part 3: Silver Forcing Separation -/

private def silverExtendTo (p : SilverCond) (s : List Bool) : Nat → List Bool
  | 0 => s
  | k + 1 =>
    let prev := silverExtendTo p s k
    let bit := match p.val prev.length with
      | some b => b
      | none => false
    prev ++ [bit]

private theorem silverExtendTo_length (p : SilverCond) (s : List Bool) (k : Nat) :
    (silverExtendTo p s k).length = s.length + k := by
  induction k with
  | zero => simp [silverExtendTo]
  | succ j ih =>
    change (silverExtendTo p s j ++ [_]).length = s.length + (j + 1)
    rw [List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem silverExtendTo_prefix (p : SilverCond) (s : List Bool) (k : Nat) :
    IsPrefix s (silverExtendTo p s k) := by
  induction k with
  | zero => exact isPrefix_refl s
  | succ j ih =>
    exact isPrefix_trans ih (isPrefix_append_singleton _ _)

private theorem silverExtendTo_mem (p : SilverCond) (s : List Bool)
    (hs : (silverTree p).mem s) (k : Nat) :
    (silverTree p).mem (silverExtendTo p s k) := by
  induction k with
  | zero => exact hs
  | succ j ih =>
    let prev := silverExtendTo p s j
    let bit := match p.val prev.length with | some b => b | none => false
    intro i c hi hp
    have hlt : i < prev.length + 1 := by
      change i < (prev ++ [bit]).length at hi
      rw [List.length_append] at hi
      simp only [List.length_cons, List.length_nil] at hi
      omega
    refine if hil : i < prev.length then ?_ else ?_
    · change (prev ++ [bit]).getD i false = c
      rw [list_getD_append_left hil]
      exact ih i c hil hp
    · have hieq : i = prev.length := by omega
      subst hieq
      change (prev ++ [bit]).getD prev.length false = c
      rw [list_getD_append_right (Nat.le_refl _)]
      have hz : prev.length - prev.length = 0 := by omega
      rw [hz]
      change bit = c
      simp only [bit, hp]

private theorem isPerfect_silverTree (p : SilverCond) : IsPerfect (silverTree p) := by
  intro s hs
  rcases p.coinf s.length with ⟨m, hm, hnone⟩
  let t := silverExtendTo p s (m - s.length)
  have htlen : t.length = m := by
    change (silverExtendTo p s (m - s.length)).length = m
    rw [silverExtendTo_length]; omega
  have htmem : (silverTree p).mem t := silverExtendTo_mem p s hs (m - s.length)
  have hstep : ∀ b : Bool, (silverTree p).mem (t ++ [b]) := by
    intro b i c hi hp
    rw [List.length_append] at hi
    simp only [List.length_cons, List.length_nil] at hi
    refine if hil : i < t.length then ?_ else ?_
    · rw [list_getD_append_left hil]
      exact htmem i c hil hp
    · have hieq : i = m := by omega
      subst hieq
      rw [hnone] at hp
      cases hp
  exact ⟨t, silverExtendTo_prefix p s (m - s.length), hstep false, hstep true⟩

private theorem xor_invol (b m : Bool) : xor (xor b m) m = b := by
  cases b <;> cases m <;> rfl

private theorem silverFlip_props (mask : Nat → Bool) (p q : SilverCond) :
    silverFlip mask (silverFlip mask p) = p ∧
    (SilverLe p q ↔ SilverLe (silverFlip mask p) (silverFlip mask q)) := by
  have hext : ∀ {a b : SilverCond}, a.val = b.val → a = b := by
    intro a b h; cases a; cases b; cases h; rfl
  have hinvol : ∀ r : SilverCond, silverFlip mask (silverFlip mask r) = r := by
    intro r
    apply hext
    funext n
    dsimp [silverFlip]
    cases r.val n with
    | none => rfl
    | some b => dsimp only; rw [xor_invol]
  refine ⟨hinvol p, ?_⟩
  have hmono : ∀ a b : SilverCond, SilverLe a b → SilverLe (silverFlip mask a) (silverFlip mask b) := by
    intro a b hab n c hbc
    dsimp [silverFlip] at hbc ⊢
    cases hbn : b.val n with
    | none => rw [hbn] at hbc; cases hbc
    | some d =>
      rw [hbn] at hbc
      have han := hab n d hbn
      rw [han]
      exact hbc
  exact ⟨hmono p q, fun h => by rw [← hinvol p, ← hinvol q]; exact hmono _ _ h⟩

private theorem isSilverDense_silverDiffPair : IsSilverDense SilverDiffPair := by
  intro p
  rcases p.coinf 0 with ⟨m, _, hnone⟩
  let k := m / 2
  refine if heven : m % 2 = 0 then ?_ else ?_
  · have hm : m = 2 * k := by omega
    rw [hm] at hnone
    cases hp1 : p.val (2 * k + 1) with
    | none =>
      let q : SilverCond :=
        { val := fun n =>
            if n = 2 * k then some false
            else if n = 2 * k + 1 then some true
            else p.val n
          coinf := fun n => by
            rcases p.coinf (max n (2 * k + 2)) with ⟨r, hr, hrnone⟩
            have hge1 : n ≤ r := Nat.le_trans (Nat.le_max_left _ _) hr
            have hge2 : 2 * k + 2 ≤ r := Nat.le_trans (Nat.le_max_right _ _) hr
            refine ⟨r, hge1, ?_⟩
            have hne1 : r ≠ 2 * k := by omega
            have hne2 : r ≠ 2 * k + 1 := by omega
            rw [if_neg hne1, if_neg hne2, hrnone] }
      refine ⟨q, ?_, ⟨k, false, true, by decide, ?_, ?_⟩⟩
      · intro n b hnb
        dsimp [q]
        refine if h1 : n = 2 * k then ?_ else ?_
        · subst h1; rw [hnone] at hnb; cases hnb
        · rw [if_neg h1]
          refine if h2 : n = 2 * k + 1 then ?_ else ?_
          · subst h2; rw [hp1] at hnb; cases hnb
          · rw [if_neg h2]; exact hnb
      · dsimp [q]; rw [if_pos rfl]
      · dsimp [q]
        have hne : 2 * k + 1 ≠ 2 * k := by omega
        rw [if_neg hne, if_pos rfl]
    | some b =>
      let q : SilverCond :=
        { val := fun n => if n = 2 * k then some (!b) else p.val n
          coinf := fun n => by
            rcases p.coinf (max n (2 * k + 1)) with ⟨r, hr, hrnone⟩
            have hge1 : n ≤ r := Nat.le_trans (Nat.le_max_left _ _) hr
            have hge2 : 2 * k + 1 ≤ r := Nat.le_trans (Nat.le_max_right _ _) hr
            refine ⟨r, hge1, ?_⟩
            have hne : r ≠ 2 * k := by omega
            rw [if_neg hne, hrnone] }
      refine ⟨q, ?_, ⟨k, !b, b, by cases b <;> decide, ?_, ?_⟩⟩
      · intro n c hnc
        dsimp [q]
        refine if h1 : n = 2 * k then ?_ else ?_
        · subst h1; rw [hnone] at hnc; cases hnc
        · rw [if_neg h1]; exact hnc
      · dsimp [q]; rw [if_pos rfl]
      · dsimp [q]
        have hne : 2 * k + 1 ≠ 2 * k := by omega
        rw [if_neg hne, hp1]
  · have hm : m = 2 * k + 1 := by omega
    rw [hm] at hnone
    cases hp0 : p.val (2 * k) with
    | none =>
      let q : SilverCond :=
        { val := fun n =>
            if n = 2 * k then some false
            else if n = 2 * k + 1 then some true
            else p.val n
          coinf := fun n => by
            rcases p.coinf (max n (2 * k + 2)) with ⟨r, hr, hrnone⟩
            have hge1 : n ≤ r := Nat.le_trans (Nat.le_max_left _ _) hr
            have hge2 : 2 * k + 2 ≤ r := Nat.le_trans (Nat.le_max_right _ _) hr
            refine ⟨r, hge1, ?_⟩
            have hne1 : r ≠ 2 * k := by omega
            have hne2 : r ≠ 2 * k + 1 := by omega
            rw [if_neg hne1, if_neg hne2, hrnone] }
      refine ⟨q, ?_, ⟨k, false, true, by decide, ?_, ?_⟩⟩
      · intro n b hnb
        dsimp [q]
        refine if h1 : n = 2 * k then ?_ else ?_
        · subst h1; rw [hp0] at hnb; cases hnb
        · rw [if_neg h1]
          refine if h2 : n = 2 * k + 1 then ?_ else ?_
          · subst h2; rw [hnone] at hnb; cases hnb
          · rw [if_neg h2]; exact hnb
      · dsimp [q]; rw [if_pos rfl]
      · dsimp [q]
        have hne : 2 * k + 1 ≠ 2 * k := by omega
        rw [if_neg hne, if_pos rfl]
    | some b =>
      let q : SilverCond :=
        { val := fun n => if n = 2 * k + 1 then some (!b) else p.val n
          coinf := fun n => by
            rcases p.coinf (max n (2 * k + 2)) with ⟨r, hr, hrnone⟩
            have hge1 : n ≤ r := Nat.le_trans (Nat.le_max_left _ _) hr
            have hge2 : 2 * k + 2 ≤ r := Nat.le_trans (Nat.le_max_right _ _) hr
            refine ⟨r, hge1, ?_⟩
            have hne : r ≠ 2 * k + 1 := by omega
            rw [if_neg hne, hrnone] }
      refine ⟨q, ?_, ⟨k, b, !b, by cases b <;> decide, ?_, ?_⟩⟩
      · intro n c hnc
        dsimp [q]
        refine if h1 : n = 2 * k + 1 then ?_ else ?_
        · subst h1; rw [hnone] at hnc; cases hnc
        · rw [if_neg h1]; exact hnc
      · dsimp [q]
        have hne : 2 * k ≠ 2 * k + 1 := by omega
        rw [if_neg hne, hp0]
      · dsimp [q]; rw [if_pos rfl]

private theorem silverDiffPair_forcesMismatch (p : SilverCond) (h : SilverDiffPair p) :
    ForcesPairMismatch (silverTree p) := by
  rcases h with ⟨k, b₁, b₂, hne, h1, h2⟩
  refine ⟨k, fun u hu hlen => ?_⟩
  have he1 := hu (2 * k) b₁ (by omega) h1
  have he2 := hu (2 * k + 1) b₂ hlen h2
  rw [he1, he2]
  exact hne

private theorem silverTree_sub_of_le {p q : SilverCond} (h : SilverLe q p) :
    SubTree (silverTree q) (silverTree p) := by
  intro s hs i b hi hpi
  exact hs i b hi (h i b hpi)

private theorem not_dupPadDensePullback_silver : ¬ DupPadDensePullback IsSilverTree := by
  intro hdp
  let p0 : SilverCond := { val := fun _ => none, coinf := fun n => ⟨n, Nat.le_refl n, rfl⟩ }
  let D : BinTree → Prop := fun R => ∃ q, SilverDiffPair q ∧ R = silverTree q
  have hD : IsTreeDense IsSilverTree D := by
    rintro T ⟨p, rfl⟩
    rcases isSilverDense_silverDiffPair p with ⟨q, hqp, hdiff⟩
    exact ⟨silverTree q, ⟨q, rfl⟩, silverTree_sub_of_le hqp, ⟨q, hdiff, rfl⟩⟩
  have hmis : ∀ R, IsSilverTree R → D R → ForcesPairMismatch R := by
    rintro R _ ⟨q, hdiff, rfl⟩
    exact silverDiffPair_forcesMismatch q hdiff
  exact general_obstruction IsSilverTree ⟨silverTree p0, ⟨p0, rfl⟩⟩
    (by rintro _ ⟨p, rfl⟩; exact isPerfect_silverTree p) hdp D hD hmis

/-! ### Part 4: Cohen Forcing Separation -/

private theorem isPerfect_cohenTree (p : List Bool) : IsPerfect (cohenTree p) := by
  intro s hs
  cases hs with
  | inl hsp =>
    exact ⟨p, hsp, Or.inr (isPrefix_append_singleton p false),
      Or.inr (isPrefix_append_singleton p true)⟩
  | inr hps =>
    exact ⟨s, isPrefix_refl s,
      Or.inr (isPrefix_trans hps (isPrefix_append_singleton s false)),
      Or.inr (isPrefix_trans hps (isPrefix_append_singleton s true))⟩

private theorem cohenFlipAux_invol (mask : Nat → Bool) :
    ∀ (i : Nat) (p : List Bool), cohenFlipAux mask i (cohenFlipAux mask i p) = p
  | _, [] => rfl
  | i, b :: bs => by
    change xor (xor b (mask i)) (mask i) :: cohenFlipAux mask (i + 1) (cohenFlipAux mask (i + 1) bs) = b :: bs
    rw [xor_invol, cohenFlipAux_invol mask (i + 1) bs]

private theorem cohenFlipAux_append (mask : Nat → Bool) :
    ∀ (i : Nat) (p u : List Bool),
      cohenFlipAux mask i (p ++ u) = cohenFlipAux mask i p ++ cohenFlipAux mask (i + p.length) u
  | i, [], u => by simp [cohenFlipAux]
  | i, b :: bs, u => by
    change xor b (mask i) :: cohenFlipAux mask (i + 1) (bs ++ u) =
      xor b (mask i) :: (cohenFlipAux mask (i + 1) bs ++ cohenFlipAux mask (i + (bs.length + 1)) u)
    rw [cohenFlipAux_append mask (i + 1) bs u]
    have hidx : i + 1 + bs.length = i + (bs.length + 1) := by omega
    rw [hidx]

private theorem cohenFlip_props (mask : Nat → Bool) (p q : List Bool) :
    cohenFlip mask (cohenFlip mask p) = p ∧
    (CohenLe p q ↔ CohenLe (cohenFlip mask p) (cohenFlip mask q)) := by
  have hinvol : ∀ r, cohenFlip mask (cohenFlip mask r) = r := fun r => cohenFlipAux_invol mask 0 r
  refine ⟨hinvol p, ?_⟩
  have hmono : ∀ a b, CohenLe a b → CohenLe (cohenFlip mask a) (cohenFlip mask b) := by
    rintro a b ⟨u, rfl⟩
    exact ⟨cohenFlipAux mask (0 + b.length) u, cohenFlipAux_append mask 0 b u⟩
  exact ⟨hmono p q, fun h => by rw [← hinvol p, ← hinvol q]; exact hmono _ _ h⟩

private theorem isCohenDense_cohenDiffPair : IsCohenDense CohenDiffPair := by
  intro p
  refine if heven : p.length % 2 = 0 then ?_ else ?_
  · let k := p.length / 2
    have hlen : p.length = 2 * k := by omega
    refine ⟨p ++ [false, true], ⟨[false, true], rfl⟩, ⟨k, ?_, ?_⟩⟩
    · rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega
    · rw [list_getD_append_right (by omega), list_getD_append_right (by omega)]
      have h0 : 2 * k - p.length = 0 := by omega
      have h1 : 2 * k + 1 - p.length = 1 := by omega
      rw [h0, h1]
      decide
  · let k := p.length / 2
    have hlen : p.length = 2 * k + 1 := by omega
    let b := p.getD (2 * k) false
    refine ⟨p ++ [!b], ⟨[!b], rfl⟩, ⟨k, ?_, ?_⟩⟩
    · rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega
    · rw [list_getD_append_left (by omega), list_getD_append_right (by omega)]
      have h0 : 2 * k + 1 - p.length = 0 := by omega
      rw [h0]
      change b ≠ !b
      cases b <;> decide

private theorem cohenDiffPair_forcesMismatch (p : List Bool) (h : CohenDiffPair p) :
    ForcesPairMismatch (cohenTree p) := by
  rcases h with ⟨k, hlen, hne⟩
  refine ⟨k, fun u hu hulen => ?_⟩
  cases hu with
  | inl hup =>
    have h1 := getD_eq_of_isPrefix hup (by omega : 2 * k < u.length)
    have h2 := getD_eq_of_isPrefix hup hulen
    rw [← h1, ← h2]
    exact hne
  | inr hpu =>
    have h1 := getD_eq_of_isPrefix hpu (by omega : 2 * k < p.length)
    have h2 := getD_eq_of_isPrefix hpu hlen
    rw [h1, h2]
    exact hne

private theorem cohenTree_sub_of_le {p q : List Bool} (h : CohenLe q p) :
    SubTree (cohenTree q) (cohenTree p) := by
  intro s hs
  cases hs with
  | inl hsq =>
    rcases h with ⟨u, rfl⟩
    rcases hsq with ⟨v, hv⟩
    refine if hlen : s.length ≤ p.length then ?_ else ?_
    · left
      have hpref_s : ∀ (l₁ l₂ : List Bool), l₁.length ≤ l₂.length →
          IsPrefix l₁ (l₂ ++ u) → IsPrefix l₁ l₂ := by
        intro l₁
        induction l₁ with
        | nil => intro l₂ _ _; exact ⟨l₂, rfl⟩
        | cons a as iha =>
          intro l₂ hl ⟨w, hw⟩
          cases l₂ with
          | nil => cases hl
          | cons c cs =>
            have hca : c = a := List.cons.inj hw |>.1
            have htail : cs ++ u = as ++ w := List.cons.inj hw |>.2
            subst hca
            rcases iha cs (Nat.le_of_succ_le_succ hl) ⟨w, htail⟩ with ⟨r, hr⟩
            exact ⟨r, by rw [hr]; rfl⟩
      exact hpref_s s p hlen ⟨v, hv⟩
    · right
      have hpref_p : ∀ (l₁ l₂ : List Bool), l₁.length ≤ l₂.length →
          IsPrefix l₂ (l₁ ++ u) → IsPrefix l₁ l₂ := by
        intro l₁
        induction l₁ with
        | nil => intro l₂ _ _; exact ⟨l₂, rfl⟩
        | cons a as iha =>
          intro l₂ hl ⟨w, hw⟩
          cases l₂ with
          | nil => cases hl
          | cons c cs =>
            have hca : c = a := (List.cons.inj hw).1.symm
            have htail : as ++ u = cs ++ w := (List.cons.inj hw).2
            subst hca
            rcases iha cs (Nat.le_of_succ_le_succ hl) ⟨w, htail⟩ with ⟨r, hr⟩
            exact ⟨r, by rw [hr]; rfl⟩
      exact hpref_p p s (by omega) ⟨v, hv⟩
  | inr hqs =>
    exact Or.inr (isPrefix_trans h hqs)

private theorem not_dupPadDensePullback_cohen : ¬ DupPadDensePullback IsCohenTree := by
  intro hdp
  let D : BinTree → Prop := fun R => ∃ q, CohenDiffPair q ∧ R = cohenTree q
  have hD : IsTreeDense IsCohenTree D := by
    rintro T ⟨p, rfl⟩
    rcases isCohenDense_cohenDiffPair p with ⟨q, hqp, hdiff⟩
    exact ⟨cohenTree q, ⟨q, rfl⟩, cohenTree_sub_of_le hqp, ⟨q, hdiff, rfl⟩⟩
  have hmis : ∀ R, IsCohenTree R → D R → ForcesPairMismatch R := by
    rintro R _ ⟨q, hdiff, rfl⟩
    exact cohenDiffPair_forcesMismatch q hdiff
  exact general_obstruction IsCohenTree ⟨cohenTree [], ⟨[], rfl⟩⟩
    (by rintro _ ⟨p, rfl⟩; exact isPerfect_cohenTree p) hdp D hD hmis

end OMA.P_mo_486415

theorem OMA.solution : type_of% @OMA.S_mo_486415.main :=
  ⟨OMA.P_mo_486415.general_obstruction,
   ⟨OMA.P_mo_486415.isPerfect_fullTree,
    OMA.P_mo_486415.isPerfect_imageTree,
    OMA.P_mo_486415.sacks_dupPadDensePullback⟩,
   ⟨OMA.P_mo_486415.isPerfect_silverTree,
    OMA.P_mo_486415.silverFlip_props,
    OMA.P_mo_486415.isSilverDense_silverDiffPair,
    OMA.P_mo_486415.silverDiffPair_forcesMismatch,
    OMA.P_mo_486415.not_dupPadDensePullback_silver⟩,
   ⟨OMA.P_mo_486415.isPerfect_cohenTree,
    OMA.P_mo_486415.cohenFlip_props,
    OMA.P_mo_486415.isCohenDense_cohenDiffPair,
    OMA.P_mo_486415.cohenDiffPair_forcesMismatch,
    OMA.P_mo_486415.not_dupPadDensePullback_cohen⟩⟩
