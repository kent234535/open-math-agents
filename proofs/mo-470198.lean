import OMAStatements.S_mo_470198

namespace OMA.P_mo_470198

open OMA.S_mo_470198

private theorem atLeft (u v : List Letter) {i : ℕ} (hi : i < u.length) :
    letterAt (u ++ v) i = letterAt u i := by
  simp [letterAt, List.getElem?_append_left, hi]

private theorem atRight (u v : List Letter) {i : ℕ} (hi : u.length ≤ i) :
    letterAt (u ++ v) i = letterAt v (i-u.length) := by
  simp [letterAt, List.getElem?_append_right, hi]

private theorem atMiddle (a w b : List Letter) {i : ℕ} (hi : i < w.length) :
    letterAt (a ++ w ++ b) (a.length + i) = letterAt w i := by
  rw [atLeft _ _ (by simp; omega), atRight _ _ (by omega)]
  simp

private theorem atRep (d : ℕ) (a : Letter) {i : ℕ} (hi : i < d) :
    letterAt (List.replicate d a) i = a := by
  simp [letterAt, hi]

private theorem atValid (w : List Letter) {i : ℕ} (hi : i < w.length) :
    w[i]? = some (letterAt w i) := by
  simp [letterAt, hi]

private theorem anchorLen (r : ℕ) : (anchor r).length = r+2 := by
  simp [anchor]

private theorem anchorHead (r : ℕ) : letterAt (anchor r) 0 = 2 := by
  simp [anchor, letterAt]

private theorem anchorTail (r : ℕ) : letterAt (anchor r) (r+2-1) = 3 := by
  unfold anchor
  rw [atRight _ _ (by simp)]
  have e : r+2-1-([2] ++ List.replicate r (6 : Letter)).length = 0 := by simp
  rw [e]
  rfl

private def Shift (s : ℕ) (M : Set ℕ) : Set ℕ := {i | ∃ j ∈ M, i = s + j}

private theorem transport {y z : List Letter} {l : ℕ} {T : Finset (List Letter)}
    {M B : Set ℕ} (h : Erases y l T M) (hB : Erases z l T B) (s : ℕ)
    (hlen : s+y.length ≤ z.length)
    (heq : ∀ j < y.length, letterAt z (s+j) = letterAt y j) :
    Erases z l T (B ∪ Shift s M) := by
  induction h with
  | empty => simpa [Shift] using hB
  | @place M hM p t ht hl hb hm ih =>
    have e : B ∪ Shift s (M ∪ Span p l) = (B ∪ Shift s M) ∪ Span (s+p) l := by
      ext i
      simp only [Set.mem_union, Shift, Span, Set.mem_ofPred_eq]
      constructor
      · rintro (h | ⟨j, hj | hj, rfl⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
        · exact Or.inr ⟨by omega, by omega⟩
      · rintro ((h | ⟨j, hj, rfl⟩) | hi)
        · exact Or.inl h
        · exact Or.inr ⟨j, Or.inl hj, rfl⟩
        · exact Or.inr ⟨i-s, Or.inr ⟨by omega, by omega⟩, by omega⟩
    rw [e]
    apply Erases.place ih (s+p) t ht hl (by omega)
    intro i hi hprev
    change s+p ≤ i ∧ i < s+p+l at hi
    have eq : s + (i-s) = i := by omega
    have htarg := heq (i-s) (by omega)
    rw [eq] at htarg
    rw [htarg, show i-(s+p) = (i-s)-p by omega]
    exact hm (i-s) ⟨by omega, by omega⟩ (fun h => hprev (Or.inr ⟨_, h, eq.symm⟩))

private def Full (y : List Letter) (l : ℕ) (T : Finset (List Letter)) : Prop :=
  ∃ M, Erases y l T M ∧ Span 0 y.length ⊆ M

private theorem load {a w b : List Letter} {l : ℕ} {T : Finset (List Letter)}
    {M : Set ℕ} (h : Erases (a ++ w ++ b) l T M) (hw : Full w l T) :
    ∃ N, Erases (a ++ w ++ b) l T N ∧ M ⊆ N ∧ Span a.length w.length ⊆ N := by
  obtain ⟨P, hp, hc⟩ := hw
  refine ⟨_, transport hp h a.length (by simp) (fun _ hi => atMiddle _ _ _ hi),
    fun _ hi => Or.inl hi, ?_⟩
  intro i hi
  change a.length ≤ i ∧ i < a.length+w.length at hi
  exact Or.inr ⟨i-a.length, hc ⟨by omega, by omega⟩, by omega⟩

private theorem fullAppend {u v : List Letter} {l : ℕ} {T : Finset (List Letter)}
    (hu : Full u l T) (hv : Full v l T) : Full (u ++ v) l T := by
  have h₀ : Erases ([] ++ u ++ v) l T ∅ := Erases.empty
  obtain ⟨M, hm, _, hgu⟩ := load h₀ hu
  simp only [List.nil_append, List.length_nil] at hm hgu
  have h₁ : Erases (u ++ v ++ []) l T M := by simpa using hm
  obtain ⟨N, hn, hmn, hgv⟩ := load h₁ hv
  simp only [List.append_nil] at hn
  refine ⟨N, hn, ?_⟩
  intro i hi
  change 0 ≤ i ∧ i < 0+(u++v).length at hi
  simp only [List.length_append] at hi
  by_cases h : i < u.length
  · exact hmn (hgu ⟨by omega, by omega⟩)
  · exact hgv ⟨by omega, by omega⟩

private theorem fullEmpty (l : ℕ) (T : Finset (List Letter)) : Full [] l T := by
  exact ⟨∅, Erases.empty, fun i hi => by have := hi.2; simp at this⟩

private theorem placeFull {y t : List Letter} {T : Finset (List Letter)} {M : Set ℕ}
    {s l : ℕ} (h : Erases y l T M) (ht : t ∈ T) (hl : t.length = l)
    (hb : s+l ≤ y.length) (he : ∀ j < l, letterAt y (s+j) = letterAt t j) :
    Erases y l T (M ∪ Span s l) := by
  apply Erases.place h s t ht hl hb
  intro i hi _
  change s ≤ i ∧ i < s+l at hi
  have e := he (i-s) (by omega)
  simpa [show s+(i-s)=i by omega] using e

private theorem fillRight {y t : List Letter} {l s : ℕ} {T : Finset (List Letter)}
    {M : Set ℕ} (hM : Erases y l T M) (ht : t ∈ T) (hl : t.length = l)
    (hpos : 0 < l) (hc : Span s l ⊆ M) (d : ℕ) (hb : s+l+d ≤ y.length)
    (he : ∀ j < d, letterAt y (s+l+j) = letterAt t (l-1)) :
    ∃ N, Erases y l T N ∧ M ⊆ N ∧ Span s (l+d) ⊆ N := by
  induction d with
  | zero => exact ⟨M, hM, fun _ h => h, by simpa using hc⟩
  | succ d ih =>
    obtain ⟨P, hp, hmp, hc'⟩ := ih (by omega) (fun j hj => he j (by omega))
    let p := s+d+1
    have step : Erases y l T (P ∪ Span p l) := by
      apply Erases.place hp p t ht hl (by dsimp [p]; omega)
      intro i hi hn
      change p ≤ i ∧ i < p+l at hi
      have e₀ : ¬ i < s+(l+d) := fun h => hn (hc' ⟨by dsimp [p] at hi; omega, h⟩)
      have eq : i = s+l+d := by dsimp [p] at hi; omega
      rw [eq, he d (by omega), show s+l+d-p = l-1 by dsimp [p]; omega]
    refine ⟨_, step, fun _ hi => Or.inl (hmp hi), ?_⟩
    intro i hi
    change s ≤ i ∧ i < s+(l+(d+1)) at hi
    by_cases hs : i < s+(l+d)
    · exact Or.inl (hc' ⟨hi.1, hs⟩)
    · exact Or.inr ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩

private theorem fillLeft {y t : List Letter} {l s : ℕ} {T : Finset (List Letter)}
    {M : Set ℕ} (hM : Erases y l T M) (ht : t ∈ T) (hl : t.length = l)
    (hpos : 0 < l) (hc : Span s l ⊆ M) (d : ℕ) (hd : d ≤ s) (hb : s+l ≤ y.length)
    (he : ∀ j < d, letterAt y (s-1-j) = letterAt t 0) :
    ∃ N, Erases y l T N ∧ M ⊆ N ∧ Span (s-d) (l+d) ⊆ N := by
  induction d with
  | zero => exact ⟨M, hM, fun _ h => h, by simpa using hc⟩
  | succ d ih =>
    obtain ⟨P, hp, hmp, hc'⟩ := ih (by omega) (fun j hj => he j (by omega))
    let p := s-1-d
    have step : Erases y l T (P ∪ Span p l) := by
      apply Erases.place hp p t ht hl (by dsimp [p]; omega)
      intro i hi hn
      change p ≤ i ∧ i < p+l at hi
      have e₀ : ¬ s-d ≤ i := fun h => hn (hc' ⟨h, by dsimp [p] at hi; omega⟩)
      have eq : i = p := by dsimp [p] at hi ⊢; omega
      rw [eq, Nat.sub_self]
      exact he d (by omega)
    refine ⟨_, step, fun _ hi => Or.inl (hmp hi), ?_⟩
    intro i hi
    change s-(d+1) ≤ i ∧ i < (s-(d+1))+(l+(d+1)) at hi
    by_cases hs : s-d ≤ i
    · exact Or.inl (hc' ⟨hs, by omega⟩)
    · exact Or.inr ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩

private theorem seed {r : ℕ} {a b : List Letter} {T : Finset (List Letter)}
    (ht : anchor r ∈ T) :
    Erases (a ++ anchor r ++ b) (r+2) T (∅ ∪ Span a.length (r+2)) := by
  apply placeFull Erases.empty ht (anchorLen r)
  · simp [anchorLen]
  · intro j hj
    exact atMiddle a (anchor r) b (by simpa [anchorLen] using hj)

private theorem fullRight {r : ℕ} {T : Finset (List Letter)} {t : List Letter}
    (ha : anchor r ∈ T) (ht : t ∈ T) (hl : t.length = r+2)
    (c : Letter) (he : letterAt t (r+2-1) = c) :
    Full (anchor r ++ List.replicate (r+2) c) (r+2) T := by
  have hz : Erases (anchor r ++ List.replicate (r+2) c) (r+2) T (∅ ∪ Span 0 (r+2)) := by
    simpa using seed (a := []) (b := List.replicate (r+2) c) ha
  obtain ⟨N, hn, _, hN⟩ := fillRight hz ht hl (by omega)
    (fun _ hi => Or.inr hi) (r+2) (by simp [anchorLen]) (by
      intro j hj
      rw [atRight _ _ (by simp [anchorLen]), anchorLen, atRep _ _ (by omega), he])
  exact ⟨N, hn, by simpa [anchorLen] using hN⟩

private theorem fullLeft {r : ℕ} {T : Finset (List Letter)} {t : List Letter}
    (ha : anchor r ∈ T) (ht : t ∈ T) (hl : t.length = r+2)
    (c : Letter) (he : letterAt t 0 = c) :
    Full (List.replicate (r+2) c ++ anchor r) (r+2) T := by
  have hz : Erases (List.replicate (r+2) c ++ anchor r) (r+2) T
      (∅ ∪ Span (r+2) (r+2)) := by
    simpa using seed (a := List.replicate (r+2) c) (b := []) ha
  obtain ⟨N, hn, _, hN⟩ := fillLeft hz ht hl (by omega)
    (fun _ hi => Or.inr hi) (r+2) (by omega) (by simp [anchorLen]) (by
      intro j hj
      rw [atLeft _ _ (by simp; omega), atRep _ _ (by omega), he])
  exact ⟨N, hn, by simpa [anchorLen] using hN⟩

private theorem fullCell {r : ℕ} {T : Finset (List Letter)} {t : List Letter}
    (ha : anchor r ∈ T) (ht : t ∈ T) (hl : t.length = r+2)
    (w : List Bit) (hw : Occurs (encode w) t) : Full (cell r w) (r+2) T := by
  let a := anchor r ++ List.replicate (r+2) 3
  let v := encode w
  let b := List.replicate (r+2) 2 ++ anchor r
  change Full (anchor r ++ List.replicate (r+2) 3 ++ encode w ++
    List.replicate (r+2) 2 ++ anchor r) (r+2) T
  have eq : cell r w = a ++ v ++ b := by simp [cell, a, v, b, List.append_assoc]
  change Full (cell r w) (r+2) T
  rw [eq]
  have ha' : Full a (r+2) T := by
    simpa using fullRight ha ha (anchorLen r) 3 (anchorTail r)
  have hb' : Full b (r+2) T := fullLeft ha ha (anchorLen r) 2 (anchorHead r)
  have h₀ : Erases ([] ++ a ++ (v ++ b)) (r+2) T ∅ := Erases.empty
  obtain ⟨M, hm, _, hma⟩ := load h₀ ha'
  simp only [List.nil_append, List.length_nil, ← List.append_assoc] at hm hma
  have h₁ : Erases ((a ++ v) ++ b ++ []) (r+2) T M := by simpa using hm
  obtain ⟨P, hp, hmp, hpb⟩ := load h₁ hb'
  simp only [List.append_nil, List.length_append] at hp hpb
  obtain ⟨o, ho, he⟩ := hw
  change o + v.length ≤ t.length at ho
  change ∀ j < v.length, t[o+j]? = v[j]? at he
  have al : a.length = (r+2)+(r+2) := by simp [a, anchorLen]
  have bl : b.length = (r+2)+(r+2) := by simp [b, anchorLen]
  let s := a.length-o
  have step : Erases (a ++ v ++ b) (r+2) T (P ∪ Span s (r+2)) := by
    apply Erases.place hp s t ht hl (by simp only [List.length_append]; dsimp [s]; omega)
    intro i hi hn
    change s ≤ i ∧ i < s+(r+2) at hi
    have hlow : a.length ≤ i := by
      by_contra! h
      exact hn (hmp (hma ⟨by omega, by omega⟩))
    have hhigh : i < a.length+v.length := by
      by_contra! h
      exact hn (hpb ⟨h, by dsimp [s] at hi; omega⟩)
    have he' := congrArg (fun q : Option Letter => q.getD 7) (he (i-a.length) (by omega))
    change letterAt t (o+(i-a.length)) = letterAt v (i-a.length) at he'
    have hmid := atMiddle a v b (i := i-a.length) (by omega)
    rw [show a.length+(i-a.length)=i by omega] at hmid
    rw [hmid, ← he', show o+(i-a.length)=i-s by dsimp [s]; omega]
  refine ⟨_, step, ?_⟩
  intro i hi
  change 0 ≤ i ∧ i < 0+(a++v++b).length at hi
  simp only [List.length_append] at hi
  by_cases ha₀ : i < a.length
  · exact Or.inl (hmp (hma ⟨by omega, by omega⟩))
  by_cases hb₀ : a.length+v.length ≤ i
  · exact Or.inl (hpb ⟨hb₀, by omega⟩)
  exact Or.inr ⟨by dsimp [s]; omega, by dsimp [s]; omega⟩

private theorem fullCells {r : ℕ} {T : Finset (List Letter)} {t : List Letter}
    (ha : anchor r ∈ T) (ht : t ∈ T) (hl : t.length = r+2)
    (words : List (List Bit)) (hw : ∀ w ∈ words, Occurs (encode w) t) :
    Full (words.flatMap (cell r)) (r+2) T := by
  induction words with
  | nil => exact fullEmpty _ _
  | cons w ws ih =>
    apply fullAppend (fullCell ha ht hl w (hw w (by simp)))
    exact ih (fun u hu => hw u (by simp [hu]))

private theorem forward {words : List (List Bit)} {r : ℕ} (h : HasSuperstring words r) :
    Transforms (List.replicate (target words r).length 7) (target words r) (r+2) 2 := by
  obtain ⟨v, hv, hw⟩ := h
  let t : List Letter := [4] ++ encode v ++ List.replicate (r-v.length) 0 ++ [5]
  let T : Finset (List Letter) := {anchor r, t}
  have ht : t ∈ T := by simp [T]
  have ha : anchor r ∈ T := by simp [T]
  have hl : t.length = r+2 := by simp [t, encode]; omega
  have hhead : letterAt t 0 = 4 := by simp [t, letterAt]
  have htail : letterAt t (r+2-1) = 5 := by
    let u := [4] ++ encode v ++ List.replicate (r-v.length) (0 : Letter)
    have hh : u.length = r+1 := by simp [u, encode]; omega
    change letterAt (u ++ [5]) (r+2-1) = 5
    rw [atRight u [5] (by omega), hh, show r+2-1-(r+1)=0 by omega]
    rfl
  have hword : ∀ w ∈ ([] :: words), Occurs (encode w) t := by
    intro w hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨0, by simp [encode], by simp [encode]⟩
    obtain ⟨o, hbound, hmatch⟩ := hw w hmem
    refine ⟨1+o, by simp [encode, hl]; omega, ?_⟩
    intro j hj
    have hj' : j < w.length := by simpa [encode] using hj
    have hk : o+j < (encode v).length := by simp [encode]; omega
    have h' := atMiddle [4] (encode v) (List.replicate (r-v.length) 0 ++ [5]) hk
    have ht' : t = [4] ++ encode v ++ (List.replicate (r-v.length) 0 ++ [5]) := by
      simp [t, List.append_assoc]
    rw [show 1+o+j = [ (4 : Letter) ].length+(o+j) by simp; omega, ht']
    rw [atValid _ (by simp [encode]; omega), h', ← atValid _ hk]
    simp [encode, List.getElem?_map, hmatch j hj']
  have hfull : Full (target words r) (r+2) T :=
    fullAppend (fullAppend (fullLeft ha ht hl 4 hhead) (fullCells ha ht hl _ hword))
      (by simpa using fullRight ha ht hl 5 htail)
  obtain ⟨M, hm, hc⟩ := hfull
  refine ⟨by simp, T, M, ?_, hm, fun i hi _ => hc ⟨by omega, by omega⟩⟩
  by_cases h : anchor r = t <;> simp [T, h, Finset.card_insert_of_notMem]

private theorem lastHit {y : List Letter} {l : ℕ} {T : Finset (List Letter)}
    {M : Set ℕ} (hM : Erases y l T M) (p d : ℕ)
    (hc : ∃ i ∈ Span p d, i ∈ M) :
    ∃ s t, t ∈ T ∧ t.length = l ∧ (∃ i, i ∈ Span p d ∧ i ∈ Span s l) ∧
      ∀ i ∈ Span p d, i ∈ Span s l → letterAt y i = letterAt t (i-s) := by
  induction hM with
  | empty => simp at hc
  | @place M _ s t ht hl _ he ih =>
    by_cases h : ∃ i ∈ Span p d, i ∈ M
    · exact ih h
    obtain ⟨i, hi, him | his⟩ := hc
    · exact (h ⟨i, hi, him⟩).elim
    exact ⟨s, t, ht, hl, ⟨i, hi, his⟩, fun j hj hjs => he j hjs (fun hjm => h ⟨j, hj, hjm⟩)⟩

private def Blocks (w y : List Letter) : Prop := ∃ a b, y = a ++ w ++ b

private theorem block_trans {u v w : List Letter} (h : Blocks u v) (g : Blocks v w) :
    Blocks u w := by
  obtain ⟨a,b,rfl⟩ := g
  obtain ⟨c,d,rfl⟩ := h
  exact ⟨a++c, d++b, by simp [List.append_assoc]⟩

private theorem flat_block (r : ℕ) {ws : List (List Bit)} {w : List Bit} (hw : w ∈ ws) :
    Blocks (cell r w) (ws.flatMap (cell r)) := by
  induction ws with
  | nil => simp at hw
  | cons v vs ih =>
    rcases List.mem_cons.mp hw with rfl | h
    · exact ⟨[], _, rfl⟩
    · obtain ⟨a,b,e⟩ := ih h
      exact ⟨cell r v ++ a, b, by simp [e, List.append_assoc]⟩

private theorem cell_block (r : ℕ) (ws : List (List Bit)) {w : List Bit}
    (h : w ∈ [] :: ws) : Blocks (cell r w) (target ws r) :=
  block_trans (flat_block r h) ⟨_, _, rfl⟩

private def Ends (l : ℕ) (T : Finset (List Letter)) : Finset Letter :=
  T.biUnion fun t => {letterAt t 0, letterAt t (l-1)}

private theorem guard_end {y : List Letter} {l : ℕ} {T : Finset (List Letter)}
    {M : Set ℕ} (hM : Erases y l T M)
    (hc : ∀ i < y.length, letterAt y i ≠ 7 → i ∈ M)
    (c : Letter) (hne : c ≠ 7) (hl : 0 < l)
    (hb : Blocks (List.replicate l c) y) : c ∈ Ends l T := by
  obtain ⟨a,b,rfl⟩ := hb
  let p := a.length
  have hh : ∀ i ∈ Span p l, letterAt (a ++ List.replicate l c ++ b) i = c := by
    intro i hi
    change p ≤ i ∧ i < p+l at hi
    have e := atMiddle a (List.replicate l c) b (i := i-p) (by simp; omega)
    rw [show a.length+(i-p)=i by dsimp [p] at *; omega, atRep _ _ (by omega)] at e
    exact e
  obtain ⟨s,t,ht,_,⟨i,hi,his⟩,he⟩ := lastHit hM p l
    ⟨p, ⟨by omega, by omega⟩, hc p (by simp [p]; omega)
      (by rw [hh p ⟨by omega, by omega⟩]; exact hne)⟩
  change p ≤ i ∧ i < p+l at hi
  change s ≤ i ∧ i < s+l at his
  apply Finset.mem_biUnion.mpr
  refine ⟨t,ht,?_⟩
  by_cases h : p ≤ s
  · have e := he s ⟨h, by omega⟩ ⟨by omega, by omega⟩
    rw [hh s ⟨h, by omega⟩, Nat.sub_self] at e
    simp [e]
  · have e := he (s+l-1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    rw [hh (s+l-1) ⟨by omega, by omega⟩, show s+l-1-s=l-1 by omega] at e
    simp [e]

private def Guards : Finset Letter := {2,3,4,5}

private theorem allEnds {y : List Letter} {l : ℕ} {T : Finset (List Letter)}
    {M : Set ℕ} (hM : Erases y l T M) (hk : T.card ≤ 2)
    (hc : ∀ i < y.length, letterAt y i ≠ 7 → i ∈ M) (hl : 0 < l)
    (hb : ∀ c ∈ Guards, Blocks (List.replicate l c) y) : Ends l T = Guards := by
  have hs : Guards ⊆ Ends l T := fun c h => guard_end hM hc c
    (by intro e; subst c; simp [Guards] at h) hl (hb c h)
  have hcard : (Ends l T).card ≤ 4 := by
    calc
      _ ≤ ∑ t ∈ T, ({letterAt t 0, letterAt t (l-1)} : Finset Letter).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ T, 2 := Finset.sum_le_sum fun t _ => by
        by_cases h : letterAt t 0 = letterAt t (l-1) <;>
          simp [h, Finset.card_insert_of_notMem]
      _ ≤ 4 := by simp; omega
  exact (Finset.eq_of_subset_of_card_le hs (by
    have h : Guards.card = 4 := by decide
    omega)).symm

private theorem inside {y w : List Letter} {l : ℕ} {T : Finset (List Letter)}
    {M : Set ℕ} (hM : Erases y l T M)
    (hc : ∀ i < y.length, letterAt y i ≠ 7 → i ∈ M)
    (hb : Blocks w y) (hw : 0 < w.length)
    (hchars : ∀ j < w.length, letterAt w j ≠ 7 ∧ letterAt w j ∉ Ends l T) :
    ∃ t ∈ T, t.length = l ∧ ∃ o, o+w.length ≤ l-2 ∧
      ∀ j < w.length, letterAt t (1+o+j) = letterAt w j := by
  obtain ⟨a,b,rfl⟩ := hb
  let p := a.length
  have hh : ∀ i ∈ Span p w.length, letterAt (a++w++b) i = letterAt w (i-p) := by
    intro i hi
    change p ≤ i ∧ i < p+w.length at hi
    have e := atMiddle a w b (i := i-p) (by omega)
    rwa [show a.length+(i-p)=i by dsimp [p] at *; omega] at e
  obtain ⟨s,t,ht,hl,⟨i,hi,his⟩,he⟩ := lastHit hM p w.length
    ⟨p, ⟨by omega, by omega⟩, hc p (by simp [p]; omega) (by
      rw [hh p ⟨by omega, by omega⟩, Nat.sub_self]
      exact (hchars 0 hw).1)⟩
  change p ≤ i ∧ i < p+w.length at hi
  change s ≤ i ∧ i < s+l at his
  have hp : s < p := by
    by_contra! h
    have hs : s ∈ Span p w.length := ⟨h, by omega⟩
    have e := he s hs ⟨by omega, by omega⟩
    rw [hh s hs, Nat.sub_self] at e
    exact (hchars (s-p) (by omega)).2 (Finset.mem_biUnion.mpr ⟨t,ht,by simp [e]⟩)
  have hq : p+w.length ≤ s+l-1 := by
    by_contra! h
    have hq : s+l-1 ∈ Span p w.length := ⟨by omega, h⟩
    have e := he (s+l-1) hq ⟨by omega, by omega⟩
    rw [hh (s+l-1) hq, show s+l-1-s=l-1 by omega] at e
    exact (hchars (s+l-1-p) (by omega)).2 (Finset.mem_biUnion.mpr ⟨t,ht,by simp [e]⟩)
  refine ⟨t,ht,hl,p-s-1,by omega,?_⟩
  intro j hj
  have hm : p+j ∈ Span p w.length := ⟨by omega, by omega⟩
  have e := he (p+j) hm ⟨by omega, by omega⟩
  rw [hh (p+j) hm, show p+j-p=j by omega, show p+j-s=1+(p-s-1)+j by omega] at e
  exact e.symm

private theorem encodeAt (w : List Bit) {i : ℕ} (h : i < w.length) :
    (letterAt (encode w) i).val = (w[i]'h).val := by
  simp [letterAt, encode, h]

private theorem backward {words : List (List Bit)} {r : ℕ} (hr : 0 < r)
    (h : Transforms (List.replicate (target words r).length 7) (target words r) (r+2) 2) :
    HasSuperstring words r := by
  obtain ⟨_,T,M,hk,hm,hc⟩ := h
  let y := target words r
  change Erases y (r+2) T M at hm
  have hc' : ∀ i < y.length, letterAt y i ≠ 7 → i ∈ M := by
    intro i hi hn
    exact hc i hi (by rw [atRep _ _ hi]; exact Ne.symm hn)
  have eb : Blocks (cell r []) y := cell_block r words (by simp)
  have guards : ∀ c ∈ Guards, Blocks (List.replicate (r+2) c) y := by
    intro c hc
    simp only [Guards, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact block_trans ⟨anchor r ++ List.replicate (r+2) 3, anchor r, by simp [cell, encode]⟩ eb
    · exact block_trans ⟨anchor r, List.replicate (r+2) 2 ++ anchor r,
        by simp [cell, encode, List.append_assoc]⟩ eb
    · exact ⟨[], anchor r ++ ([] :: words).flatMap (cell r) ++
        (anchor r ++ List.replicate (r+2) 5), by simp [y, target, List.append_assoc]⟩
    · exact ⟨(List.replicate (r+2) 4 ++ anchor r) ++
        ([] :: words).flatMap (cell r) ++ anchor r, [], by simp [y, target, List.append_assoc]⟩
  have hend := allEnds hm hk hc' (by omega) guards
  have hanchor : Blocks (anchor r) y :=
    ⟨List.replicate (r+2) 4, ([] :: words).flatMap (cell r) ++
      (anchor r ++ List.replicate (r+2) 5), by simp [y, target, List.append_assoc]⟩
  have hmarker : Blocks (List.replicate r 6) y :=
    block_trans ⟨[2],[3],rfl⟩ hanchor
  obtain ⟨f,hf,hfl,o,ho,hfmatch⟩ := inside hm hc' hmarker (by simpa using hr) (by
    intro j hj
    rw [atRep _ _ (by simpa using hj), hend]
    decide)
  simp only [List.length_replicate, Nat.add_sub_cancel] at ho hfmatch
  have eo : o = 0 := by omega
  have hf' : ∀ j < r, letterAt f (1+j) = 6 := by
    intro j hj
    simpa [eo, atRep _ _ hj] using hfmatch j hj
  have wordInside : ∀ w ∈ words, 0 < w.length →
      ∃ t ∈ T, t ≠ f ∧ ∃ o, o+w.length ≤ r ∧
        ∀ j (hj : j < w.length), (letterAt t (1+o+j)).val = (w[j]'hj).val := by
    intro w hmem hpos
    have hb : Blocks (encode w) y := block_trans
      ⟨anchor r ++ List.replicate (r+2) 3, List.replicate (r+2) 2 ++ anchor r,
        by simp [cell, List.append_assoc]⟩
      (cell_block r words (w := w) (by simp [hmem]))
    obtain ⟨t,ht,_,p,hp,he⟩ := inside hm hc' hb (by simpa [encode] using hpos) (by
      intro j hj
      have hj' : j < w.length := by simpa [encode] using hj
      have hj₂ := (w[j]'hj').isLt
      have hv := encodeAt w hj'
      rw [hend]
      simp only [Guards, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro e
        rw [e] at hv
        omega
      · rintro (e | e | e | e) <;> rw [e] at hv <;> omega)
    have hp' : p+w.length ≤ r := by simpa [encode] using hp
    have hval : ∀ j (hj : j < w.length),
        (letterAt t (1+p+j)).val = (w[j]'hj).val := by
      intro j hj
      rw [he j (by simpa [encode] using hj), encodeAt w hj]
    refine ⟨t,ht,?_,p,hp',hval⟩
    intro e
    subst t
    have ev := hval 0 hpos
    rw [Nat.add_zero, hf' p (by omega)] at ev
    have hv := (w[0]'hpos).isLt
    omega
  by_cases hex : ∃ t ∈ T, t ≠ f
  · obtain ⟨t,ht,hne⟩ := hex
    let v : List Bit := List.ofFn fun i : Fin r =>
      ⟨(letterAt t (1+i.val)).val % 2, Nat.mod_lt _ (by decide)⟩
    have hv : v.length = r := by simp [v]
    refine ⟨v,by omega,?_⟩
    intro w hw
    by_cases h₀ : w = []
    · subst w
      exact ⟨0,by simp,by simp⟩
    have hpos : 0 < w.length := List.length_pos_iff.mpr h₀
    obtain ⟨u,hu,huf,p,hp,he⟩ := wordInside w hw hpos
    have eut : u = t := by
      by_contra hne'
      have hs : ({u,t,f} : Finset (List Letter)) ⊆ T := by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl <;> assumption
      have hcard := Finset.card_le_card hs
      simp [Finset.card_insert_of_notMem, hne, hne', huf] at hcard
      omega
    subst u
    refine ⟨p,by omega,?_⟩
    intro j hj
    have hidx : p+j < v.length := by omega
    rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hj]
    congr 1
    apply Fin.ext
    simp only [v, List.getElem_ofFn, Fin.val_mk]
    rw [show 1+(p+j)=1+p+j by omega, he j hj, Nat.mod_eq_of_lt (w[j]'hj).isLt]
  · refine ⟨[], by simp, ?_⟩
    intro w hw
    have hz : w = [] := by
      by_contra hn
      obtain ⟨t,ht,hnf,_⟩ := wordInside w hw (List.length_pos_iff.mpr hn)
      exact hex ⟨t,ht,hnf⟩
    subst w
    exact ⟨0, by simp, by simp⟩

private theorem cellsLen (r : ℕ) (ws : List (List Bit)) :
    (ws.flatMap (cell r)).length = ws.length * (4*(r+2)) + (ws.map List.length).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp [cell, anchorLen, encode, ih, Nat.succ_mul]
    omega

end OMA.P_mo_470198

open OMA.S_mo_470198 OMA.P_mo_470198

theorem OMA.solution : type_of% @OMA.S_mo_470198.main := by
  intro ws r hr
  refine ⟨⟨forward, backward hr⟩, ?_⟩
  unfold target
  simp only [List.length_append, List.length_replicate, anchorLen, cellsLen,
    List.length_cons, List.map_cons, List.sum_cons, List.length_nil]
  rw [show ws.length + 2 = (ws.length+1)+1 by omega]
  simp only [Nat.add_mul, Nat.one_mul]
  omega
