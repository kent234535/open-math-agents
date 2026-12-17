import OMAStatements.S_mo_167498

namespace OMA.S_mo_167498

/-!
# Proof of mo-167498: Global Artin Reciprocity Law from Local Class Field Theory

First-principles proof structured into 5 sections matching the 5 parts of `OMA.S_mo_167498.main`:
1. Restricted product (`Idele`) and global Artin homomorphism existence/uniqueness via nodup support lists.
2. Profinite inverse-limit density equivalence with local-image generation.
3. Local-twist obstruction showing local Artin data cannot force global reciprocity.
4. Polynomial irreducible factorization and the global product formula over any field `k`.
5. Constant-field profinite embedding `Z -> Z_hat`: homomorphism, injectivity, density, non-surjectivity.
-/

/-! ## Section 1: List and CommGroup Helpers -/

private lemma listProd_append {G : Type} [CommGroup G] (l₁ l₂ : List G) :
    listProd (l₁ ++ l₂) = listProd l₁ * listProd l₂ := by
  induction l₁ with
  | nil => simp [listProd]
  | cons a l₁ ih =>
    simp only [List.cons_append, listProd, ih, mul_assoc]

private lemma listProd_map_mul {α G : Type} [CommGroup G] (l : List α) (f g : α → G) :
    listProd (l.map (fun a => f a * g a)) = listProd (l.map f) * listProd (l.map g) := by
  induction l with
  | nil => simp [listProd]
  | cons a l ih =>
    simp only [List.map_cons, listProd, ih]
    rw [mul_assoc, ← mul_assoc (g a), mul_comm (g a) (listProd (l.map f)),
        mul_assoc (listProd (l.map f)), ← mul_assoc]

private lemma grp_one_inv {G : Type} [CommGroup G] : (1 : G)⁻¹ = 1 := by
  calc
    (1 : G)⁻¹ = (1 : G)⁻¹ * 1 := (mul_one _).symm
    _ = 1 := inv_mul_cancel 1

private lemma listProd_map_inv {α G : Type} [CommGroup G] (l : List α) (f : α → G) :
    listProd (l.map (fun a => (f a)⁻¹)) = (listProd (l.map f))⁻¹ := by
  induction l with
  | nil => simp [listProd, grp_one_inv]
  | cons a l ih =>
    simp only [List.map_cons, listProd, ih]
    rw [mul_inv_rev, mul_comm]

private lemma listProd_map_one {α G : Type} [CommGroup G] (l : List α) :
    listProd (l.map (fun _ => (1 : G))) = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [listProd, ih]

private lemma listProd_map_congr {α G : Type} [CommGroup G] {l : List α} {f g : α → G}
    (h : ∀ a ∈ l, f a = g a) : listProd (l.map f) = listProd (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, listProd]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private lemma listProd_map_hom {α G H : Type} [CommGroup G] [CommGroup H]
    {φ : G → H} (hφ : IsGroupHom φ) (l : List α) (f : α → G) :
    φ (listProd (l.map f)) = listProd (l.map (fun a => φ (f a))) := by
  induction l with
  | nil => exact hφ.1
  | cons a l ih =>
    simp only [List.map_cons, listProd]
    rw [hφ.2, ih]

private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then dedupList l else a :: dedupList l

private lemma mem_dedupList {α : Type} [DecidableEq α] {l : List α} {a : α} :
    a ∈ dedupList l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons b l ih =>
    simp only [dedupList]
    by_cases h : b ∈ l
    · rw [if_pos h, ih]
      constructor
      · intro ha; exact List.mem_cons_of_mem b ha
      · intro ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact h
        · exact ha'
    · rw [if_neg h]
      simp [ih]

private lemma nodup_dedupList {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).Nodup := by
  induction l with
  | nil => simp [dedupList]
  | cons b l ih =>
    simp only [dedupList]
    by_cases h : b ∈ l
    · rw [if_pos h]; exact ih
    · rw [if_neg h]
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hb
      exact h (mem_dedupList.mp hb)

private lemma split_mem_nodup {α : Type} {l : List α} {a : α} (hnd : l.Nodup) (ha : a ∈ l) :
    ∃ l₁ l₂ : List α, l = l₁ ++ a :: l₂ ∧ (l₁ ++ l₂).Nodup ∧ a ∉ l₁ ++ l₂ := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.nodup_cons.mp hnd with ⟨hbl, hndl⟩
    rcases List.mem_cons.mp ha with rfl | hal
    · exact ⟨[], l, rfl, hndl, hbl⟩
    · rcases ih hndl hal with ⟨l₁, l₂, rfl, hnd12, ha12⟩
      refine ⟨b :: l₁, l₂, rfl, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, hnd12⟩
        intro hb
        apply hbl
        rcases List.mem_append.mp hb with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem a h2)
      · intro ha'
        rcases List.mem_cons.mp ha' with hba | ha''
        · subst hba; exact hbl hal
        · exact ha12 ha''

private lemma listProd_map_subset_eq {α G : Type} [CommGroup G] (f : α → G)
    {S₁ S₂ : List α} (hnd1 : S₁.Nodup) (hnd2 : S₂.Nodup)
    (hsub : ∀ v ∈ S₁, v ∈ S₂) (hrest : ∀ v ∈ S₂, v ∉ S₁ → f v = 1) :
    listProd (S₁.map f) = listProd (S₂.map f) := by
  induction S₂ generalizing S₁ with
  | nil =>
    cases S₁ with
    | nil => rfl
    | cons a l =>
      exfalso
      have := hsub a (by simp)
      simp at this
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd2 with ⟨hat, hndt⟩
    by_cases ha : a ∈ S₁
    · rcases split_mem_nodup hnd1 ha with ⟨l₁, l₂, rfl, hnd12, ha12⟩
      have hsub' : ∀ v ∈ l₁ ++ l₂, v ∈ t := by
        intro v hv
        have hvS : v ∈ l₁ ++ a :: l₂ := by
          rcases List.mem_append.mp hv with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem a h2)
        rcases List.mem_cons.mp (hsub v hvS) with rfl | hvt
        · exact False.elim (ha12 hv)
        · exact hvt
      have hrest' : ∀ v ∈ t, v ∉ l₁ ++ l₂ → f v = 1 := by
        intro v hvt hvnot
        apply hrest v (List.mem_cons_of_mem a hvt)
        intro hvS
        rcases List.mem_append.mp hvS with h1 | h2
        · exact hvnot (List.mem_append_left _ h1)
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact hat hvt
          · exact hvnot (List.mem_append_right _ h2')
      have hrec := ih hnd12 hndt hsub' hrest'
      simp only [List.map_append, List.map_cons, listProd_append, listProd] at hrec ⊢
      rw [← mul_assoc, mul_comm (listProd (l₁.map f)) (f a), mul_assoc, ← hrec]
    · have hfa : f a = 1 := hrest a (by simp) ha
      have hsub' : ∀ v ∈ S₁, v ∈ t := by
        intro v hv
        rcases List.mem_cons.mp (hsub v hv) with rfl | hvt
        · exact False.elim (ha hv)
        · exact hvt
      have hrest' : ∀ v ∈ t, v ∉ S₁ → f v = 1 :=
        fun v hvt hvnot => hrest v (List.mem_cons_of_mem a hvt) hvnot
      simp only [List.map_cons, listProd, hfa, one_mul]
      exact ih hnd1 hndt hsub' hrest'

private lemma listProd_map_nodup_eq_of_support {α G : Type} [DecidableEq α] [CommGroup G]
    (f : α → G) {S₁ S₂ : List α} (hnd1 : S₁.Nodup) (hnd2 : S₂.Nodup)
    (h1 : ∀ v, v ∉ S₁ → f v = 1) (h2 : ∀ v, v ∉ S₂ → f v = 1) :
    listProd (S₁.map f) = listProd (S₂.map f) := by
  let S := dedupList (S₁ ++ S₂)
  have hndS : S.Nodup := nodup_dedupList (S₁ ++ S₂)
  have eq1 : listProd (S₁.map f) = listProd (S.map f) :=
    listProd_map_subset_eq f hnd1 hndS
      (fun v hv => mem_dedupList.mpr (List.mem_append_left S₂ hv))
      (fun v _ hv1 => h1 v hv1)
  have eq2 : listProd (S₂.map f) = listProd (S.map f) :=
    listProd_map_subset_eq f hnd2 hndS
      (fun v hv => mem_dedupList.mpr (List.mem_append_right S₁ hv))
      (fun v _ hv2 => h2 v hv2)
  exact eq1.trans eq2.symm

/-! ## Section 2: Part 1 — Global Artin Homomorphism Construction & Uniqueness -/

private noncomputable def globalArtin {V : Type} [DecidableEq V] {K : V → Type}
    [∀ v, CommGroup (K v)] {U : ∀ v, UnitSubgroup (K v)} {G : Type} [CommGroup G]
    {ψ : ∀ v : V, K v → G} (hU : IsUnramifiedAE U ψ) (x : Idele K U) : G :=
  let S := dedupList (Classical.choose hU ++ Classical.choose x.fin_support)
  listProd (S.map (fun v => ψ v (x.val v)))

private lemma globalArtin_eq_listProd {V : Type} [DecidableEq V] {K : V → Type}
    [∀ v, CommGroup (K v)] {U : ∀ v, UnitSubgroup (K v)} {G : Type} [CommGroup G]
    {ψ : ∀ v : V, K v → G} (hU : IsUnramifiedAE U ψ)
    (S : List V) (x : Idele K U) (hnd : S.Nodup)
    (hS : ∀ v, v ∉ S → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ v u = 1) :
    globalArtin hU x = listProd (S.map (fun v => ψ v (x.val v))) := by
  unfold globalArtin
  apply listProd_map_nodup_eq_of_support (fun v => ψ v (x.val v)) (nodup_dedupList _) hnd
  · intro v hv
    have hv' : v ∉ Classical.choose hU ++ Classical.choose x.fin_support :=
      fun h => hv (mem_dedupList.mpr h)
    have h1 : v ∉ Classical.choose hU := fun h => hv' (List.mem_append_left _ h)
    have h2 : v ∉ Classical.choose x.fin_support := fun h => hv' (List.mem_append_right _ h)
    exact Classical.choose_spec hU v h1 (x.val v) (Classical.choose_spec x.fin_support v h2)
  · intro v hv
    exact (hS v hv).2 (x.val v) (hS v hv).1

private lemma globalArtin_one {V : Type} [DecidableEq V] {K : V → Type}
    [∀ v, CommGroup (K v)] {U : ∀ v, UnitSubgroup (K v)} {G : Type} [CommGroup G]
    {ψ : ∀ v : V, K v → G} (hψ : ∀ v, IsGroupHom (ψ v)) (hU : IsUnramifiedAE U ψ) :
    globalArtin hU ideleOne = 1 := by
  rcases hU with ⟨S₀, hS₀⟩
  let S := dedupList S₀
  rw [globalArtin_eq_listProd ⟨S₀, hS₀⟩ S ideleOne (nodup_dedupList S₀) (fun v hv => by
    have hv' : v ∉ S₀ := fun h => hv (mem_dedupList.mpr h)
    exact ⟨(U v).one_mem, hS₀ v hv'⟩)]
  have hcongr : listProd (S.map (fun v => ψ v ((ideleOne (U := U)).val v))) =
      listProd (S.map (fun _ => (1 : G))) :=
    listProd_map_congr (fun v _ => (hψ v).1)
  rw [hcongr, listProd_map_one]

private lemma globalArtin_mul {V : Type} [DecidableEq V] {K : V → Type}
    [∀ v, CommGroup (K v)] {U : ∀ v, UnitSubgroup (K v)} {G : Type} [CommGroup G]
    {ψ : ∀ v : V, K v → G} (hψ : ∀ v, IsGroupHom (ψ v)) (hU : IsUnramifiedAE U ψ)
    (x y : Idele K U) :
    globalArtin hU (ideleMul x y) = globalArtin hU x * globalArtin hU y := by
  rcases hU with ⟨S₀, hS₀⟩
  rcases x.fin_support with ⟨Sx, hSx⟩
  rcases y.fin_support with ⟨Sy, hSy⟩
  let S := dedupList (S₀ ++ Sx ++ Sy)
  have hnd : S.Nodup := nodup_dedupList _
  have hnot : ∀ v, v ∉ S → v ∉ S₀ ∧ v ∉ Sx ∧ v ∉ Sy := by
    intro v hv
    have hv' : v ∉ S₀ ++ Sx ++ Sy := fun h => hv (mem_dedupList.mpr h)
    refine ⟨fun h => hv' (List.mem_append_left _ (List.mem_append_left _ h)),
            fun h => hv' (List.mem_append_left _ (List.mem_append_right _ h)),
            fun h => hv' (List.mem_append_right _ h)⟩
  rw [globalArtin_eq_listProd ⟨S₀, hS₀⟩ S (ideleMul x y) hnd (fun v hv => by
        rcases hnot v hv with ⟨h0, hx, hy⟩
        exact ⟨(U v).mul_mem (hSx v hx) (hSy v hy), hS₀ v h0⟩),
      globalArtin_eq_listProd ⟨S₀, hS₀⟩ S x hnd (fun v hv => by
        rcases hnot v hv with ⟨h0, hx, _⟩
        exact ⟨hSx v hx, hS₀ v h0⟩),
      globalArtin_eq_listProd ⟨S₀, hS₀⟩ S y hnd (fun v hv => by
        rcases hnot v hv with ⟨h0, _, hy⟩
        exact ⟨hSy v hy, hS₀ v h0⟩)]
  have hcongr : listProd (S.map (fun v => ψ v ((ideleMul x y).val v))) =
      listProd (S.map (fun v => ψ v (x.val v) * ψ v (y.val v))) :=
    listProd_map_congr (fun v _ => (hψ v).2 (x.val v) (y.val v))
  rw [hcongr, listProd_map_mul]

private lemma globalArtin_inv {V : Type} [DecidableEq V] {K : V → Type}
    [∀ v, CommGroup (K v)] {U : ∀ v, UnitSubgroup (K v)} {G : Type} [CommGroup G]
    {ψ : ∀ v : V, K v → G} (hψ : ∀ v, IsGroupHom (ψ v)) (hU : IsUnramifiedAE U ψ)
    (x : Idele K U) :
    globalArtin hU (ideleInv x) = (globalArtin hU x)⁻¹ := by
  rcases hU with ⟨S₀, hS₀⟩
  rcases x.fin_support with ⟨Sx, hSx⟩
  let S := dedupList (S₀ ++ Sx)
  have hnd : S.Nodup := nodup_dedupList _
  have hnot : ∀ v, v ∉ S → v ∉ S₀ ∧ v ∉ Sx := by
    intro v hv
    have hv' : v ∉ S₀ ++ Sx := fun h => hv (mem_dedupList.mpr h)
    exact ⟨fun h => hv' (List.mem_append_left _ h), fun h => hv' (List.mem_append_right _ h)⟩
  rw [globalArtin_eq_listProd ⟨S₀, hS₀⟩ S (ideleInv x) hnd (fun v hv => by
        rcases hnot v hv with ⟨h0, hx⟩
        exact ⟨(U v).inv_mem (hSx v hx), hS₀ v h0⟩),
      globalArtin_eq_listProd ⟨S₀, hS₀⟩ S x hnd (fun v hv => by
        rcases hnot v hv with ⟨h0, hx⟩
        exact ⟨hSx v hx, hS₀ v h0⟩)]
  have hinv : ∀ v (a : K v), ψ v a⁻¹ = (ψ v a)⁻¹ := by
    intro v a
    have hmul : ψ v a⁻¹ * ψ v a = 1 := by
      rw [← (hψ v).2, inv_mul_cancel, (hψ v).1]
    calc
      ψ v a⁻¹ = ψ v a⁻¹ * (ψ v a * (ψ v a)⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = (ψ v a⁻¹ * ψ v a) * (ψ v a)⁻¹ := by rw [mul_assoc]
      _ = (ψ v a)⁻¹ := by rw [hmul, one_mul]
  have hcongr : listProd (S.map (fun v => ψ v ((ideleInv x).val v))) =
      listProd (S.map (fun v => (ψ v (x.val v))⁻¹)) :=
    listProd_map_congr (fun v _ => hinv v (x.val v))
  rw [hcongr, listProd_map_inv]

private lemma globalArtin_embedLocal {V : Type} [DecidableEq V] {K : V → Type}
    [∀ v, CommGroup (K v)] {U : ∀ v, UnitSubgroup (K v)} {G : Type} [CommGroup G]
    {ψ : ∀ v : V, K v → G} (hψ : ∀ v, IsGroupHom (ψ v)) (hU : IsUnramifiedAE U ψ)
    (v₀ : V) (a : K v₀) :
    globalArtin hU (embedLocal v₀ a) = ψ v₀ a := by
  rcases hU with ⟨S₀, hS₀⟩
  let S := dedupList (v₀ :: S₀)
  have hnd : S.Nodup := nodup_dedupList _
  have hv₀S : v₀ ∈ S := mem_dedupList.mpr (by simp)
  rw [globalArtin_eq_listProd ⟨S₀, hS₀⟩ S (embedLocal v₀ a) hnd (fun v hv => by
    have hv' : v ∉ v₀ :: S₀ := fun h => hv (mem_dedupList.mpr h)
    have hne : v ≠ v₀ := fun heq => hv' (by simp [heq])
    have hv0 : v ∉ S₀ := fun h => hv' (List.mem_cons_of_mem v₀ h)
    exact ⟨by simp [embedLocal, hne, (U v).one_mem], hS₀ v hv0⟩)]
  rcases split_mem_nodup hnd hv₀S with ⟨l₁, l₂, hS, _, hv₀not⟩
  rw [hS]
  simp only [List.map_append, List.map_cons, listProd_append, listProd]
  have heval0 : ψ v₀ ((embedLocal (U := U) v₀ a).val v₀) = ψ v₀ a := by
    simp [embedLocal]
  have hl1 : listProd (l₁.map (fun v => ψ v ((embedLocal (U := U) v₀ a).val v))) = 1 := by
    have hc : listProd (l₁.map (fun v => ψ v ((embedLocal (U := U) v₀ a).val v))) =
        listProd (l₁.map (fun _ => (1 : G))) := by
      refine listProd_map_congr (fun v hv => ?_)
      have hne : v ≠ v₀ := fun heq => hv₀not (by subst heq; exact List.mem_append_left _ hv)
      simp [embedLocal, hne, (hψ v).1]
    rw [hc, listProd_map_one]
  have hl2 : listProd (l₂.map (fun v => ψ v ((embedLocal (U := U) v₀ a).val v))) = 1 := by
    have hc : listProd (l₂.map (fun v => ψ v ((embedLocal (U := U) v₀ a).val v))) =
        listProd (l₂.map (fun _ => (1 : G))) := by
      refine listProd_map_congr (fun v hv => ?_)
      have hne : v ≠ v₀ := fun heq => hv₀not (by subst heq; exact List.mem_append_right _ hv)
      simp [embedLocal, hne, (hψ v).1]
    rw [hc, listProd_map_one]
  rw [heval0, hl1, hl2, one_mul, mul_one]

private def embedSupport {V : Type} [DecidableEq V] {K : V → Type}
    [∀ v, CommGroup (K v)] {U : ∀ v, UnitSubgroup (K v)}
    (x : Idele K U) : List V → Idele K U
  | [] => ideleOne
  | v :: l => ideleMul (embedLocal v (x.val v)) (embedSupport x l)

private lemma embedSupport_val {V : Type} [DecidableEq V] {K : V → Type}
    [∀ v, CommGroup (K v)] {U : ∀ v, UnitSubgroup (K v)}
    (x : Idele K U) (l : List V) (hnd : l.Nodup) (v : V) :
    (embedSupport x l).val v = if v ∈ l then x.val v else 1 := by
  induction l with
  | nil => simp [embedSupport, ideleOne]
  | cons w l ih =>
    rcases List.nodup_cons.mp hnd with ⟨hwl, hndl⟩
    simp only [embedSupport, ideleMul, embedLocal]
    rw [ih hndl]
    by_cases hvw : v = w
    · subst hvw
      simp [hwl]
    · simp [hvw]

private lemma hom_embedSupport {V : Type} [DecidableEq V] {K : V → Type}
    [∀ v, CommGroup (K v)] {U : ∀ v, UnitSubgroup (K v)} {G : Type} [CommGroup G]
    (ψ : ∀ v : V, K v → G) (ψK' : Idele K U → G)
    (h1 : ψK' ideleOne = 1)
    (hmul : ∀ x y : Idele K U, ψK' (ideleMul x y) = ψK' x * ψK' y)
    (hloc : ∀ (v : V) (a : K v), ψK' (embedLocal v a) = ψ v a)
    (x : Idele K U) (l : List V) :
    ψK' (embedSupport x l) = listProd (l.map (fun v => ψ v (x.val v))) := by
  induction l with
  | nil => exact h1
  | cons v l ih =>
    simp only [embedSupport, List.map_cons, listProd]
    rw [hmul, hloc, ih]

private lemma idele_eq_of_val {V : Type} {K : V → Type} [∀ v, CommGroup (K v)]
    {U : ∀ v, UnitSubgroup (K v)} {x y : Idele K U} (h : ∀ v, x.val v = y.val v) : x = y := by
  cases x; cases y
  simp only [Idele.mk.injEq]
  funext v
  exact h v

private lemma part1_proof :
    ∀ (V : Type) [DecidableEq V] (K : V → Type) [∀ v, CommGroup (K v)]
      (U : ∀ v, UnitSubgroup (K v)) (G : Type) [CommGroup G]
      (ψ : ∀ v : V, K v → G),
      (∀ v, IsGroupHom (ψ v)) → IsUnramifiedAE U ψ →
      ∃ ψK : Idele K U → G,
        (ψK ideleOne = 1 ∧
         (∀ x y : Idele K U, ψK (ideleMul x y) = ψK x * ψK y) ∧
         (∀ x : Idele K U, ψK (ideleInv x) = (ψK x)⁻¹) ∧
         (∀ (v : V) (a : K v), ψK (embedLocal v a) = ψ v a) ∧
         (∀ (S : List V) (x : Idele K U),
            S.Nodup →
            (∀ v, v ∉ S → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ v u = 1) →
            ψK x = listProd (S.map (fun v => ψ v (x.val v))))) ∧
        ∀ ψK' : Idele K U → G,
          (ψK' ideleOne = 1 ∧
           (∀ x y : Idele K U, ψK' (ideleMul x y) = ψK' x * ψK' y) ∧
           (∀ (v : V) (a : K v), ψK' (embedLocal v a) = ψ v a) ∧
           (∀ x : Idele K U, (∀ v, (U v).mem (x.val v) → ψ v (x.val v) = 1) →
             (∀ v, (U v).mem (x.val v)) → ψK' x = 1)) →
          ∀ x : Idele K U, ψK' x = ψK x := by
  intro V _ K _ U G _ ψ hψ hU
  refine ⟨globalArtin hU,
    ⟨globalArtin_one hψ hU, globalArtin_mul hψ hU, globalArtin_inv hψ hU,
     globalArtin_embedLocal hψ hU, globalArtin_eq_listProd hU⟩, ?_⟩
  intro ψK' ⟨h1, hmul, hloc, hrest⟩ x
  rcases hU with ⟨S₀, hS₀⟩
  rcases x.fin_support with ⟨Sx, hSx⟩
  let S := dedupList (S₀ ++ Sx)
  have hnd : S.Nodup := nodup_dedupList _
  have hnot : ∀ v, v ∉ S → v ∉ S₀ ∧ v ∉ Sx := by
    intro v hv
    have hv' : v ∉ S₀ ++ Sx := fun h => hv (mem_dedupList.mpr h)
    exact ⟨fun h => hv' (List.mem_append_left _ h), fun h => hv' (List.mem_append_right _ h)⟩
  let x_fin := embedSupport x S
  let x_rem := ideleMul x (ideleInv x_fin)
  have hx_eq : x = ideleMul x_fin x_rem := by
    apply idele_eq_of_val
    intro v
    simp only [ideleMul, ideleInv, x_rem]
    rw [mul_comm (x.val v) ((x_fin.val v)⁻¹), ← mul_assoc, mul_inv_cancel, one_mul]
  have hrem_unit : ∀ v, (U v).mem (x_rem.val v) := by
    intro v
    simp only [x_rem, ideleMul, ideleInv, x_fin, embedSupport_val x S hnd v]
    by_cases hv : v ∈ S
    · rw [if_pos hv, mul_inv_cancel]
      exact (U v).one_mem
    · rw [if_neg hv, grp_one_inv, mul_one]
      exact hSx v (hnot v hv).2
  have hrem_triv : ∀ v, (U v).mem (x_rem.val v) → ψ v (x_rem.val v) = 1 := by
    intro v _
    simp only [x_rem, ideleMul, ideleInv, x_fin, embedSupport_val x S hnd v]
    by_cases hv : v ∈ S
    · rw [if_pos hv, mul_inv_cancel]
      exact (hψ v).1
    · rw [if_neg hv, grp_one_inv, mul_one]
      exact hS₀ v (hnot v hv).1 (x.val v) (hSx v (hnot v hv).2)
  have hrem0 : ψK' x_rem = 1 := hrest x_rem hrem_triv hrem_unit
  rw [hx_eq, hmul, hrem0, mul_one]
  rw [hom_embedSupport ψ ψK' h1 hmul hloc x S]
  rw [← globalArtin_eq_listProd ⟨S₀, hS₀⟩ S x hnd (fun v hv => by
    rcases hnot v hv with ⟨h0, hx⟩
    exact ⟨hSx v hx, hS₀ v h0⟩)]
  rw [← hx_eq]

/-! ## Section 3: Part 2 — Profinite Density Equivalence with Local Generation -/

private def ideleFromList {V : Type} [DecidableEq V] {K : V → Type}
    [∀ v, CommGroup (K v)] {U : ∀ v, UnitSubgroup (K v)} :
    List (Sigma K) → Idele K U
  | [] => ideleOne
  | p :: l => ideleMul (embedLocal p.1 p.2) (ideleFromList l)

private lemma globalArtin_ideleFromList {V : Type} [DecidableEq V] {K : V → Type}
    [∀ v, CommGroup (K v)] {U : ∀ v, UnitSubgroup (K v)} {G : Type} [CommGroup G]
    {ψ : ∀ v : V, K v → G} (hψ : ∀ v, IsGroupHom (ψ v)) (hU : IsUnramifiedAE U ψ)
    (l : List (Sigma K)) :
    globalArtin hU (ideleFromList l) = listProd (l.map (fun p => ψ p.1 p.2)) := by
  induction l with
  | nil => exact globalArtin_one hψ hU
  | cons p l ih =>
    simp only [ideleFromList, List.map_cons, listProd]
    rw [globalArtin_mul hψ hU, globalArtin_embedLocal hψ hU, ih]

private lemma part2_proof :
    ∀ (V : Type) [DecidableEq V] (K : V → Type) [∀ v, CommGroup (K v)]
      (U : ∀ v, UnitSubgroup (K v)) (I : Type) (sys : ProfiniteSystem I)
      (ψ : ∀ (i : I) (v : V), K v → sys.G i),
      (∀ i v, @IsGroupHom (K v) (sys.G i) _ (sys.instG i) (ψ i v)) →
      (∀ i, @IsUnramifiedAE V K _ U (sys.G i) (sys.instG i) (ψ i)) →
      (∀ {i j : I} (h : sys.le i j) (v : V) (a : K v), sys.proj h (ψ j v a) = ψ i v a) →
      (∀ (i : I) (g : sys.G i), ∃ lim : ProfiniteLim sys, lim.val i = g) →
      ∃ ψ_ab : Idele K U → ProfiniteLim sys,
        (∀ i v a, (ψ_ab (embedLocal v a)).val i = ψ i v a) ∧
        (IsDenseInProfinite (fun g => ∃ x : Idele K U, ψ_ab x = g) ↔
         ∀ (i : I) (g : sys.G i),
           @InGeneratedByLocalImages V K _ (sys.G i) (sys.instG i) (ψ i) g) := by
  intro V _ K _ U I sys ψ hψ hU hcompat hsurj
  let ψ_ab : Idele K U → ProfiniteLim sys := fun x =>
    { val := fun i =>
        let _ : CommGroup (sys.G i) := sys.instG i
        globalArtin (hU i) x
      compat := fun {i j} hij => by
        let _ : CommGroup (sys.G i) := sys.instG i
        let _ : CommGroup (sys.G j) := sys.instG j
        rcases hU i with ⟨Si, hSi⟩
        rcases hU j with ⟨Sj, hSj⟩
        rcases x.fin_support with ⟨Sx, hSx⟩
        let S := dedupList (Si ++ Sj ++ Sx)
        have hnd : S.Nodup := nodup_dedupList _
        have hnot : ∀ v, v ∉ S → v ∉ Si ∧ v ∉ Sj ∧ v ∉ Sx := by
          intro v hv
          have hv' : v ∉ Si ++ Sj ++ Sx := fun h => hv (mem_dedupList.mpr h)
          refine ⟨fun h => hv' (List.mem_append_left _ (List.mem_append_left _ h)),
                  fun h => hv' (List.mem_append_left _ (List.mem_append_right _ h)),
                  fun h => hv' (List.mem_append_right _ h)⟩
        rw [globalArtin_eq_listProd (hU j) S x hnd (fun v hv => by
              rcases hnot v hv with ⟨_, hj, hx⟩
              exact ⟨hSx v hx, hSj v hj⟩),
            globalArtin_eq_listProd (hU i) S x hnd (fun v hv => by
              rcases hnot v hv with ⟨hi, _, hx⟩
              exact ⟨hSx v hx, hSi v hi⟩),
            listProd_map_hom (sys.proj_hom hij)]
        exact listProd_map_congr (fun v _ => hcompat hij v (x.val v)) }
  refine ⟨ψ_ab, ?_, ?_⟩
  · intro i v a
    let _ : CommGroup (sys.G i) := sys.instG i
    exact globalArtin_embedLocal (hψ i) (hU i) v a
  · constructor
    · intro hdense i g
      let _ : CommGroup (sys.G i) := sys.instG i
      rcases hsurj i g with ⟨lim, hlim⟩
      rcases hdense lim i with ⟨h, ⟨x, rfl⟩, hx⟩
      rcases hU i with ⟨Si, hSi⟩
      rcases x.fin_support with ⟨Sx, hSx⟩
      let S := dedupList (Si ++ Sx)
      have hnd : S.Nodup := nodup_dedupList _
      have heq : globalArtin (hU i) x = listProd (S.map (fun v => ψ i v (x.val v))) :=
        globalArtin_eq_listProd (hU i) S x hnd (fun v hv => by
          have hv' : v ∉ Si ++ Sx := fun h => hv (mem_dedupList.mpr h)
          exact ⟨hSx v (fun h => hv' (List.mem_append_right _ h)),
                 hSi v (fun h => hv' (List.mem_append_left _ h))⟩)
      refine ⟨S.map (fun v => ⟨v, x.val v⟩), ?_⟩
      rw [List.map_map]
      exact heq.symm.trans (hx.trans hlim)
    · intro hgen lim i
      let _ : CommGroup (sys.G i) := sys.instG i
      rcases hgen i (lim.val i) with ⟨l, hl⟩
      refine ⟨ψ_ab (ideleFromList l), ⟨ideleFromList l, rfl⟩, ?_⟩
      exact (globalArtin_ideleFromList (hψ i) (hU i) l).trans hl

/-! ## Section 4: Part 3 — Local-Twist Obstruction to Global Reciprocity -/

private lemma part3_proof :
    ∀ (V : Type) [DecidableEq V] (K : V → Type) [∀ v, CommGroup (K v)]
      (U : ∀ v, UnitSubgroup (K v)) (G : Type) [CommGroup G]
      (K_glob : Type) (diag : K_glob → Idele K U)
      (ψ : ∀ v : V, K v → G) (ψK : Idele K U → G),
      (∀ v, IsGroupHom (ψ v)) → IsUnramifiedAE U ψ →
      (ψK ideleOne = 1 ∧
       (∀ x y : Idele K U, ψK (ideleMul x y) = ψK x * ψK y) ∧
       (∀ (v : V) (a : K v), ψK (embedLocal v a) = ψ v a) ∧
       (∀ (S : List V) (x : Idele K U),
          S.Nodup →
          (∀ v, v ∉ S → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ v u = 1) →
          ψK x = listProd (S.map (fun v => ψ v (x.val v))))) →
      (∀ x : K_glob, ψK (diag x) = 1) →
      ∀ (v₀ : V) (α α_inv : G → G) (x₀ : K_glob),
        IsGroupHom α → IsGroupHom α_inv →
        (∀ g : G, α_inv (α g) = g) → (∀ g : G, α (α_inv g) = g) →
        α (ψ v₀ ((diag x₀).val v₀)) ≠ ψ v₀ ((diag x₀).val v₀) →
        ∃ (ψ' : ∀ v : V, K v → G) (ψK' : Idele K U → G),
          (∀ v, IsGroupHom (ψ' v)) ∧
          IsUnramifiedAE U ψ' ∧
          (∀ v (a : K v), ψ' v a = 1 ↔ ψ v a = 1) ∧
          (∀ v, (∀ u, (U v).mem u → ψ' v u = 1) ↔ (∀ u, (U v).mem u → ψ v u = 1)) ∧
          (∀ (v : V) (a : K v), ψK' (embedLocal v a) = ψ' v a) ∧
          (∀ x y : Idele K U, ψK' (ideleMul x y) = ψK' x * ψK' y) ∧
          ψK' (diag x₀) ≠ 1 := by
  intro V _ K _ U G _ K_glob diag ψ ψK hψ hU ⟨_, _, _, hψK_prod⟩ hrec v₀ α α_inv x₀
    hα hαinv hinvL _ hne
  let ψ' : ∀ v : V, K v → G := fun v a => if v = v₀ then α (ψ v a) else ψ v a
  have hψ' : ∀ v, IsGroupHom (ψ' v) := by
    intro v
    by_cases hv : v = v₀
    · constructor
      · simp [ψ', hv, (hψ v).1, hα.1]
      · intro a b; simp [ψ', hv, (hψ v).2, hα.2]
    · constructor
      · simp [ψ', hv, (hψ v).1]
      · intro a b; simp [ψ', hv, (hψ v).2]
  have hker : ∀ v (a : K v), ψ' v a = 1 ↔ ψ v a = 1 := by
    intro v a
    by_cases hv : v = v₀
    · simp only [ψ', hv, ↓reduceIte]
      constructor
      · intro h
        have := congrArg α_inv h
        rw [hinvL, hαinv.1] at this
        exact this
      · intro h; rw [h, hα.1]
    · simp [ψ', hv]
  have hU' : IsUnramifiedAE U ψ' := by
    rcases hU with ⟨S₀, hS₀⟩
    exact ⟨S₀, fun v hv u hu => (hker v u).mpr (hS₀ v hv u hu)⟩
  let ψK' := globalArtin hU'
  refine ⟨ψ', ψK', hψ', hU', hker,
    fun v => ⟨fun h u hu => (hker v u).mp (h u hu), fun h u hu => (hker v u).mpr (h u hu)⟩,
    globalArtin_embedLocal hψ' hU', globalArtin_mul hψ' hU', ?_⟩
  rcases hU with ⟨S₀, hS₀⟩
  rcases (diag x₀).fin_support with ⟨Sx, hSx⟩
  let S := dedupList (v₀ :: S₀ ++ Sx)
  have hnd : S.Nodup := nodup_dedupList _
  have hv₀S : v₀ ∈ S := mem_dedupList.mpr (by simp)
  have hnot : ∀ v, v ∉ S → v ∉ S₀ ∧ v ∉ Sx := by
    intro v hv
    have hv' : v ∉ v₀ :: S₀ ++ Sx := fun h => hv (mem_dedupList.mpr h)
    have htail : v ∉ S₀ ++ Sx := fun h => hv' (List.mem_cons_of_mem v₀ h)
    exact ⟨fun h => htail (List.mem_append_left _ h), fun h => htail (List.mem_append_right _ h)⟩
  have horig : ψK (diag x₀) = listProd (S.map (fun v => ψ v ((diag x₀).val v))) :=
    hψK_prod S (diag x₀) hnd (fun v hv => ⟨hSx v (hnot v hv).2, hS₀ v (hnot v hv).1⟩)
  have htwist : ψK' (diag x₀) = listProd (S.map (fun v => ψ' v ((diag x₀).val v))) :=
    globalArtin_eq_listProd hU' S (diag x₀) hnd (fun v hv =>
      ⟨hSx v (hnot v hv).2, fun u hu => (hker v u).mpr (hS₀ v (hnot v hv).1 u hu)⟩)
  rcases split_mem_nodup hnd hv₀S with ⟨l₁, l₂, hS, _, hv₀not⟩
  rw [hS] at horig htwist
  simp only [List.map_append, List.map_cons, listProd_append, listProd] at horig htwist
  have h1 : listProd (l₁.map (fun v => ψ' v ((diag x₀).val v))) =
      listProd (l₁.map (fun v => ψ v ((diag x₀).val v))) := by
    refine listProd_map_congr (fun v hv => ?_)
    have hnev : v ≠ v₀ := fun heq => hv₀not (by subst heq; exact List.mem_append_left _ hv)
    simp [ψ', hnev]
  have h2 : listProd (l₂.map (fun v => ψ' v ((diag x₀).val v))) =
      listProd (l₂.map (fun v => ψ v ((diag x₀).val v))) := by
    refine listProd_map_congr (fun v hv => ?_)
    have hnev : v ≠ v₀ := fun heq => hv₀not (by subst heq; exact List.mem_append_right _ hv)
    simp [ψ', hnev]
  rw [h1, h2] at htwist
  have hψ'v₀ : ψ' v₀ ((diag x₀).val v₀) = α (ψ v₀ ((diag x₀).val v₀)) := by simp [ψ']
  rw [hψ'v₀] at htwist
  intro hbad
  rw [hbad] at htwist
  rw [hrec x₀] at horig
  let P := listProd (l₁.map (fun v => ψ v ((diag x₀).val v))) *
           listProd (l₂.map (fun v => ψ v ((diag x₀).val v)))
  have hP1 : ψ v₀ ((diag x₀).val v₀) * P = 1 := by
    calc
      ψ v₀ ((diag x₀).val v₀) * P
          = listProd (l₁.map (fun v => ψ v ((diag x₀).val v))) *
              (ψ v₀ ((diag x₀).val v₀) * listProd (l₂.map (fun v => ψ v ((diag x₀).val v)))) := by
            simp only [P]
            rw [← mul_assoc, mul_comm (ψ v₀ ((diag x₀).val v₀)), mul_assoc]
      _ = 1 := horig.symm
  have hP2 : α (ψ v₀ ((diag x₀).val v₀)) * P = 1 := by
    calc
      α (ψ v₀ ((diag x₀).val v₀)) * P
          = listProd (l₁.map (fun v => ψ v ((diag x₀).val v))) *
              (α (ψ v₀ ((diag x₀).val v₀)) * listProd (l₂.map (fun v => ψ v ((diag x₀).val v)))) := by
            simp only [P]
            rw [← mul_assoc, mul_comm (α (ψ v₀ ((diag x₀).val v₀))), mul_assoc]
      _ = 1 := htwist.symm
  have heq : α (ψ v₀ ((diag x₀).val v₀)) = ψ v₀ ((diag x₀).val v₀) := by
    calc
      α (ψ v₀ ((diag x₀).val v₀))
          = α (ψ v₀ ((diag x₀).val v₀)) * (P * P⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = (α (ψ v₀ ((diag x₀).val v₀)) * P) * P⁻¹ := (mul_assoc _ P P⁻¹).symm
      _ = (ψ v₀ ((diag x₀).val v₀) * P) * P⁻¹ := by rw [hP2, hP1]
      _ = ψ v₀ ((diag x₀).val v₀) * (P * P⁻¹) := mul_assoc _ P P⁻¹
      _ = ψ v₀ ((diag x₀).val v₀) := by rw [mul_inv_cancel, mul_one]
  exact hne heq

/-! ## Section 5: Part 4 — Polynomial Irreducible Factorization & Global Product Formula -/

private lemma fld_one_ne_zero {k : Type} [Field k] : (1 : k) ≠ 0 := by
  intro h
  rcases Nontrivial.exists_pair_ne (α := k) with ⟨x, y, hxy⟩
  apply hxy
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = 0 := mul_zero x
    _ = y * 0 := (mul_zero y).symm
    _ = y * 1 := by rw [h]
    _ = y := mul_one y

private lemma fld_mul_inv_cancel {k : Type} [Field k] {c : k} (hc : c ≠ 0) : c * c⁻¹ = 1 :=
  Field.mul_inv_cancel c hc

private lemma fld_inv_mul_cancel {k : Type} [Field k] {c : k} (hc : c ≠ 0) : c⁻¹ * c = 1 := by
  rw [mul_comm, fld_mul_inv_cancel hc]

private lemma fld_inv_ne_zero {k : Type} [Field k] {c : k} (hc : c ≠ 0) : c⁻¹ ≠ 0 := by
  intro h
  have h1 : c * c⁻¹ = 1 := fld_mul_inv_cancel hc
  rw [h, mul_zero] at h1
  exact fld_one_ne_zero h1.symm

private lemma polyTrim_cons_ne {k : Type} [Field k] [DecidableEq k] (a : k) (l : Poly k)
    (h : polyTrim l ≠ []) : polyTrim (a :: l) = a :: polyTrim l := by
  simp [polyTrim, h]

private lemma polyTrim_cons_zero {k : Type} [Field k] [DecidableEq k] (a : k) (l : Poly k)
    (h : polyTrim l = []) : polyTrim (a :: l) = if a = 0 then [] else [a] := by
  simp [polyTrim, h]

private lemma polyTrim_idem {k : Type} [Field k] [DecidableEq k] (p : Poly k) :
    polyTrim (polyTrim p) = polyTrim p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    by_cases h : polyTrim l = []
    · rw [polyTrim_cons_zero a l h]
      by_cases ha : a = 0
      · simp [ha, polyTrim]
      · simp [ha, polyTrim]
    · rw [polyTrim_cons_ne a l h, polyTrim_cons_ne a (polyTrim l) (by rw [ih]; exact h), ih]

private lemma polyLead_ne_zero_of_trim_ne {k : Type} [Field k] [DecidableEq k] (p : Poly k)
    (h : polyTrim p ≠ []) : polyLead p ≠ 0 := by
  induction p with
  | nil => exact False.elim (h rfl)
  | cons a l ih =>
    by_cases hl : polyTrim l = []
    · rw [polyTrim_cons_zero a l hl] at h
      by_cases ha : a = 0
      · simp [ha] at h
      · simp only [polyLead, polyTrim_cons_zero a l hl, ha, ↓reduceIte, List.reverse_singleton]
        exact ha
    · have ih' := ih hl
      simp only [polyLead, polyTrim_cons_ne a l hl, List.reverse_cons] at ih' ⊢
      cases hrev : (polyTrim l).reverse with
      | nil =>
        have hlen : (polyTrim l).reverse.length = 0 := by rw [hrev]; rfl
        rw [List.length_reverse] at hlen
        exact False.elim (hl (List.eq_nil_of_length_eq_zero hlen))
      | cons b bs =>
        rw [hrev] at ih'
        simpa using ih'

private lemma polyLead_cons_of_ne {k : Type} [Field k] [DecidableEq k] (a : k) (l : Poly k)
    (h : polyTrim l ≠ []) : polyLead (a :: l) = polyLead l := by
  simp only [polyLead, polyTrim_cons_ne a l h, List.reverse_cons]
  cases hrev : (polyTrim l).reverse with
  | nil =>
    have hlen : (polyTrim l).reverse.length = 0 := by rw [hrev]; rfl
    rw [List.length_reverse] at hlen
    exact False.elim (h (List.eq_nil_of_length_eq_zero hlen))
  | cons b bs => rfl

private lemma polyLead_of_trim_eq {k : Type} [Field k] [DecidableEq k] {p q : Poly k}
    (h : polyTrim p = polyTrim q) : polyLead p = polyLead q := by
  simp only [polyLead, h]

private lemma polyDeg_of_trim_eq {k : Type} [Field k] [DecidableEq k] {p q : Poly k}
    (h : polyTrim p = polyTrim q) : polyDeg p = polyDeg q := by
  simp only [polyDeg, h]

private lemma polyTrim_scale {k : Type} [Field k] [DecidableEq k] (c : k) (p : Poly k)
    (hc : c ≠ 0) : polyTrim (polyScale c p) = polyScale c (polyTrim p) := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp only [polyScale]
    by_cases hl : polyTrim l = []
    · rw [polyTrim_cons_zero a l hl]
      have hsc : polyTrim (polyScale c l) = [] := by rw [ih, hl]; rfl
      rw [polyTrim_cons_zero (c * a) (polyScale c l) hsc]
      by_cases ha : a = 0
      · simp [ha, mul_zero, polyScale]
      · have hca : c * a ≠ 0 := by
          intro h0
          have h1 : c⁻¹ * (c * a) = c⁻¹ * 0 := congrArg (c⁻¹ * ·) h0
          rw [← mul_assoc, fld_inv_mul_cancel hc, one_mul, mul_zero] at h1
          exact ha h1
        simp [ha, hca, polyScale]
    · rw [polyTrim_cons_ne a l hl]
      have hsc : polyTrim (polyScale c l) ≠ [] := by
        rw [ih]
        cases hpl : polyTrim l with
        | nil => exact False.elim (hl hpl)
        | cons b bs => simp [polyScale]
      rw [polyTrim_cons_ne (c * a) (polyScale c l) hsc, ih]
      rfl

private lemma polyScale_zero_trim {k : Type} [Field k] [DecidableEq k] (p : Poly k) :
    polyTrim (polyScale (0 : k) p) = [] := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp [polyScale, zero_mul, polyTrim, ih]

private lemma polyScale_len {k : Type} [Field k] (c : k) (p : Poly k) :
    (polyScale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a l ih => simp [polyScale, ih]

private lemma polyScale_reverse {k : Type} [Field k] (c : k) (p : Poly k) :
    (polyScale c p).reverse = polyScale c p.reverse := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp only [polyScale, List.reverse_cons, ih]
    have happ : ∀ u v : Poly k, polyScale c (u ++ v) = polyScale c u ++ polyScale c v := by
      intro u v
      induction u with
      | nil => rfl
      | cons x xs ihu => simp [polyScale, ihu]
    rw [happ]
    rfl

private lemma polyLead_scale {k : Type} [Field k] [DecidableEq k] (c : k) (p : Poly k)
    (hc : c ≠ 0) : polyLead (polyScale c p) = c * polyLead p := by
  simp only [polyLead, polyTrim_scale c p hc, polyScale_reverse]
  cases (polyTrim p).reverse with
  | nil => simp [polyScale, mul_zero]
  | cons a l => simp [polyScale]

private lemma polyDeg_scale {k : Type} [Field k] [DecidableEq k] (c : k) (p : Poly k)
    (hc : c ≠ 0) : polyDeg (polyScale c p) = polyDeg p := by
  simp only [polyDeg, polyTrim_scale c p hc, polyScale_len]

private lemma polyScale_scale {k : Type} [Field k] (c₁ c₂ : k) (p : Poly k) :
    polyScale c₁ (polyScale c₂ p) = polyScale (c₁ * c₂) p := by
  induction p with
  | nil => rfl
  | cons a l ih => simp [polyScale, mul_assoc, ih]

private lemma polyScale_one {k : Type} [Field k] (p : Poly k) :
    polyScale (1 : k) p = p := by
  induction p with
  | nil => rfl
  | cons a l ih => simp [polyScale, one_mul, ih]

private lemma polyAdd_trim_nil_left {k : Type} [Field k] [DecidableEq k] (p q : Poly k)
    (hp : polyTrim p = []) : polyTrim (polyAdd p q) = polyTrim q := by
  induction p generalizing q with
  | nil => rfl
  | cons a l ih =>
    have hparts : polyTrim l = [] ∧ a = 0 := by
      by_cases hl : polyTrim l = []
      · rw [polyTrim_cons_zero a l hl] at hp
        by_cases ha : a = 0
        · exact ⟨hl, ha⟩
        · simp [ha] at hp
      · rw [polyTrim_cons_ne a l hl] at hp
        simp at hp
    rcases hparts with ⟨hl, rfl⟩
    cases q with
    | nil =>
      simp only [polyAdd, polyTrim_cons_zero 0 l hl, ↓reduceIte]
      rfl
    | cons b q' =>
      simp only [polyAdd, zero_add]
      by_cases hq : polyTrim q' = []
      · have hadd : polyTrim (polyAdd l q') = [] := by rw [ih q' hl, hq]
        rw [polyTrim_cons_zero b (polyAdd l q') hadd, polyTrim_cons_zero b q' hq]
      · have hadd : polyTrim (polyAdd l q') ≠ [] := by rw [ih q' hl]; exact hq
        rw [polyTrim_cons_ne b (polyAdd l q') hadd, polyTrim_cons_ne b q' hq, ih q' hl]

private lemma polyAdd_trim_nil_right {k : Type} [Field k] [DecidableEq k] (p q : Poly k)
    (hq : polyTrim q = []) : polyTrim (polyAdd p q) = polyTrim p := by
  induction q generalizing p with
  | nil =>
    cases p <;> rfl
  | cons b l ih =>
    have hparts : polyTrim l = [] ∧ b = 0 := by
      by_cases hl : polyTrim l = []
      · rw [polyTrim_cons_zero b l hl] at hq
        by_cases hb : b = 0
        · exact ⟨hl, hb⟩
        · simp [hb] at hq
      · rw [polyTrim_cons_ne b l hl] at hq
        simp at hq
    rcases hparts with ⟨hl, rfl⟩
    cases p with
    | nil =>
      simp only [polyAdd, polyTrim_cons_zero 0 l hl, ↓reduceIte]
      rfl
    | cons a p' =>
      simp only [polyAdd, add_zero]
      by_cases hp : polyTrim p' = []
      · have hadd : polyTrim (polyAdd p' l) = [] := by rw [ih p' hl, hp]
        rw [polyTrim_cons_zero a (polyAdd p' l) hadd, polyTrim_cons_zero a p' hp]
      · have hadd : polyTrim (polyAdd p' l) ≠ [] := by rw [ih p' hl]; exact hp
        rw [polyTrim_cons_ne a (polyAdd p' l) hadd, polyTrim_cons_ne a p' hp, ih p' hl]

private lemma polyTrim_add_eq {k : Type} [Field k] [DecidableEq k] (p q : Poly k) :
    polyTrim (polyAdd p q) = polyTrim (polyAdd (polyTrim p) (polyTrim q)) := by
  induction p generalizing q with
  | nil => simp [polyTrim, polyAdd, polyTrim_idem]
  | cons a p ih =>
    by_cases hp : polyTrim p = []
    · rw [polyTrim_cons_zero a p hp]
      by_cases ha : a = 0
      · subst ha
        rw [if_pos rfl]
        have hp0 : polyTrim (0 :: p) = [] := by rw [polyTrim_cons_zero 0 p hp, if_pos rfl]
        rw [polyAdd_trim_nil_left (0 :: p) q hp0]
        simp [polyAdd, polyTrim_idem]
      · rw [if_neg ha]
        cases q with
        | nil => simp [polyAdd, polyTrim, hp, ha]
        | cons b q' =>
          by_cases hq : polyTrim q' = []
          · rw [polyTrim_cons_zero b q' hq]
            by_cases hb : b = 0
            · subst hb
              rw [if_pos rfl]
              have hq0 : polyTrim (0 :: q') = [] := by rw [polyTrim_cons_zero 0 q' hq, if_pos rfl]
              rw [polyAdd_trim_nil_right (a :: p) (0 :: q') hq0, polyTrim_cons_zero a p hp, if_neg ha]
              simp [polyAdd, polyTrim, ha]
            · rw [if_neg hb]
              have hadd0 : polyTrim (polyAdd p q') = [] := by
                rw [ih q', hp, hq]; rfl
              simp only [polyAdd]
              rw [polyTrim_cons_zero (a + b) (polyAdd p q') hadd0, polyTrim_cons_zero (a + b) [] rfl]
          · rw [polyTrim_cons_ne b q' hq]
            simp only [polyAdd]
            have hadd : polyTrim (polyAdd p q') = polyTrim q' := polyAdd_trim_nil_left p q' hp
            rw [polyTrim_cons_ne (a + b) (polyAdd p q') (by rw [hadd]; exact hq), hadd]
            rw [polyTrim_cons_ne (a + b) (polyTrim q') (by rw [polyTrim_idem]; exact hq), polyTrim_idem]
    · rw [polyTrim_cons_ne a p hp]
      cases q with
      | nil =>
        simp only [polyAdd, polyTrim, polyTrim_idem]
      | cons b q' =>
        by_cases hq : polyTrim q' = []
        · rw [polyTrim_cons_zero b q' hq]
          by_cases hb : b = 0
          · subst hb
            rw [if_pos rfl]
            have hq0 : polyTrim (0 :: q') = [] := by rw [polyTrim_cons_zero 0 q' hq, if_pos rfl]
            rw [polyAdd_trim_nil_right (a :: p) (0 :: q') hq0, polyTrim_cons_ne a p hp]
            simp only [polyAdd]
            rw [polyTrim_cons_ne a (polyTrim p) (by rw [polyTrim_idem]; exact hp), polyTrim_idem]
          · rw [if_neg hb]
            simp only [polyAdd]
            have hadd : polyTrim (polyAdd p q') = polyTrim p := polyAdd_trim_nil_right p q' hq
            rw [polyTrim_cons_ne (a + b) (polyAdd p q') (by rw [hadd]; exact hp), hadd]
            rw [polyTrim_cons_ne (a + b) (polyTrim p) (by rw [polyTrim_idem]; exact hp), polyTrim_idem]
        · rw [polyTrim_cons_ne b q' hq]
          simp only [polyAdd]
          by_cases hsum : polyTrim (polyAdd p q') = []
          · have hsum' : polyTrim (polyAdd (polyTrim p) (polyTrim q')) = [] := by rw [← ih q', hsum]
            rw [polyTrim_cons_zero (a + b) (polyAdd p q') hsum,
                polyTrim_cons_zero (a + b) (polyAdd (polyTrim p) (polyTrim q')) hsum']
          · have hsum' : polyTrim (polyAdd (polyTrim p) (polyTrim q')) ≠ [] := by rw [← ih q']; exact hsum
            rw [polyTrim_cons_ne (a + b) (polyAdd p q') hsum,
                polyTrim_cons_ne (a + b) (polyAdd (polyTrim p) (polyTrim q')) hsum', ih q']

private lemma polyAdd_dom_right {k : Type} [Field k] [DecidableEq k] (p q : Poly k)
    (hlt : (polyTrim p).length < (polyTrim q).length) :
    (polyTrim (polyAdd p q)).length = (polyTrim q).length ∧
      polyLead (polyAdd p q) = polyLead q := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a p ih =>
    by_cases hp : polyTrim p = []
    · cases q with
      | nil => simp [polyTrim] at hlt
      | cons b q' =>
        by_cases hq : polyTrim q' = []
        · rw [polyTrim_cons_zero b q' hq] at hlt
          by_cases hb : b = 0
          · simp [hb] at hlt
          · rw [if_neg hb] at hlt
            rw [polyTrim_cons_zero a p hp] at hlt
            by_cases ha : a = 0
            · subst ha
              have hp0 : polyTrim (0 :: p) = [] := by rw [polyTrim_cons_zero 0 p hp, if_pos rfl]
              rw [polyAdd_trim_nil_left (0 :: p) (b :: q') hp0]
              exact ⟨rfl, polyLead_of_trim_eq (polyAdd_trim_nil_left (0 :: p) (b :: q') hp0)⟩
            · rw [if_neg ha] at hlt
              simp at hlt
        · have hadd : polyTrim (polyAdd p q') = polyTrim q' := polyAdd_trim_nil_left p q' hp
          have htrim : polyTrim (polyAdd (a :: p) (b :: q')) = (a + b) :: polyTrim q' := by
            simp only [polyAdd]
            rw [polyTrim_cons_ne (a + b) (polyAdd p q') (by rw [hadd]; exact hq), hadd]
          constructor
          · rw [htrim, polyTrim_cons_ne b q' hq]; rfl
          · simp only [polyLead, htrim, polyTrim_cons_ne b q' hq, List.reverse_cons]
            cases hrev : (polyTrim q').reverse with
            | nil =>
              have hlen : (polyTrim q').reverse.length = 0 := by rw [hrev]; rfl
              rw [List.length_reverse] at hlen
              exact False.elim (hq (List.eq_nil_of_length_eq_zero hlen))
            | cons c cs => rfl
    · cases q with
      | nil => simp [polyTrim] at hlt
      | cons b q' =>
        by_cases hq : polyTrim q' = []
        · rw [polyTrim_cons_ne a p hp, polyTrim_cons_zero b q' hq] at hlt
          have hppos : 1 ≤ (polyTrim p).length := by
            cases hpl : polyTrim p with
            | nil => exact False.elim (hp hpl)
            | cons _ _ => simp
          by_cases hb : b = 0 <;> simp [hb] at hlt
        · rw [polyTrim_cons_ne a p hp, polyTrim_cons_ne b q' hq] at hlt
          have hlt' : (polyTrim p).length < (polyTrim q').length := by
            simp only [List.length_cons] at hlt; omega
          rcases ih q' hlt' with ⟨hlen, hlead⟩
          have hne : polyTrim (polyAdd p q') ≠ [] := by
            intro h0
            rw [h0] at hlen
            simp only [List.length_nil] at hlen
            exact hq (List.eq_nil_of_length_eq_zero hlen.symm)
          simp only [polyAdd]
          constructor
          · rw [polyTrim_cons_ne (a + b) (polyAdd p q') hne, polyTrim_cons_ne b q' hq]
            simp only [List.length_cons, hlen]
          · rw [polyLead_cons_of_ne (a + b) (polyAdd p q') hne, polyLead_cons_of_ne b q' hq, hlead]

private lemma polyMul_len_lead {k : Type} [Field k] [DecidableEq k] (p q : Poly k)
    (hp : polyTrim p ≠ []) (hq : polyTrim q ≠ []) :
    polyTrim (polyMul p q) ≠ [] ∧
      (polyTrim (polyMul p q)).length = (polyTrim p).length + (polyTrim q).length - 1 ∧
      polyLead (polyMul p q) = polyLead p * polyLead q := by
  induction p with
  | nil => exact False.elim (hp rfl)
  | cons a p ih =>
    by_cases hp' : polyTrim p = []
    · rw [polyTrim_cons_zero a p hp'] at hp
      have ha : a ≠ 0 := by intro h; simp [h] at hp
      have hmul_p : polyTrim (polyMul p q) = [] := by
        clear hp ha ih
        induction p with
        | nil => rfl
        | cons c l ihl =>
          have hparts : polyTrim l = [] ∧ c = 0 := by
            by_cases hl : polyTrim l = []
            · rw [polyTrim_cons_zero c l hl] at hp'
              by_cases hc : c = 0
              · exact ⟨hl, hc⟩
              · simp [hc] at hp'
            · rw [polyTrim_cons_ne c l hl] at hp'; simp at hp'
          rcases hparts with ⟨hl, rfl⟩
          simp only [polyMul]
          rw [polyAdd_trim_nil_left (polyScale 0 q) (0 :: polyMul l q) (polyScale_zero_trim q)]
          rw [polyTrim_cons_zero 0 (polyMul l q) (ihl hl), if_pos rfl]
      have hshift : polyTrim (0 :: polyMul p q) = [] := by
        rw [polyTrim_cons_zero 0 (polyMul p q) hmul_p, if_pos rfl]
      have htrim : polyTrim (polyMul (a :: p) q) = polyScale a (polyTrim q) := by
        simp only [polyMul]
        rw [polyAdd_trim_nil_right (polyScale a q) (0 :: polyMul p q) hshift,
            polyTrim_scale a q ha]
      have hne : polyTrim (polyMul (a :: p) q) ≠ [] := by
        rw [htrim]
        cases hql : polyTrim q with
        | nil => exact False.elim (hq hql)
        | cons _ _ => simp [polyScale]
      have hlen : (polyTrim (polyMul (a :: p) q)).length =
          (polyTrim (a :: p)).length + (polyTrim q).length - 1 := by
        rw [htrim, polyScale_len, polyTrim_cons_zero a p hp', if_neg ha]
        simp
      have hlead : polyLead (polyMul (a :: p) q) = polyLead (a :: p) * polyLead q := by
        have h1 : polyLead (polyMul (a :: p) q) = polyLead (polyScale a q) := by
          apply polyLead_of_trim_eq
          rw [htrim, polyTrim_scale a q ha]
        rw [h1, polyLead_scale a q ha]
        have h2 : polyLead (a :: p) = a := by
          simp [polyLead, polyTrim_cons_zero a p hp', ha]
        rw [h2]
      exact ⟨hne, hlen, hlead⟩
    · rcases ih hp' with ⟨hne_p, hlen_p, hlead_p⟩
      have hshift_trim : polyTrim (0 :: polyMul p q) = 0 :: polyTrim (polyMul p q) :=
        polyTrim_cons_ne 0 (polyMul p q) hne_p
      have hp_pos : 1 ≤ (polyTrim p).length := by
        cases hpl : polyTrim p with
        | nil => exact False.elim (hp' hpl)
        | cons _ _ => simp
      have hq_pos : 1 ≤ (polyTrim q).length := by
        cases hql : polyTrim q with
        | nil => exact False.elim (hq hql)
        | cons _ _ => simp
      have hsc_le : (polyTrim (polyScale a q)).length ≤ (polyTrim q).length := by
        by_cases ha : a = 0
        · subst ha; rw [polyScale_zero_trim]; simp
        · rw [polyTrim_scale a q ha, polyScale_len]; exact Nat.le_refl _
      have hlt : (polyTrim (polyScale a q)).length < (polyTrim (0 :: polyMul p q)).length := by
        rw [hshift_trim, List.length_cons, hlen_p]
        omega
      rcases polyAdd_dom_right (polyScale a q) (0 :: polyMul p q) hlt with ⟨hlen, hlead⟩
      simp only [polyMul]
      have hlen' : (polyTrim (polyAdd (polyScale a q) (0 :: polyMul p q))).length =
          (polyTrim (a :: p)).length + (polyTrim q).length - 1 := by
        rw [hlen, hshift_trim, List.length_cons, hlen_p, polyTrim_cons_ne a p hp', List.length_cons]
        omega
      have hne' : polyTrim (polyAdd (polyScale a q) (0 :: polyMul p q)) ≠ [] := by
        intro h0
        rw [h0] at hlen'
        simp only [List.length_nil] at hlen'
        rw [polyTrim_cons_ne a p hp', List.length_cons] at hlen'
        omega
      have hlead' : polyLead (polyAdd (polyScale a q) (0 :: polyMul p q)) =
          polyLead (a :: p) * polyLead q := by
        rw [hlead, polyLead_cons_of_ne 0 (polyMul p q) hne_p, hlead_p,
            polyLead_cons_of_ne a p hp']
      exact ⟨hne', hlen', hlead'⟩

private lemma polyDeg_mul {k : Type} [Field k] [DecidableEq k] (p q : Poly k)
    (hp : polyTrim p ≠ []) (hq : polyTrim q ≠ []) :
    polyDeg (polyMul p q) = polyDeg p + polyDeg q := by
  rcases polyMul_len_lead p q hp hq with ⟨_, hlen, _⟩
  have hp_pos : 1 ≤ (polyTrim p).length := by
    cases h : polyTrim p with
    | nil => exact False.elim (hp h)
    | cons _ _ => simp
  have hq_pos : 1 ≤ (polyTrim q).length := by
    cases h : polyTrim q with
    | nil => exact False.elim (hq h)
    | cons _ _ => simp
  simp only [polyDeg, hlen]
  omega

private lemma polyMul_trim_nil_left {k : Type} [Field k] [DecidableEq k] (p q : Poly k)
    (hp : polyTrim p = []) : polyTrim (polyMul p q) = [] := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    have hparts : polyTrim l = [] ∧ a = 0 := by
      by_cases hl : polyTrim l = []
      · rw [polyTrim_cons_zero a l hl] at hp
        by_cases ha : a = 0
        · exact ⟨hl, ha⟩
        · simp [ha] at hp
      · rw [polyTrim_cons_ne a l hl] at hp; simp at hp
    rcases hparts with ⟨hl, rfl⟩
    simp only [polyMul]
    rw [polyAdd_trim_nil_left (polyScale 0 q) (0 :: polyMul l q) (polyScale_zero_trim q)]
    rw [polyTrim_cons_zero 0 (polyMul l q) (ih hl), if_pos rfl]

private lemma polyMul_trim_nil_right {k : Type} [Field k] [DecidableEq k] (p q : Poly k)
    (hq : polyTrim q = []) : polyTrim (polyMul p q) = [] := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp only [polyMul]
    have hsc : polyTrim (polyScale a q) = [] := by
      by_cases ha : a = 0
      · subst ha; exact polyScale_zero_trim q
      · rw [polyTrim_scale a q ha, hq]; rfl
    rw [polyAdd_trim_nil_left (polyScale a q) (0 :: polyMul l q) hsc]
    rw [polyTrim_cons_zero 0 (polyMul l q) ih, if_pos rfl]

private lemma polyScale_add {k : Type} [Field k] (c : k) (p q : Poly k) :
    polyScale c (polyAdd p q) = polyAdd (polyScale c p) (polyScale c q) := by
  induction p generalizing q with
  | nil => simp [polyScale, polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyScale, polyAdd]
    | cons b q => simp [polyScale, polyAdd, mul_add, ih]

private lemma polyMul_scale_left {k : Type} [Field k] (c : k) (p q : Poly k) :
    polyMul (polyScale c p) q = polyScale c (polyMul p q) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyScale, polyMul, polyScale_add, ih, polyScale_scale, mul_zero]

private lemma polyMul_scale_right {k : Type} [Field k] (c : k) (p q : Poly k) :
    polyMul p (polyScale c q) = polyScale c (polyMul p q) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyMul, polyScale_add, ih, polyScale_scale, polyScale, mul_zero, mul_comm a c]

private lemma polyMul_one_right {k : Type} [Field k] [DecidableEq k] (p : Poly k) :
    polyTrim (polyMul p [1]) = polyTrim p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp only [polyMul, polyScale, mul_one, polyAdd, add_zero]
    by_cases hl : polyTrim l = []
    · have hmul : polyTrim (polyMul l [1]) = [] := by rw [ih, hl]
      rw [polyTrim_cons_zero a (polyMul l [1]) hmul, polyTrim_cons_zero a l hl]
    · have hmul : polyTrim (polyMul l [1]) ≠ [] := by rw [ih]; exact hl
      rw [polyTrim_cons_ne a (polyMul l [1]) hmul, polyTrim_cons_ne a l hl, ih]

private lemma polyTrim_mul_left {k : Type} [Field k] [DecidableEq k] (p q : Poly k) :
    polyTrim (polyMul (polyTrim p) q) = polyTrim (polyMul p q) := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    by_cases hl : polyTrim l = []
    · rw [polyTrim_cons_zero a l hl]
      have hml : polyTrim (polyMul l q) = [] := polyMul_trim_nil_left l q hl
      have hsh : polyTrim (0 :: polyMul l q) = [] := by
        rw [polyTrim_cons_zero 0 (polyMul l q) hml, if_pos rfl]
      by_cases ha : a = 0
      · subst ha
        rw [if_pos rfl]
        simp only [polyMul]
        rw [polyAdd_trim_nil_left (polyScale 0 q) (0 :: polyMul l q) (polyScale_zero_trim q), hsh]
        rfl
      · rw [if_neg ha]
        simp only [polyMul]
        rw [polyAdd_trim_nil_right (polyScale a q) (0 :: polyMul l q) hsh,
            polyAdd_trim_nil_right (polyScale a q) [0] (by simp [polyTrim])]
    · rw [polyTrim_cons_ne a l hl]
      simp only [polyMul]
      rw [polyTrim_add_eq (polyScale a q) (0 :: polyMul (polyTrim l) q),
          polyTrim_add_eq (polyScale a q) (0 :: polyMul l q)]
      have heq : polyTrim (0 :: polyMul (polyTrim l) q) = polyTrim (0 :: polyMul l q) := by
        by_cases hml : polyTrim (polyMul l q) = []
        · have hml' : polyTrim (polyMul (polyTrim l) q) = [] := by rw [ih, hml]
          rw [polyTrim_cons_zero 0 _ hml', polyTrim_cons_zero 0 _ hml]
        · have hml' : polyTrim (polyMul (polyTrim l) q) ≠ [] := by rw [ih]; exact hml
          rw [polyTrim_cons_ne 0 _ hml', polyTrim_cons_ne 0 _ hml, ih]
      rw [heq]

private lemma polyTrim_mul_right {k : Type} [Field k] [DecidableEq k] (p q : Poly k) :
    polyTrim (polyMul p (polyTrim q)) = polyTrim (polyMul p q) := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp only [polyMul]
    rw [polyTrim_add_eq (polyScale a (polyTrim q)) (0 :: polyMul l (polyTrim q)),
        polyTrim_add_eq (polyScale a q) (0 :: polyMul l q)]
    have hsc : polyTrim (polyScale a (polyTrim q)) = polyTrim (polyScale a q) := by
      by_cases ha : a = 0
      · subst ha; rw [polyScale_zero_trim, polyScale_zero_trim]
      · rw [polyTrim_scale a (polyTrim q) ha, polyTrim_scale a q ha, polyTrim_idem]
    have hsh : polyTrim (0 :: polyMul l (polyTrim q)) = polyTrim (0 :: polyMul l q) := by
      by_cases hml : polyTrim (polyMul l q) = []
      · have hml' : polyTrim (polyMul l (polyTrim q)) = [] := by rw [ih, hml]
        rw [polyTrim_cons_zero 0 _ hml', polyTrim_cons_zero 0 _ hml]
      · have hml' : polyTrim (polyMul l (polyTrim q)) ≠ [] := by rw [ih]; exact hml
        rw [polyTrim_cons_ne 0 _ hml', polyTrim_cons_ne 0 _ hml, ih]
    rw [hsc, hsh]

private lemma polyAdd_assoc {k : Type} [Field k] (p q r : Poly k) :
    polyAdd (polyAdd p q) r = polyAdd p (polyAdd q r) := by
  induction p generalizing q r with
  | nil => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b q =>
      cases r with
      | nil => simp [polyAdd]
      | cons c r => simp [polyAdd, add_assoc, ih]

private lemma polyMul_add_left {k : Type} [Field k] [DecidableEq k] (p q r : Poly k) :
    polyTrim (polyMul (polyAdd p q) r) = polyTrim (polyAdd (polyMul p r) (polyMul q r)) := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyMul]
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [polyAdd, polyMul]
      rw [polyAdd_trim_nil_right _ [] rfl]
    | cons b q =>
      simp only [polyAdd, polyMul]
      have hsc : polyScale (a + b) r = polyAdd (polyScale a r) (polyScale b r) := by
        clear ih
        induction r with
        | nil => rfl
        | cons x xs ihr => simp [polyScale, polyAdd, add_mul, ihr]
      rw [hsc]
      have hsh : polyTrim (0 :: polyMul (polyAdd p q) r) =
          polyTrim (polyAdd (0 :: polyMul p r) (0 :: polyMul q r)) := by
        simp only [polyAdd, add_zero]
        by_cases h0 : polyTrim (polyAdd (polyMul p r) (polyMul q r)) = []
        · have h0' : polyTrim (polyMul (polyAdd p q) r) = [] := by rw [ih q, h0]
          rw [polyTrim_cons_zero 0 _ h0', polyTrim_cons_zero 0 _ h0]
        · have h0' : polyTrim (polyMul (polyAdd p q) r) ≠ [] := by rw [ih q]; exact h0
          rw [polyTrim_cons_ne 0 _ h0', polyTrim_cons_ne 0 _ h0, ih q]
      have hcomm : ∀ u v : Poly k, polyAdd u v = polyAdd v u := by
        intro u v
        induction u generalizing v with
        | nil => cases v <;> rfl
        | cons x xs ihu =>
          cases v with
          | nil => rfl
          | cons y ys => simp [polyAdd, add_comm, ihu]
      calc
        polyTrim (polyAdd (polyAdd (polyScale a r) (polyScale b r)) (0 :: polyMul (polyAdd p q) r))
            = polyTrim (polyAdd (polyTrim (polyAdd (polyScale a r) (polyScale b r)))
                (polyTrim (0 :: polyMul (polyAdd p q) r))) := polyTrim_add_eq _ _
        _ = polyTrim (polyAdd (polyTrim (polyAdd (polyScale a r) (polyScale b r)))
                (polyTrim (polyAdd (0 :: polyMul p r) (0 :: polyMul q r)))) := by rw [hsh]
        _ = polyTrim (polyAdd (polyAdd (polyScale a r) (polyScale b r))
                (polyAdd (0 :: polyMul p r) (0 :: polyMul q r))) := (polyTrim_add_eq _ _).symm
        _ = polyTrim (polyAdd (polyAdd (polyScale a r) (0 :: polyMul p r))
                (polyAdd (polyScale b r) (0 :: polyMul q r))) := by
              congr 1
              rw [polyAdd_assoc, ← polyAdd_assoc (polyScale b r),
                  hcomm (polyScale b r) (0 :: polyMul p r), polyAdd_assoc, ← polyAdd_assoc]

private lemma polyMul_assoc_trim {k : Type} [Field k] [DecidableEq k] (p q r : Poly k) :
    polyTrim (polyMul (polyMul p q) r) = polyTrim (polyMul p (polyMul q r)) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyMul]
    rw [polyMul_add_left, polyMul_scale_left]
    have h0 : polyMul (0 :: polyMul p q) r = polyAdd (polyScale 0 r) (0 :: polyMul (polyMul p q) r) := rfl
    rw [polyTrim_add_eq _ (polyMul (0 :: polyMul p q) r), h0,
        polyAdd_trim_nil_left (polyScale 0 r) _ (polyScale_zero_trim r)]
    have hsh : polyTrim (0 :: polyMul (polyMul p q) r) = polyTrim (0 :: polyMul p (polyMul q r)) := by
      by_cases hml : polyTrim (polyMul p (polyMul q r)) = []
      · have hml' : polyTrim (polyMul (polyMul p q) r) = [] := by rw [ih, hml]
        rw [polyTrim_cons_zero 0 _ hml', polyTrim_cons_zero 0 _ hml]
      · have hml' : polyTrim (polyMul (polyMul p q) r) ≠ [] := by rw [ih]; exact hml
        rw [polyTrim_cons_ne 0 _ hml', polyTrim_cons_ne 0 _ hml, ih]
    rw [hsh, ← polyTrim_add_eq]

private lemma polyProd_append_trim {k : Type} [Field k] [DecidableEq k] (ps₁ ps₂ : List (Poly k)) :
    polyTrim (polyProd (ps₁ ++ ps₂)) = polyTrim (polyMul (polyProd ps₁) (polyProd ps₂)) := by
  induction ps₁ with
  | nil =>
    simp only [List.nil_append, polyProd, polyMul, polyScale_one]
    rw [polyAdd_trim_nil_right (polyProd ps₂) [0] (by simp [polyTrim])]
  | cons p ps₁ ih =>
    simp only [List.cons_append, polyProd]
    rw [← polyTrim_mul_right, ih, polyTrim_mul_right, polyMul_assoc_trim]

private lemma natListSum_append (l₁ l₂ : List Nat) :
    natListSum (l₁ ++ l₂) = natListSum l₁ + natListSum l₂ := by
  induction l₁ with
  | nil => simp [natListSum]
  | cons a l₁ ih => simp [natListSum, ih, Nat.add_assoc]

private lemma polyProd_deg_ne {k : Type} [Field k] [DecidableEq k] (ps : List (Poly k))
    (h : ∀ p ∈ ps, polyTrim p ≠ []) :
    polyTrim (polyProd ps) ≠ [] ∧ polyDeg (polyProd ps) = natListSum (ps.map polyDeg) := by
  induction ps with
  | nil =>
    have h1 : polyTrim ([1] : Poly k) = [1] := by
      simp [polyTrim, fld_one_ne_zero]
    constructor
    · simp [polyProd, h1]
    · simp [polyProd, polyDeg, h1, natListSum]
  | cons p ps ih =>
    rcases ih (fun q hq => h q (List.mem_cons_of_mem p hq)) with ⟨hne, hdeg⟩
    have hp : polyTrim p ≠ [] := h p (by simp)
    refine ⟨(polyMul_len_lead p (polyProd ps) hp hne).1, ?_⟩
    simp only [polyProd, List.map_cons, natListSum]
    rw [polyDeg_mul p (polyProd ps) hp hne, hdeg]

private lemma polyIsIrred_scale {k : Type} [Field k] [DecidableEq k] {c : k} {p : Poly k}
    (hc : c ≠ 0) (hp : polyIsIrred p) : polyIsIrred (polyScale c p) := by
  refine ⟨by rw [polyDeg_scale c p hc]; exact hp.1, ?_⟩
  intro a b hab
  have h1 : polyTrim (polyMul (polyScale c⁻¹ a) b) = polyTrim p := by
    rw [polyMul_scale_left, polyTrim_scale c⁻¹ (polyMul a b) (fld_inv_ne_zero hc), hab,
        ← polyTrim_scale c⁻¹ (polyScale c p) (fld_inv_ne_zero hc), polyScale_scale,
        fld_inv_mul_cancel hc, polyScale_one]
  rcases hp.2 (polyScale c⁻¹ a) b h1 with ha | hb
  · left; rw [polyDeg_scale c⁻¹ a (fld_inv_ne_zero hc)] at ha; exact ha
  · exact Or.inr hb

private lemma poly_exists_factorization {k : Type} [Field k] [DecidableEq k] :
    ∀ (d : Nat) (f : Poly k), polyDeg f ≤ d → polyTrim f ≠ [] →
      ∃ (c : k) (ps : List (Poly k)),
        c ≠ 0 ∧ (∀ p ∈ ps, polyIsMonic p ∧ polyIsIrred p) ∧
        polyTrim f = polyTrim (polyScale c (polyProd ps)) ∧
        natListSum (ps.map polyDeg) = polyDeg f := by
  intro d
  induction d with
  | zero =>
    intro f hdeg hne
    have hlen : (polyTrim f).length = 1 := by
      simp only [polyDeg] at hdeg
      cases h : polyTrim f with
      | nil => exact False.elim (hne h)
      | cons a l =>
        simp only [h, List.length_cons] at hdeg ⊢
        omega
    cases h : polyTrim f with
    | nil => exact False.elim (hne h)
    | cons a l =>
      have hl : l = [] := by
        rw [h] at hlen
        simp only [List.length_cons] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hl
      have ha : a ≠ 0 := by
        have hlead := polyLead_ne_zero_of_trim_ne f hne
        simp only [polyLead, h, List.reverse_singleton] at hlead
        exact hlead
      refine ⟨a, [], ha, by simp, ?_, ?_⟩
      · simp [polyProd, polyScale, mul_one, polyTrim, ha]
      · simp [natListSum, polyDeg, h]
  | succ d ih =>
    intro f hdeg hne
    by_cases hd0 : polyDeg f ≤ d
    · exact ih f hd0 hne
    · have hdeg_eq : polyDeg f = d + 1 := by omega
      by_cases hirr : polyIsIrred f
      · let c := polyLead f
        have hc : c ≠ 0 := polyLead_ne_zero_of_trim_ne f hne
        let p := polyScale c⁻¹ f
        have hp_trim : polyTrim p = polyScale c⁻¹ (polyTrim f) :=
          polyTrim_scale c⁻¹ f (fld_inv_ne_zero hc)
        have hp_ne : polyTrim p ≠ [] := by
          rw [hp_trim]
          cases h : polyTrim f with
          | nil => exact False.elim (hne h)
          | cons _ _ => simp [polyScale]
        have hp_monic : polyIsMonic p := by
          refine ⟨hp_ne, ?_⟩
          rw [polyLead_scale c⁻¹ f (fld_inv_ne_zero hc)]
          exact fld_inv_mul_cancel hc
        have hp_irred : polyIsIrred p := polyIsIrred_scale (fld_inv_ne_zero hc) hirr
        refine ⟨c, [p], hc, ?_, ?_, ?_⟩
        · intro q hq
          simp only [List.mem_singleton] at hq
          subst hq
          exact ⟨hp_monic, hp_irred⟩
        · simp only [polyProd]
          rw [polyTrim_scale c (polyMul p [1]) hc, polyMul_one_right,
              ← polyTrim_scale c p hc, polyScale_scale, fld_mul_inv_cancel hc, polyScale_one]
        · simp only [List.map_cons, List.map_nil, natListSum, Nat.add_zero]
          exact polyDeg_scale c⁻¹ f (fld_inv_ne_zero hc)
      · have hnot : ¬ ∀ a b : Poly k, polyTrim (polyMul a b) = polyTrim f →
            polyDeg a = 0 ∨ polyDeg b = 0 := by
          intro hall
          exact hirr ⟨by omega, hall⟩
        have hex : ∃ a b : Poly k, polyTrim (polyMul a b) = polyTrim f ∧
            polyDeg a ≠ 0 ∧ polyDeg b ≠ 0 := by
          apply Classical.byContradiction
          intro hno
          apply hnot
          intro a b hab
          apply Classical.byContradiction
          intro hboth
          apply hno
          refine ⟨a, b, hab, ?_, ?_⟩
          · intro ha; exact hboth (Or.inl ha)
          · intro hb; exact hboth (Or.inr hb)
        rcases hex with ⟨a, b, hab, ha0, hb0⟩
        have ha_ne : polyTrim a ≠ [] := by
          intro h; rw [polyMul_trim_nil_left a b h] at hab; exact hne hab.symm
        have hb_ne : polyTrim b ≠ [] := by
          intro h; rw [polyMul_trim_nil_right a b h] at hab; exact hne hab.symm
        have hsum : polyDeg a + polyDeg b = polyDeg f := by
          rw [← polyDeg_mul a b ha_ne hb_ne, polyDeg_of_trim_eq hab]
        have ha_le : polyDeg a ≤ d := by omega
        have hb_le : polyDeg b ≤ d := by omega
        rcases ih a ha_le ha_ne with ⟨ca, psa, hca, hpsa, hfa, hda⟩
        rcases ih b hb_le hb_ne with ⟨cb, psb, hcb, hpsb, hfb, hdb⟩
        have hcab : ca * cb ≠ 0 := by
          intro h0
          have h1 : ca⁻¹ * (ca * cb) = ca⁻¹ * 0 := congrArg (ca⁻¹ * ·) h0
          rw [← mul_assoc, fld_inv_mul_cancel hca, one_mul, mul_zero] at h1
          exact hcb h1
        refine ⟨ca * cb, psa ++ psb, hcab, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact hpsa p h1
          · exact hpsb p h2
        · calc
            polyTrim f = polyTrim (polyMul a b) := hab.symm
            _ = polyTrim (polyMul (polyTrim a) (polyTrim b)) := by
                  rw [polyTrim_mul_left, polyTrim_mul_right]
            _ = polyTrim (polyMul (polyTrim (polyScale ca (polyProd psa)))
                                  (polyTrim (polyScale cb (polyProd psb)))) := by rw [hfa, hfb]
            _ = polyTrim (polyMul (polyScale ca (polyProd psa))
                                  (polyScale cb (polyProd psb))) := by
                  rw [polyTrim_mul_left, polyTrim_mul_right]
            _ = polyTrim (polyScale (ca * cb) (polyMul (polyProd psa) (polyProd psb))) := by
                  rw [polyMul_scale_left, polyMul_scale_right, polyScale_scale]
            _ = polyTrim (polyScale (ca * cb) (polyProd (psa ++ psb))) := by
                  rw [polyTrim_scale (ca * cb) _ hcab, polyTrim_scale (ca * cb) _ hcab,
                      polyProd_append_trim]
        · rw [List.map_append, natListSum_append, hda, hdb, hsum]

private lemma part4_proof :
    ∀ (k : Type) [Field k] [DecidableEq k],
      (∀ f : Poly k, polyTrim f ≠ [] →
         ∃ (c : k) (ps : List (Poly k)),
           c ≠ 0 ∧ (∀ p ∈ ps, polyIsMonic p ∧ polyIsIrred p) ∧
           polyTrim f = polyTrim (polyScale c (polyProd ps)) ∧
           natListSum (ps.map polyDeg) = polyDeg f) ∧
      (∀ (f g : Poly k) (cf cg : k) (psf psg : List (Poly k)),
         cf ≠ 0 → cg ≠ 0 →
         (∀ p ∈ psf, polyIsMonic p ∧ polyIsIrred p) →
         (∀ q ∈ psg, polyIsMonic q ∧ polyIsIrred q) →
         polyTrim f = polyTrim (polyScale cf (polyProd psf)) →
         polyTrim g = polyTrim (polyScale cg (polyProd psg)) →
         ((natListSum (psf.map polyDeg) : Int) - (natListSum (psg.map polyDeg) : Int)) +
           ((polyDeg g : Int) - (polyDeg f : Int)) = 0) ∧
      (polyIsMonic ([0, 1] : Poly k) ∧ polyIsIrred ([0, 1] : Poly k) ∧
       polyDeg ([0, 1] : Poly k) = 1 ∧
       ((polyDeg ([0, 1] : Poly k) : Int) - ((polyDeg ([1] : Poly k) : Int) - (polyDeg ([0, 1] : Poly k) : Int)) = 2) ∧
       ∀ m : Nat, 3 ≤ m → 2 % m ≠ 0) := by
  intro k _ _
  refine ⟨fun f hf => poly_exists_factorization (polyDeg f) f (Nat.le_refl _) hf, ?_, ?_⟩
  · intro f g cf cg psf psg hcf hcg hpsf hpsg hf hg
    have hdf : polyDeg f = natListSum (psf.map polyDeg) := by
      rw [polyDeg_of_trim_eq hf, polyDeg_scale cf (polyProd psf) hcf,
          (polyProd_deg_ne psf (fun p hp => (hpsf p hp).1.1)).2]
    have hdg : polyDeg g = natListSum (psg.map polyDeg) := by
      rw [polyDeg_of_trim_eq hg, polyDeg_scale cg (polyProd psg) hcg,
          (polyProd_deg_ne psg (fun q hq => (hpsg q hq).1.1)).2]
    omega
  · have ht_trim : polyTrim ([0, 1] : Poly k) = [0, 1] := by
      simp [polyTrim, fld_one_ne_zero]
    have h1_trim : polyTrim ([1] : Poly k) = [1] := by
      simp [polyTrim, fld_one_ne_zero]
    have ht_deg : polyDeg ([0, 1] : Poly k) = 1 := by
      simp [polyDeg, ht_trim]
    have h1_deg : polyDeg ([1] : Poly k) = 0 := by
      simp [polyDeg, h1_trim]
    have ht_monic : polyIsMonic ([0, 1] : Poly k) := by
      refine ⟨by rw [ht_trim]; simp, ?_⟩
      simp [polyLead, ht_trim]
    have ht_irred : polyIsIrred ([0, 1] : Poly k) := by
      refine ⟨by omega, ?_⟩
      intro a b hab
      have ha_ne : polyTrim a ≠ [] := by
        intro h; rw [polyMul_trim_nil_left a b h, ht_trim] at hab; simp at hab
      have hb_ne : polyTrim b ≠ [] := by
        intro h; rw [polyMul_trim_nil_right a b h, ht_trim] at hab; simp at hab
      have hsum : polyDeg a + polyDeg b = 1 := by
        rw [← polyDeg_mul a b ha_ne hb_ne, polyDeg_of_trim_eq hab, ht_deg]
      omega
    refine ⟨ht_monic, ht_irred, ht_deg, by omega, ?_⟩
    intro m hm
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## Section 6: Part 5 — Profinite Completion `Z -> Z_hat` -/

private lemma zHat_ext {x y : ZHat} (h : ∀ m (hm : 0 < m), x.val m hm = y.val m hm) : x = y := by
  cases x; cases y
  simp only [ZHat.mk.injEq]
  funext m hm
  exact h m hm

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private def factSum : Nat → Nat
  | 0 => 0
  | n + 1 => factSum n + fact (n + 1)

private lemma fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [fact]; exact Nat.mul_pos (Nat.succ_pos n) ih

private lemma dvd_fact {d n : Nat} (hd : 0 < d) (h : d ≤ n) : d ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hdn : d ≤ n
    · exact Nat.dvd_trans (ih hdn) (Nat.dvd_mul_left (fact n) (n + 1))
    · have heq : d = n + 1 := by omega
      subst heq
      exact Nat.dvd_mul_right (n + 1) (fact n)

private lemma factSum_mod_eq {d a b : Nat} (hd : 0 < d) (h : d ≤ a) (hab : a ≤ b) :
    factSum b % d = factSum a % d := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    by_cases hba : a ≤ b
    · simp only [factSum]
      have hdvd : d ∣ fact (b + 1) := dvd_fact hd (by omega)
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod, ih hba]
    · have heq : a = b + 1 := by omega
      subst heq; rfl

private lemma factSum_mod_of_dvd {d m : Nat} (hd : 0 < d) (hm : 0 < m) (hdm : d ∣ m) :
    factSum (m - 1) % d = factSum (d - 1) % d := by
  have hle : d ≤ m := Nat.le_of_dvd hm hdm
  by_cases heq : d = m
  · subst heq; rfl
  · have h1 : factSum (m - 1) % d = factSum d % d :=
      factSum_mod_eq hd (Nat.le_refl d) (by omega)
    have h2 : factSum d % d = factSum (d - 1) % d := by
      cases d with
      | zero => omega
      | succ d' =>
        simp only [factSum, Nat.add_sub_cancel]
        have hdvd : (d' + 1) ∣ fact (d' + 1) := dvd_fact (Nat.succ_pos d') (Nat.le_refl _)
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod]
    exact h1.trans h2

private lemma fact_dvd_fact {a b : Nat} (h : a ≤ b) : fact a ∣ fact b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.dvd_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · exact Nat.dvd_trans (ih hab) (Nat.dvd_mul_left (fact b) (b + 1))
    · have : a = b + 1 := by omega
      subst this; exact Nat.dvd_refl _

private lemma factSum_mod_fact {k n : Nat} (h : k ≤ n) :
    factSum n % fact (k + 1) = factSum k % fact (k + 1) := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases hkn : k ≤ n
    · have hstep : factSum (n + 1) = factSum n + fact (n + 1) := rfl
      rw [hstep]
      have hdvd : fact (k + 1) ∣ fact (n + 1) := fact_dvd_fact (by omega)
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod, ih hkn]
    · have : k = n + 1 := by omega
      subst this; rfl

private lemma fact_gt_self (k : Nat) (hk : 2 ≤ k) : k - 1 < fact k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => decide
      | succ k'' =>
        have hprev : k'' + 1 < fact (k'' + 2) := ih (by omega)
        have hmul : 2 * fact (k'' + 2) ≤ (k'' + 3) * fact (k'' + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        change k'' + 2 < (k'' + 3) * fact (k'' + 2)
        omega

private lemma factSum_gt_fact (k : Nat) (hk : 2 ≤ k) : fact k < factSum k := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => omega
    | succ k'' =>
      have hpos : 0 < factSum (k'' + 1) := by
        induction k'' with
        | zero => decide
        | succ m ihm =>
          change 0 < factSum (m + 1) + fact (m + 2)
          omega
      change fact (k'' + 2) < factSum (k'' + 1) + fact (k'' + 2)
      omega

private lemma factSum_lt_mul_fact (k : Nat) (hk : 2 ≤ k) : factSum k < k * fact k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => decide
      | succ k'' =>
        have hprev : factSum (k'' + 2) < (k'' + 2) * fact (k'' + 2) := ih (by omega)
        have hle : (k'' + 2) * fact (k'' + 2) ≤ fact (k'' + 3) := by
          change (k'' + 2) * fact (k'' + 2) ≤ (k'' + 3) * fact (k'' + 2)
          exact Nat.mul_le_mul_right _ (by omega)
        have hmul : 2 * fact (k'' + 3) ≤ (k'' + 3) * fact (k'' + 3) :=
          Nat.mul_le_mul_right _ (by omega)
        change factSum (k'' + 2) + fact (k'' + 3) < (k'' + 3) * fact (k'' + 3)
        omega

private def omegaZHat : ZHat where
  val := fun m _ => factSum (m - 1) % m
  lt_mod := fun m hm => Nat.mod_lt _ hm
  compat := fun d m hd hm hdm => by
    rw [Nat.mod_mod_of_dvd _ hdm, factSum_mod_of_dvd hd hm hdm]

private lemma part5_proof :
    (∀ a b : Int, zToZHat (a + b) = zHatAdd (zToZHat a) (zToZHat b)) ∧
    (∀ a b : Int, zToZHat a = zToZHat b → a = b) ∧
    (∀ (x : ZHat) (m : Nat) (hm : 0 < m), ∃ n : Int, (zToZHat n).val m hm = x.val m hm) ∧
    (∃ ω : ZHat, ∀ n : Int, zToZHat n ≠ ω) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    apply zHat_ext
    intro m hm
    simp only [zToZHat, zHatAdd]
    have hm' : (0 : Int) < (m : Int) := by omega
    have hnn_a : 0 ≤ a % (m : Int) := Int.emod_nonneg a (Int.ne_of_gt hm')
    have hnn_b : 0 ≤ b % (m : Int) := Int.emod_nonneg b (Int.ne_of_gt hm')
    have hnn_ab : 0 ≤ (a + b) % (m : Int) := Int.emod_nonneg (a + b) (Int.ne_of_gt hm')
    have h1 : ((a % (m : Int)).toNat : Int) = a % (m : Int) := Int.toNat_of_nonneg hnn_a
    have h2 : ((b % (m : Int)).toNat : Int) = b % (m : Int) := Int.toNat_of_nonneg hnn_b
    have h3 : (((a + b) % (m : Int)).toNat : Int) = (a + b) % (m : Int) := Int.toNat_of_nonneg hnn_ab
    have hcast : ((((a % (m : Int)).toNat + (b % (m : Int)).toNat) % m : Nat) : Int) =
        (((a + b) % (m : Int)).toNat : Int) := by
      rw [Int.natCast_emod, Int.natCast_add, h1, h2, h3, ← Int.add_emod]
    exact (Int.ofNat.inj hcast).symm
  · intro a b hab
    let m := a.natAbs + b.natAbs + 1
    have hm : 0 < m := by omega
    have hval := congrArg (fun z : ZHat => z.val m hm) hab
    simp only [zToZHat] at hval
    have hm' : (0 : Int) < (m : Int) := by omega
    have hnn_a : 0 ≤ a % (m : Int) := Int.emod_nonneg a (Int.ne_of_gt hm')
    have hnn_b : 0 ≤ b % (m : Int) := Int.emod_nonneg b (Int.ne_of_gt hm')
    have hmod : a % (m : Int) = b % (m : Int) := by omega
    have hdiv : (m : Int) ∣ (a - b) := by
      have hsub : (a - b) % (m : Int) = 0 := by
        rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod]
      exact Int.dvd_of_emod_eq_zero hsub
    rcases hdiv with ⟨q, hq⟩
    have hbound : -(m : Int) < a - b ∧ a - b < (m : Int) := by omega
    have hq0 : q = 0 := by
      by_cases hqp : 1 ≤ q
      · have : (m : Int) ≤ (m : Int) * q := by
          have := Int.mul_le_mul_of_nonneg_left hqp (by omega : (0 : Int) ≤ (m : Int))
          simpa using this
        omega
      · by_cases hqn : q ≤ -1
        · have : (m : Int) * q ≤ -(m : Int) := by
            have := Int.mul_le_mul_of_nonneg_left hqn (by omega : (0 : Int) ≤ (m : Int))
            simpa using this
          omega
        · omega
    rw [hq0, Int.mul_zero] at hq
    omega
  · intro x m hm
    refine ⟨(x.val m hm : Int), ?_⟩
    simp only [zToZHat]
    have hlt := x.lt_mod m hm
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rfl
  · refine ⟨omegaZHat, fun n hn => ?_⟩
    let k := n.natAbs + 2
    have hk : 2 ≤ k := by omega
    let m := fact (k + 1)
    have hm : 0 < m := fact_pos (k + 1)
    have hval := congrArg (fun z : ZHat => z.val m hm) hn
    simp only [zToZHat, omegaZHat] at hval
    have hkm : k + 1 ≤ m := by
      have := fact_gt_self (k + 1) (by omega)
      omega
    have hfk : n.natAbs < fact k := by
      have := fact_gt_self k hk
      omega
    have hgt : fact k < factSum k := factSum_gt_fact k hk
    have hlt_mul : factSum k < k * fact k := factSum_lt_mul_fact k hk
    have hsum_add : factSum k + fact k < m := by
      have hmul : m = (k + 1) * fact k := rfl
      have hdist : (k + 1) * fact k = k * fact k + fact k := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have homega : factSum (m - 1) % m = factSum k := by
      have h1 : factSum (m - 1) % m = factSum k % m := factSum_mod_fact (by omega)
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    rw [homega] at hval
    have hm' : (0 : Int) < (m : Int) := by omega
    have hnn : 0 ≤ n % (m : Int) := Int.emod_nonneg n (Int.ne_of_gt hm')
    by_cases hn0 : 0 ≤ n
    · have hmod : n % (m : Int) = n := Int.emod_eq_of_lt hn0 (by omega)
      rw [hmod] at hval
      omega
    · have hmod : n % (m : Int) = n + (m : Int) := by
        have h1 : (n + (m : Int)) % (m : Int) = n % (m : Int) := Int.add_emod_right n (m : Int)
        rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod] at hval
      omega

private theorem main_proof : type_of% @OMA.S_mo_167498.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof, part5_proof⟩

end OMA.S_mo_167498

theorem OMA.solution : type_of% @OMA.S_mo_167498.main :=
  OMA.S_mo_167498.main_proof
