import OMAStatements.S_mo_355552

open OMA.S_mo_355552

private theorem charMul_self {m : Nat} (a : Fin m → Bool) :
    charMul a a = charOne m := by
  funext i
  simp only [charMul, charOne]
  cases a i <;> rfl

private theorem charMul_comm {m : Nat} (a b : Fin m → Bool) :
    charMul a b = charMul b a := by
  funext i
  simp only [charMul]
  cases a i <;> cases b i <;> rfl

private theorem charMul_assoc {m : Nat} (a b c : Fin m → Bool) :
    charMul (charMul a b) c = charMul a (charMul b c) := by
  funext i
  simp only [charMul]
  cases a i <;> cases b i <;> cases c i <;> rfl

private theorem charMul_one_left {m : Nat} (a : Fin m → Bool) :
    charMul (charOne m) a = a := by
  funext i
  simp only [charMul, charOne]
  cases a i <;> rfl

private theorem charMul_one_right {m : Nat} (a : Fin m → Bool) :
    charMul a (charOne m) = a := by
  rw [charMul_comm, charMul_one_left]

private theorem generic_implies_arthur_mult {m : Nat} :
    ∀ etas : List (Fin m → Bool), IsGloballyGeneric etas → SatisfiesArthurMult etas
  | [], _ => rfl
  | η :: rest, hGen => by
    have hη : η = charOne m := hGen η (List.mem_cons_self)
    have hRest : IsGloballyGeneric rest :=
      fun x hx => hGen x (List.mem_cons_of_mem η hx)
    have ih : globalProd rest = charOne m := generic_implies_arthur_mult rest hRest
    simp only [SatisfiesArthurMult, globalProd, hη, ih]
    exact charMul_one_left (charOne m)

private theorem part1_group_and_generic (m : Nat) :
    (∀ a : Fin m → Bool, charMul a a = charOne m) ∧
    (∀ a b : Fin m → Bool, charMul a b = charMul b a) ∧
    (∀ a b c : Fin m → Bool, charMul (charMul a b) c = charMul a (charMul b c)) ∧
    (∀ etas : List (Fin m → Bool), IsGloballyGeneric etas → SatisfiesArthurMult etas) :=
  ⟨charMul_self, charMul_comm, charMul_assoc, generic_implies_arthur_mult⟩

private theorem replicate_one_prod (m : Nat) :
    ∀ k : Nat, globalProd (List.replicate k (charOne m)) = charOne m
  | 0 => rfl
  | k + 1 => by
    simp only [List.replicate, globalProd, replicate_one_prod m k]
    exact charMul_one_left (charOne m)

private theorem part2_nongeneric_exists (m n : Nat) (hm : m ≥ 1) (hn : n ≥ 2) :
    ∃ etas : List (Fin m → Bool),
      etas.length = n ∧ SatisfiesArthurMult etas ∧ ¬ IsGloballyGeneric etas := by
  let chi : Fin m → Bool := fun i => i.val == 0
  let tail : List (Fin m → Bool) := List.replicate (n - 2) (charOne m)
  let etas : List (Fin m → Bool) := chi :: chi :: tail
  refine ⟨etas, ?_, ?_, ?_⟩
  · simp only [etas, tail, List.length_cons, List.length_replicate]
    omega
  · simp only [SatisfiesArthurMult, etas, tail, globalProd, replicate_one_prod]
    rw [charMul_one_right, charMul_self]
  · intro hGen
    have hchi : chi = charOne m := hGen chi (List.mem_cons_self)
    have h0 : chi ⟨0, hm⟩ = charOne m ⟨0, hm⟩ := congrFun hchi ⟨0, hm⟩
    simp only [chi, charOne] at h0
    contradiction

private theorem part3_sharp_rigidity :
    (∀ etas : List (Fin 0 → Bool), IsGloballyGeneric etas) ∧
    (∀ (m : Nat) (etas : List (Fin m → Bool)),
      etas.length ≤ 1 → SatisfiesArthurMult etas → IsGloballyGeneric etas) := by
  constructor
  · intro _ η _
    funext i
    exact False.elim (Nat.not_lt_zero i.val i.isLt)
  · intro m etas hlen hMult
    cases etas with
    | nil =>
      intro η hmem
      exact False.elim (List.not_mem_nil hmem)
    | cons a rest =>
      cases rest with
      | nil =>
        intro η hmem
        have ha : a = charOne m := by
          simp only [SatisfiesArthurMult, globalProd] at hMult
          rw [charMul_one_right] at hMult
          exact hMult
        cases List.mem_cons.mp hmem with
        | inl hEq => rw [hEq, ha]
        | inr hNil => exact False.elim (List.not_mem_nil hNil)
      | cons b rest2 =>
        simp only [List.length_cons] at hlen
        omega

private theorem part4_unique_completion (m : Nat) (prefixEtas : List (Fin m → Bool)) :
    SatisfiesArthurMult (globalProd prefixEtas :: prefixEtas) ∧
    (∀ η : Fin m → Bool, SatisfiesArthurMult (η :: prefixEtas) → η = globalProd prefixEtas) := by
  constructor
  · simp only [SatisfiesArthurMult, globalProd]
    exact charMul_self (globalProd prefixEtas)
  · intro η hMult
    simp only [SatisfiesArthurMult, globalProd] at hMult
    calc
      η = charMul η (charOne m) := (charMul_one_right η).symm
      _ = charMul η (charMul (globalProd prefixEtas) (globalProd prefixEtas)) := by
        rw [charMul_self]
      _ = charMul (charMul η (globalProd prefixEtas)) (globalProd prefixEtas) :=
        (charMul_assoc η (globalProd prefixEtas) (globalProd prefixEtas)).symm
      _ = charMul (charOne m) (globalProd prefixEtas) := by rw [hMult]
      _ = globalProd prefixEtas := charMul_one_left (globalProd prefixEtas)

theorem OMA.solution : type_of% @OMA.S_mo_355552.main :=
  ⟨part1_group_and_generic, part2_nongeneric_exists, part3_sharp_rigidity,
   part4_unique_completion⟩
