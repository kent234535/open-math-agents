import OMAStatements.S_mo_271788

open OMA.S_mo_271788

private lemma int_add_four (a1 a2 b1 b2 : Int) :
    (a1 + a2) + (b1 + b2) = (a1 + b1) + (a2 + b2) := by
  rw [Int.add_assoc, ← Int.add_assoc a2 b1 b2, Int.add_comm a2 b1,
      Int.add_assoc b1 a2 b2, ← Int.add_assoc]

private lemma sumOverSubsets_congr :
    ∀ (k : Nat) (g₁ g₂ : (Fin k → Bool) → Int),
      (∀ I : Fin k → Bool, g₁ I = g₂ I) →
      sumOverSubsets k g₁ = sumOverSubsets k g₂
  | 0, _, _, h => h (fun i => Fin.elim0 i)
  | k + 1, g₁, g₂, h => by
    dsimp [sumOverSubsets]
    rw [sumOverSubsets_congr k (fun I => g₁ (snocBool I false))
          (fun I => g₂ (snocBool I false)) (fun I => h (snocBool I false)),
        sumOverSubsets_congr k (fun I => g₁ (snocBool I true))
          (fun I => g₂ (snocBool I true)) (fun I => h (snocBool I true))]

private lemma sumOverSubsets_add :
    ∀ (k : Nat) (g₁ g₂ : (Fin k → Bool) → Int),
      sumOverSubsets k (fun I => g₁ I + g₂ I) =
        sumOverSubsets k g₁ + sumOverSubsets k g₂
  | 0, _, _ => rfl
  | k + 1, g₁, g₂ => by
    dsimp [sumOverSubsets]
    rw [sumOverSubsets_add k (fun I => g₁ (snocBool I false)) (fun I => g₂ (snocBool I false)),
        sumOverSubsets_add k (fun I => g₁ (snocBool I true)) (fun I => g₂ (snocBool I true))]
    exact int_add_four _ _ _ _

private lemma sumOverSubsets_smul :
    ∀ (k : Nat) (c : Int) (g : (Fin k → Bool) → Int),
      sumOverSubsets k (fun I => c * g I) = c * sumOverSubsets k g
  | 0, _, _ => rfl
  | k + 1, c, g => by
    dsimp [sumOverSubsets]
    rw [sumOverSubsets_smul k c (fun I => g (snocBool I false)),
        sumOverSubsets_smul k c (fun I => g (snocBool I true)),
        ← Int.mul_add]

private lemma higherSig_decomp (S : HigherSignatureSystem) (k : Nat)
    (M : S.Manifold) (f : S.RefMap (k + 1) M) (x : TorusCohom (k + 1)) :
    S.higherSig M f x =
      S.higherSig M (S.proj f) (evenPart x) +
      S.higherSig (S.cutManifold f) (S.cutMap f) (oddPart x) := by
  dsimp [HigherSignatureSystem.higherSig, sumOverSubsets, evenPart, oddPart]
  rw [sumOverSubsets_congr k
        (fun I => x (snocBool I false) * S.basisHigherSig M f (snocBool I false))
        (fun I => x (snocBool I false) * S.basisHigherSig M (S.proj f) I)
        (fun I => congrArg (x (snocBool I false) * ·) (S.basis_even_proj M f I)),
      sumOverSubsets_congr k
        (fun I => x (snocBool I true) * S.basisHigherSig M f (snocBool I true))
        (fun I => x (snocBool I true) * S.basisHigherSig (S.cutManifold f) (S.cutMap f) I)
        (fun I => congrArg (x (snocBool I true) * ·) (S.basis_odd_cut M f I))]

private lemma higherSig_linear (S : HigherSignatureSystem) (k : Nat)
    (M : S.Manifold) (f : S.RefMap k M) (x y : TorusCohom k) (c : Int) :
    S.higherSig M f (fun I => x I + y I) = S.higherSig M f x + S.higherSig M f y ∧
    S.higherSig M f (fun I => c * x I) = c * S.higherSig M f x := by
  constructor
  · dsimp [HigherSignatureSystem.higherSig]
    rw [sumOverSubsets_congr k
          (fun I => (x I + y I) * S.basisHigherSig M f I)
          (fun I => x I * S.basisHigherSig M f I + y I * S.basisHigherSig M f I)
          (fun I => Int.add_mul (x I) (y I) (S.basisHigherSig M f I))]
    exact sumOverSubsets_add k
      (fun I => x I * S.basisHigherSig M f I)
      (fun I => y I * S.basisHigherSig M f I)
  · dsimp [HigherSignatureSystem.higherSig]
    rw [sumOverSubsets_congr k
          (fun I => c * x I * S.basisHigherSig M f I)
          (fun I => c * (x I * S.basisHigherSig M f I))
          (fun I => Int.mul_assoc c (x I) (S.basisHigherSig M f I))]
    exact sumOverSubsets_smul k c (fun I => x I * S.basisHigherSig M f I)

private lemma novikov_zn (S : HigherSignatureSystem) :
    ∀ (k : Nat) (M M' : S.Manifold)
      (h : S.HomotopyEquiv M' M) (f : S.RefMap k M) (x : TorusCohom k),
      S.higherSig M' (S.comp h f) x = S.higherSig M f x
  | 0, M, M', h, f, x => by
    dsimp [HigherSignatureSystem.higherSig, sumOverSubsets]
    rw [S.basis_zero_eq_signature M' (S.comp h f),
        S.basis_zero_eq_signature M f,
        S.signature_homotopy_invariant h]
  | k + 1, M, M', h, f, x => by
    rw [higherSig_decomp S k M' (S.comp h f) x,
        higherSig_decomp S k M f x,
        S.proj_naturality h f,
        novikov_zn S k M M' h (S.proj f) (evenPart x)]
    rcases S.codim1_splitting h f with ⟨hN, hcut⟩
    rw [hcut, novikov_zn S k (S.cutManifold f) (S.cutManifold (S.comp h f))
          hN (S.cutMap f) (oddPart x)]

theorem OMA.solution : type_of% @OMA.S_mo_271788.main :=
  ⟨higherSig_decomp, higherSig_linear, novikov_zn⟩
