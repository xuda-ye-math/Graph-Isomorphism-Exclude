module

public import GIReduce.Algebra.Finite.Cost.Permutation.Derived
public import GIReduce.Algebra.Finite.Cost.Permutation.Paired

@[expose] public section

/-!
# Uniform size bounds for permutation programs
-/

namespace GI.FiniteAlgebra.PermutationProgram

variable {d d' b b' a a' : ℕ}

@[gcongr] theorem orbitUnits_mono (hd : d ≤ d') (ha : a ≤ a') :
    orbitUnits d a ≤ orbitUnits d' a' := by
  unfold orbitUnits orbitRound
  gcongr

@[gcongr] theorem levelUnits_mono (hd : d ≤ d') (hb : b ≤ b') (ha : a ≤ a') :
    levelUnits d b a ≤ levelUnits d' b' a' := by
  unfold levelUnits stabUnits lowerUnits residualUnits repUnits
  gcongr

@[gcongr] theorem strongUnits_mono (hd : d ≤ d') (hb : b ≤ b') (ha : a ≤ a') :
    strongUnits d b a ≤ strongUnits d' b' a' := by
  unfold strongUnits repairUnits reserve
  gcongr

@[gcongr] theorem memberUnits_mono (hd : d ≤ d') (hb : b ≤ b') (ha : a ≤ a') :
    memberUnits d b a ≤ memberUnits d' b' a' := by
  unfold memberUnits stripRate reserve residualUnits repUnits
  gcongr

@[gcongr] theorem pointwiseUnits_mono (hd : d ≤ d') (hb : b ≤ b') (ha : a ≤ a') :
    pointwiseUnits d b a ≤ pointwiseUnits d' b' a' := by
  unfold pointwiseUnits reserve
  gcongr

@[gcongr] theorem recoverUnits_mono (hd : d ≤ d') (hb : b ≤ b') (ha : a ≤ a') :
    recoverUnits d b a ≤ recoverUnits d' b' a' := by
  unfold recoverUnits stripRate reserve residualUnits repUnits
  gcongr

@[gcongr] theorem pairedUnits_mono {e e' c c' : ℕ} (hd : d ≤ d') (he : e ≤ e')
    (hb : b ≤ b') (hc : c ≤ c') (ha : a ≤ a') :
    pairedUnits d e b c a ≤ pairedUnits d' e' b' c' a' := by
  unfold pairedUnits
  gcongr

@[gcongr] theorem normalUnits_mono {k k' : ℕ} (hd : d ≤ d') (hb : b ≤ b')
    (ha : a ≤ a') (hk : k ≤ k') :
    normalUnits d b a k ≤ normalUnits d' b' a' k' := by
  unfold normalUnits normalRate conjugateUnits compressionRate
  gcongr

@[gcongr] theorem derivedUnits_mono {i i' : ℕ} (hd : d ≤ d') (hb : b ≤ b')
    (ha : a ≤ a') (hi : i ≤ i') :
    derivedUnits d b a i ≤ derivedUnits d' b' a' i' := by
  unfold derivedUnits derivedRate compressionRate
  gcongr

end GI.FiniteAlgebra.PermutationProgram
