module

public import GIReduce.Bound.Height.Pair.Double

@[expose] public section

/-!
# Matching the two quotient values on the fiber product

The left input is the full preimage of the given correlated
coset modulo the new denominator. The right input is the full
preimage of the diagonal. No individual projection of the
correlated coset is substituted for the joint condition.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base)
    (hB : B.group ≤ F.kernel) (z : GeneratorCoset F.Fiber)

def diagonalCoset : GeneratorCoset F.Fiber :=
  ⟨j.cover.generators.map F.diagonal,1⟩

theorem diagonal_iff (x : F.Fiber) :
    x ∈ F.diagonalCoset.solutions ↔ ∃ g, F.diagonal g = x := by
  rw [GeneratorCoset.solutions,diagonalCoset,mem_rightSet,listGroup_map,j.cover.generated,
    Subgroup.map_top,inv_one,mul_one]
  rfl

theorem diagonal_image (p : F.Fiber) :
    F.pairedMap B p ∈ F.pairedMap B '' F.diagonalCoset.solutions ↔
      F.fiberLeft p * (F.fiberRight p)⁻¹ ∈ B.group := by
  have he : F.fiberLeft p * (F.fiberRight p)⁻¹ ∈ B.group ↔
      B.cover.project (F.fiberLeft p) = B.cover.project (F.fiberRight p) := by
    let q : j.cover.group →* B.cover.denote := B.cover.project
    change _ ↔ q (F.fiberLeft p) = q (F.fiberRight p)
    have hk : q (F.fiberLeft p * (F.fiberRight p)⁻¹) = 1 ↔
        F.fiberLeft p * (F.fiberRight p)⁻¹ ∈ B.group := QuotientGroup.eq_one_iff _
    rw [← hk,map_mul,map_inv,mul_inv_eq_one]
  rw [he]
  constructor
  · rintro ⟨y,hy,hp⟩
    obtain ⟨g,rfl⟩ := (F.diagonal_iff y).mp hy
    exact (congrArg Prod.fst hp).symm.trans (congrArg Prod.snd hp)
  intro hp
  exact ⟨_,(F.diagonal_iff _).mpr ⟨F.fiberLeft p,rfl⟩,Prod.ext rfl hp⟩

def pairedInput (hB : B.group ≤ F.kernel) (z : GeneratorCoset F.Fiber) :=
  Adjust.enlarge (F.pairedRels B hB) z

theorem pairedInput_full :
    (F.pairedMap B).ker ≤ listGroup (F.pairedInput B hB z).generators := by
  rw [pairedInput,Adjust.enlarge,listGroup_append,F.pairedRels_eq]
  exact le_sup_right

theorem pairedInput_exact :
    (F.pairedInput B hB z).solutions = F.pairedMap B ⁻¹' (F.pairedMap B '' z.solutions) := by
  rw [pairedInput,Adjust.enlarge_exact _ _ (F.pairedRels_eq B hB),GeneratorCoset.project_correct]

def pairedTarget (z : GeneratorCoset F.Fiber) : Set F.Fiber :=
  {p | F.pairedMap B p ∈ F.pairedMap B '' z.solutions ∧
    F.fiberLeft p * (F.fiberRight p)⁻¹ ∈ B.group}

theorem pairedTarget_eq :
    (F.pairedInput B hB z).solutions ∩ (F.pairedInput B hB F.diagonalCoset).solutions =
      F.pairedTarget B z := by
  rw [F.pairedInput_exact,F.pairedInput_exact]
  exact Set.ext fun p => and_congr_right' (F.diagonal_image B p)

end GI.Faithful.Ordinary.Frame

