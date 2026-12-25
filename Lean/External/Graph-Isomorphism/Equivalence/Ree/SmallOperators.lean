module

public import Equivalence.Ree.SmallFrame

@[expose] public section

/-!
# The simple positive operators in type G2

Each nonconstant row uses the root table in the supplied classification.
Long predecessors contribute zero on the short module.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag

namespace Small

variable {K : Type} [Field K] [CharP K 3]

def pos0 (a : K) (v : Fin 7 → K) : Fin 7 → K
  | 1 => v 1 + a * v 2
  | 4 => v 4 + a * v 5
  | j => v j

set_option maxHeartbeats 1200000 in
theorem positive0 (a : K) (u : Fin 7 → K) :
    rep K (xElement (0 : Fin 2) a) u = pos0 a u := by
  obtain ⟨v, rfl⟩ := (frame.read K).surjective u
  funext j
  erw [rep, frame.apply_entry]
  change entry (xOp .G2 K (⟨0, by decide⟩ : Fin Tag.G2.rank) a v.val) (index j) = pos0 a (frame.read K v) j
  fin_cases j <;> simp only [pos0, Frame.read_apply, show frame.index = index from rfl, index, entry]
  · exact edge_zero _ _ _ _ (by decide)
  · exact edge_one _ _ _ _ 1 (by decide) (by decide)
  · exact edge_zero _ _ _ _ (by decide)
  · exact edge_other _ _ _ _ (show (1 : Fin 2) ≠ (0 : Fin 2) from by decide)
  · exact edge_one _ _ _ _ 9 (by decide) (by decide)
  · exact edge_zero _ _ _ _ (by decide)
  · exact edge_zero _ _ _ _ (by decide)

omit [CharP K 3] in
private theorem axis1 (a : K) (v : ReeTag.G2.shortModule K) :
    atRoot (xOp .G2 K (⟨1, by decide⟩ : Fin Tag.G2.rank) a v.val) 1 = atRoot v.val 1 +
      a * (2 * cartanAt v.val (⟨1, by decide⟩ : Fin Tag.G2.rank)) + a ^ 2 * atRoot v.val 5 := by
  erw [edge_pos _ _ _ _ 5 (by decide) (by decide)]
  congr 2
  congr 1
  erw [Fin.sum_univ_two]
  change (↑(1 : ℕ) : K) * cartanAt v.val (⟨0, by decide⟩ : Fin Tag.G2.rank) +
    (↑(2 : ℕ) : K) * cartanAt v.val (⟨1, by decide⟩ : Fin Tag.G2.rank) = _
  erw [long_node_zero v (0 : Fin 2) (show (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) from by decide)]
  simp

def pos1 (a : K) (v : Fin 7 → K) : Fin 7 → K
  | 0 => v 0 + 2 * a * v 1
  | 2 => v 2 + a * (2 * v 3) + a ^ 2 * v 4
  | 3 => v 3 + a * v 4
  | 5 => v 5 + 2 * a * v 6
  | j => v j

set_option maxHeartbeats 1200000 in
theorem positive1 (a : K) (u : Fin 7 → K) :
    rep K (xElement (1 : Fin 2) a) u = pos1 a u := by
  obtain ⟨v, rfl⟩ := (frame.read K).surjective u
  funext j
  erw [rep, frame.apply_entry]
  change entry (xOp .G2 K (⟨1, by decide⟩ : Fin Tag.G2.rank) a v.val) (index j) = pos1 a (frame.read K v) j
  fin_cases j <;> simp only [pos1, Frame.read_apply, show frame.index = index from rfl, index, entry]
  · erw [edge_two _ _ _ _ 4 0 (by decide) (by decide) (by decide),
      long_zero v 0 (by decide), mul_zero, add_zero]; rfl
  · erw [edge_one _ _ _ _ 0 (by decide) (by decide), long_zero v 0 (by decide), mul_zero, add_zero]; rfl
  · exact axis1 a v
  · exact edge_node _ _ _ 5 (by decide)
  · exact edge_neg _ _ _ _ (by decide)
  · erw [edge_two _ _ _ _ 11 6 (by decide) (by decide) (by decide),
      long_zero v 6 (by decide), mul_zero, add_zero]; rfl
  · erw [edge_one _ _ _ _ 6 (by decide) (by decide), long_zero v 6 (by decide), mul_zero, add_zero]; rfl

end Small

end GI.Equivalence.Ree
