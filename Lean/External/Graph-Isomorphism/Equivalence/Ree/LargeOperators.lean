module

public import Equivalence.Ree.LargeFrame

@[expose] public section

/-!
# The simple positive operators in type F4

Each nonconstant row uses the root table in the supplied classification.
Long predecessors contribute zero on the short module.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag
open GI.Wilson GI.Wilson.Point

namespace Large

variable {K : Type} [Field K] [CharP K 2]

def pos0 (a : K) (v : Point → K) : Point → K
  | m3 => v m3 + a * v m2
  | p2 => v p2 + a * v p3
  | am3 => v am3 + a * v am2
  | ap2 => v ap2 + a * v ap3
  | bm3 => v bm3 + a * v bm2
  | bp2 => v bp2 + a * v bp3
  | j => v j

set_option maxHeartbeats 1200000 in
theorem positive0 (a : K) (u : Point → K) :
    rep K (xElement (0 : Fin 4) a) u = pos0 a u := by
  obtain ⟨v, rfl⟩ := (frame.read K).surjective u
  funext j
  erw [rep, frame.apply_entry]
  change entry (xOp .F4 K (⟨0, by decide⟩ : Fin Tag.F4.rank) a v.val) (index j) = pos0 a (frame.read K v) j
  cases j <;> simp only [pos0, Frame.read_apply, show frame.index = index from rfl, index, entry]
  case m3 => exact edge_one _ _ _ _ 8 (by decide) (by decide)
  case z => exact edge_other _ _ _ _ (show (2 : Fin 4) ≠ (0 : Fin 4) from by decide)
  case p2 => exact edge_one _ _ _ _ 26 (by decide) (by decide)
  case am3 => exact edge_one _ _ _ _ 25 (by decide) (by decide)
  case az => exact edge_other _ _ _ _ (show (3 : Fin 4) ≠ (0 : Fin 4) from by decide)
  case ap2 => exact edge_one _ _ _ _ 37 (by decide) (by decide)
  case bm3 => exact edge_one _ _ _ _ 17 (by decide) (by decide)
  case bp2 => exact edge_one _ _ _ _ 32 (by decide) (by decide)
  all_goals exact edge_zero _ _ _ _ (by decide)

def pos1 (a : K) (v : Point → K) : Point → K
  | m2 => v m2 + a * v m1
  | p1 => v p1 + a * v p2
  | am4 => v am4 + a * v am3
  | ap3 => v ap3 + a * v ap4
  | bm2 => v bm2 + a * v bp1
  | bm1 => v bm1 + a * v bp2
  | j => v j

set_option maxHeartbeats 1200000 in
theorem positive1 (a : K) (u : Point → K) :
    rep K (xElement (1 : Fin 4) a) u = pos1 a u := by
  obtain ⟨v, rfl⟩ := (frame.read K).surjective u
  funext j
  erw [rep, frame.apply_entry]
  change entry (xOp .F4 K (⟨1, by decide⟩ : Fin Tag.F4.rank) a v.val) (index j) = pos1 a (frame.read K v) j
  cases j <;> simp only [pos1, Frame.read_apply, show frame.index = index from rfl, index, entry]
  case m2 => exact edge_one _ _ _ _ 2 (by decide) (by decide)
  case z => exact edge_other _ _ _ _ (show (2 : Fin 4) ≠ (1 : Fin 4) from by decide)
  case p1 => exact edge_one _ _ _ _ 18 (by decide) (by decide)
  case am4 => exact edge_one _ _ _ _ 31 (by decide) (by decide)
  case az => exact edge_other _ _ _ _ (show (3 : Fin 4) ≠ (1 : Fin 4) from by decide)
  case ap3 => exact edge_one _ _ _ _ 41 (by decide) (by decide)
  case bm2 => exact edge_one _ _ _ _ 10 (by decide) (by decide)
  case bm1 => exact edge_one _ _ _ _ 27 (by decide) (by decide)
  all_goals exact edge_zero _ _ _ _ (by decide)

private theorem axis2 (a : K) (v : ReeTag.F4.shortModule K) :
    atRoot (xOp .F4 K (⟨2, by decide⟩ : Fin Tag.F4.rank) a v.val) 2 = atRoot v.val 2 +
      a * (cartanAt v.val (⟨3, by decide⟩ : Fin Tag.F4.rank)) + a ^ 2 * atRoot v.val 9 := by
  erw [edge_pos _ _ _ _ 9 (by decide) (by decide)]
  congr 2
  congr 1
  erw [Fin.sum_univ_four]
  change (↑(0 : ℕ) : K) * cartanAt v.val (⟨0, by decide⟩ : Fin Tag.F4.rank) +
    (↑(1 : ℕ) : K) * cartanAt v.val (⟨1, by decide⟩ : Fin Tag.F4.rank) +
    (↑(2 : ℕ) : K) * cartanAt v.val (⟨2, by decide⟩ : Fin Tag.F4.rank) +
    (↑(1 : ℕ) : K) * cartanAt v.val (⟨3, by decide⟩ : Fin Tag.F4.rank) = _
  erw [long_node_zero v (1 : Fin 4) (show (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) from by decide)]
  have hz : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  simp [hz]

def pos2 (a : K) (v : Point → K) : Point → K
  | m1 => v m1 + a * v az + a ^ 2 * v p1
  | z => v z + a * v p1
  | am3 => v am3 + a * v bm3
  | am2 => v am2 + a * v bm2
  | ap1 => v ap1 + a * v bm1
  | ap4 => v ap4 + a * v bp4
  | bm4 => v bm4 + a * v am4
  | bp1 => v bp1 + a * v am1
  | bp2 => v bp2 + a * v ap2
  | bp3 => v bp3 + a * v ap3
  | j => v j

set_option maxHeartbeats 1200000 in
theorem positive2 (a : K) (u : Point → K) :
    rep K (xElement (2 : Fin 4) a) u = pos2 a u := by
  obtain ⟨v, rfl⟩ := (frame.read K).surjective u
  funext j
  erw [rep, frame.apply_entry]
  change entry (xOp .F4 K (⟨2, by decide⟩ : Fin Tag.F4.rank) a v.val) (index j) = pos2 a (frame.read K v) j
  cases j <;> simp only [pos2, Frame.read_apply, show frame.index = index from rfl, index, entry]
  case m4 =>
    erw [edge_one _ _ _ _ 30 (by decide) (by decide), long_zero v 30 (by decide), mul_zero, add_zero]
    rfl
  case m3 =>
    erw [edge_one _ _ _ _ 5 (by decide) (by decide), long_zero v 5 (by decide), mul_zero, add_zero]
    rfl
  case m2 =>
    erw [edge_one _ _ _ _ 1 (by decide) (by decide), long_zero v 1 (by decide), mul_zero, add_zero]
    rfl
  case m1 => exact axis2 a v
  case z => exact edge_node _ _ _ 9 (by decide)
  case p1 => exact edge_neg _ _ _ _ (by decide)
  case p2 =>
    erw [edge_one _ _ _ _ 14 (by decide) (by decide), long_zero v 14 (by decide), mul_zero, add_zero]
    rfl
  case p3 =>
    erw [edge_one _ _ _ _ 20 (by decide) (by decide), long_zero v 20 (by decide), mul_zero, add_zero]
    rfl
  case p4 =>
    erw [edge_one _ _ _ _ 38 (by decide) (by decide), long_zero v 38 (by decide), mul_zero, add_zero]
    rfl
  case am3 => exact edge_one _ _ _ _ 24 (by decide) (by decide)
  case am2 => exact edge_one _ _ _ _ 17 (by decide) (by decide)
  case az => exact edge_other _ _ _ _ (show (3 : Fin 4) ≠ (2 : Fin 4) from by decide)
  case ap1 => exact edge_one _ _ _ _ 19 (by decide) (by decide)
  case ap4 => exact edge_one _ _ _ _ 45 (by decide) (by decide)
  case bm4 => exact edge_one _ _ _ _ 36 (by decide) (by decide)
  case bp1 => exact edge_one _ _ _ _ 3 (by decide) (by decide)
  case bp2 => exact edge_one _ _ _ _ 33 (by decide) (by decide)
  case bp3 => exact edge_one _ _ _ _ 37 (by decide) (by decide)
  all_goals exact edge_zero _ _ _ _ (by decide)

private theorem axis3 (a : K) (v : ReeTag.F4.shortModule K) :
    atRoot (xOp .F4 K (⟨3, by decide⟩ : Fin Tag.F4.rank) a v.val) 3 = atRoot v.val 3 +
      a * (cartanAt v.val (⟨2, by decide⟩ : Fin Tag.F4.rank)) + a ^ 2 * atRoot v.val 11 := by
  erw [edge_pos _ _ _ _ 11 (by decide) (by decide)]
  congr 2
  congr 1
  erw [Fin.sum_univ_four]
  change (↑(0 : ℕ) : K) * cartanAt v.val (⟨0, by decide⟩ : Fin Tag.F4.rank) +
    (↑(0 : ℕ) : K) * cartanAt v.val (⟨1, by decide⟩ : Fin Tag.F4.rank) +
    (↑(1 : ℕ) : K) * cartanAt v.val (⟨2, by decide⟩ : Fin Tag.F4.rank) +
    (↑(2 : ℕ) : K) * cartanAt v.val (⟨3, by decide⟩ : Fin Tag.F4.rank) = _
  have hz : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  simp [hz]

def pos3 (a : K) (v : Point → K) : Point → K
  | m4 => v m4 + a * v bm4
  | p1 => v p1 + a * v bm1
  | p2 => v p2 + a * v bp2
  | p3 => v p3 + a * v bp3
  | am1 => v am1 + a * v z + a ^ 2 * v ap1
  | az => v az + a * v ap1
  | bm3 => v bm3 + a * v m3
  | bm2 => v bm2 + a * v m2
  | bp1 => v bp1 + a * v m1
  | bp4 => v bp4 + a * v p4
  | j => v j

set_option maxHeartbeats 1200000 in
theorem positive3 (a : K) (u : Point → K) :
    rep K (xElement (3 : Fin 4) a) u = pos3 a u := by
  obtain ⟨v, rfl⟩ := (frame.read K).surjective u
  funext j
  erw [rep, frame.apply_entry]
  change entry (xOp .F4 K (⟨3, by decide⟩ : Fin Tag.F4.rank) a v.val) (index j) = pos3 a (frame.read K v) j
  cases j <;> simp only [pos3, Frame.read_apply, show frame.index = index from rfl, index, entry]
  case m4 => exact edge_one _ _ _ _ 40 (by decide) (by decide)
  case z => exact edge_other _ _ _ _ (show (2 : Fin 4) ≠ (3 : Fin 4) from by decide)
  case p1 => exact edge_one _ _ _ _ 19 (by decide) (by decide)
  case p2 => exact edge_one _ _ _ _ 27 (by decide) (by decide)
  case p3 => exact edge_one _ _ _ _ 32 (by decide) (by decide)
  case am4 =>
    erw [edge_one _ _ _ _ 21 (by decide) (by decide), long_zero v 21 (by decide), mul_zero, add_zero]
    rfl
  case am3 =>
    erw [edge_one _ _ _ _ 13 (by decide) (by decide), long_zero v 13 (by decide), mul_zero, add_zero]
    rfl
  case am2 =>
    erw [edge_one _ _ _ _ 7 (by decide) (by decide), long_zero v 7 (by decide), mul_zero, add_zero]
    rfl
  case am1 => exact axis3 a v
  case az => exact edge_node _ _ _ 11 (by decide)
  case ap1 => exact edge_neg _ _ _ _ (by decide)
  case ap2 =>
    erw [edge_one _ _ _ _ 23 (by decide) (by decide), long_zero v 23 (by decide), mul_zero, add_zero]
    rfl
  case ap3 =>
    erw [edge_one _ _ _ _ 29 (by decide) (by decide), long_zero v 29 (by decide), mul_zero, add_zero]
    rfl
  case ap4 =>
    erw [edge_one _ _ _ _ 34 (by decide) (by decide), long_zero v 34 (by decide), mul_zero, add_zero]
    rfl
  case bm3 => exact edge_one _ _ _ _ 16 (by decide) (by decide)
  case bm2 => exact edge_one _ _ _ _ 8 (by decide) (by decide)
  case bp1 => exact edge_one _ _ _ _ 2 (by decide) (by decide)
  case bp4 => exact edge_one _ _ _ _ 47 (by decide) (by decide)
  all_goals exact edge_zero _ _ _ _ (by decide)

end Large

end GI.Equivalence.Ree
