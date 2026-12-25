module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Rows
public import GIReduce.Vector.Homogeneous.Quartic.Projected.Base

@[expose] public section

/-!
# Projected cells and the row witnesses over a matching top

Undoing a row transport exhibits a witness in the original cover.
Conversely, a matching top and a single cover witness for its old
permutation suffice to fill one row. Different rows use independent
witnesses, with no requirement on their other block movements.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split

variable {p d u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I) [Fintype I] [AttachmentOrder I]

variable [DecidableEq I] (o : I)

def undoRow (i j : I) (x : A.syncBase S o) : N.G :=
  (A.align S o i)⁻¹ * (A.baseValue S o x).val * A.align S o j

theorem undoRow_move (i j : I) (x : A.syncBase S o) :
    (A.onBlocks S).act i (A.undoRow S o i j x) = j := by
  have h : (A.onBlocks S).act o (A.baseValue S o x).val = o :=
    (A.baseValue S o x).property
  rw [undoRow,RightAction.act_mul,RightAction.act_mul,
    ((A.onBlocks S).act_eq_iff _ _ _).mp (A.align_spec S o i).1,h]
  exact (A.align_spec S o j).1

theorem undoRow_output (i j : I) (x : A.syncBase S o) :
    A.output (A.undoRow S o i j x) = A.oldPart S (A.baseTop S o x) := by
  rw [undoRow,map_mul,map_mul,map_inv,A.align_output,A.align_output,inv_one,one_mul,mul_one]
  exact A.base_agrees S o x

theorem transport_undoRow (i j : I) (x : A.syncBase S o) :
    A.transport S o i (A.undoRow S o i j x) = A.baseValue S o x := by
  apply Subtype.ext
  change A.align S o i * A.undoRow S o i j x *
    (A.align S o ((A.onBlocks S).act i (A.undoRow S o i j x)))⁻¹ = _
  rw [A.undoRow_move,undoRow,mul_assoc (A.align S o i)⁻¹,mul_inv_cancel_left,mul_inv_cancel_right]

theorem baseTable_iff (y : N.VectorPair) (i j : I) (x : A.syncBase S o) :
    x ∈ A.baseTable S o y i j ↔ (A.newBlocks S).act i (A.baseTop S o x) = j ∧
      A.denote (A.undoRow S o i j x) ∈ S.table y.source y.target i j := by
  rw [← A.diagonal_entry]
  change _ ∧ (S.localLinear A.topProjection o).act (A.jointCover S o (A.baseValue S o x)) _ = _ ↔
    _ ∧ (A.newBlocks S).act i (A.visibleTop S (A.undoRow S o i j x)) = j ∧
      (S.localLinear A.topProjection o).act (A.jointCover S o
        (A.transport S o i (A.undoRow S o i j x))) _ = _
  rw [A.newBlocks_apply,A.undoRow_move,A.transport_undoRow,eq_self,true_and]

def retop (i : I) (g : N.G) (z : (A.visible S).range) (h : A.output g = A.oldPart S z) :
    A.syncBase S o :=
  ⟨(A.transport S o i g,z),(A.transport_top S o i g).trans h⟩

theorem undoRow_retop (i j : I) (g : N.G) (z : (A.visible S).range)
    (h : A.output g = A.oldPart S z) (hg : (A.onBlocks S).act i g = j) :
    A.undoRow S o i j (A.retop S o i g z h) = g := by
  change (A.align S o i)⁻¹ * (A.align S o i * g *
    (A.align S o ((A.onBlocks S).act i g))⁻¹) * A.align S o j = g
  rw [hg,mul_assoc (A.align S o i),inv_mul_cancel_left,inv_mul_cancel_right]

variable [DecidableEq P] (a : I → I → N.Clipped) {y : N.VectorPair}
    (h : A.ExactCells S y a)

include h in
theorem projected_eq :
    (A.baseRows S o y).projected = A.projectEntries S a := by
  funext i j
  ext z
  rw [A.projectEntries_iff S a h]
  change (∃ x, x ∈ A.baseTable S o y i j ∧ A.baseTop S o x = z) ↔ _
  rw [h i j]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨ht,hv⟩ := (A.baseTable_iff S o y i j x).mp hx
    exact ⟨ht,_,hv,A.undoRow_output S o i j x⟩
  · rintro ⟨ht,g,hg,he⟩
    refine ⟨A.retop S o i g z he,(A.baseTable_iff S o y i j _).mpr ⟨ht,?_⟩,rfl⟩
    rw [A.undoRow_retop S o i j g z he hg.1]
    exact hg

def fill (y : N.VectorPair) (z : (A.visible S).range) : (A.baseRows S o y).group :=
  if h : ∀ i, A.output (A.projectPick S a z i) = A.oldPart S z then
    (A.baseRows S o y).pack z (fun i => A.retop S o i (A.projectPick S a z i) z (h i))
      (fun _ => rfl)
  else 1

variable {z : (A.visible S).range} (hz : z ∈ Matches (A.newBlocks S) (A.projectEntries S a))

include h hz

theorem fill_top : (A.baseRows S o y).outer (A.fill S o a y z) = z := by
  rw [fill,dite_eq_left (fun i => (A.projectPick_mem S a h hz i).2)]
  rfl

theorem fill_undo (i : I) :
    A.undoRow S o i ((A.newBlocks S).act i z)
      ((A.baseRows S o y).atRow (A.fill S o a y z) i) = A.projectPick S a z i := by
  have hg := (A.projectPick_mem S a h hz i).1
  rw [h] at hg
  rw [fill,dite_eq_left (fun j => (A.projectPick_mem S a h hz j).2)]
  exact A.undoRow_retop S o i _ _ z (A.projectPick_mem S a h hz i).2 hg.1

theorem fill_mem : A.fill S o a y z ∈ (A.baseRows S o y).solutions := by
  intro i
  rw [A.fill_top S o a h hz]
  let M := A.baseRows S o y
  change M.atRow _ i ∈ A.baseTable S o y i ((A.newBlocks S).act i z)
  rw [A.baseTable_iff]
  have he : A.baseTop S o (M.atRow (A.fill S o a y z) i) = z :=
    (M.atRow_top _ _).trans (A.fill_top S o a h hz)
  rw [he,A.fill_undo S o a h hz]
  exact ⟨rfl,(h i _).le (A.projectPick_mem S a h hz i).1⟩


end GI.Vector.Homogeneous.Relative

