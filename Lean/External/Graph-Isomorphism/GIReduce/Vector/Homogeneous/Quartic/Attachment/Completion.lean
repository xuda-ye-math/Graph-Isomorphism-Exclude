module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Lifts
public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Roster

@[expose] public section

/-!
# Recovering the full synchronized solution coset

For each row restrict the source cell to the kernel of the old top
and conjugate it into the fixed base block. Insert these lists in
independent rows. Differences of lifts of the projected generators
then recover exactly the source of the entire successful coset.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split

variable {p d u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I) [Fintype I] [AttachmentOrder I]

variable [DecidableEq I] (o : I)

theorem undoRow_mul (i j : I) (k : (A.blockTop S o).ker) (x : A.syncBase S o) :
    A.undoRow S o i j ((A.baseKernel S o k).val * x) =
      ((A.align S o i)⁻¹ * k.val.val * A.align S o i) * A.undoRow S o i j x := by
  change (A.align S o i)⁻¹ * (k.val.val * (A.baseValue S o x).val) * A.align S o j = _
  rw [undoRow]
  group

variable [DecidableEq P] (a : I → I → N.Clipped) {y : N.VectorPair}
    (h : A.ExactCells S y a)

def fillKernel (z : (A.visible S).range) (i : I) : List (A.baseTop S o).ker :=
  (A.projectAtBase S a h o i ((A.newBlocks S).act i z)).map (A.baseKernel S o).toMonoidHom

theorem fillKernel_short (z : (A.visible S).range) (i : I) :
    (A.fillKernel S o a h z i).length ≤ Fintype.card P ^ 2 := by
  rw [fillKernel,List.length_map]
  exact A.projectAtBase_short S a h o i _

variable {z : (A.visible S).range} (hz : z ∈ Matches (A.newBlocks S) (A.projectEntries S a))

include hz in
theorem fillKernel_iff (i : I) (k : (A.baseTop S o).ker) :
    k ∈ listGroup (A.fillKernel S o a h z i) ↔
      k.val * (A.baseRows S o y).atRow (A.fill S o a y z) i ∈
        A.baseTable S o y i ((A.newBlocks S).act i z) := by
  obtain ⟨v,rfl⟩ := (A.baseKernel S o).surjective k
  let b := (A.baseRows S o y).atRow (A.fill S o a y z) i
  have hb : A.baseTop S o b = z := ((A.baseRows S o y).atRow_top _ _).trans
    (A.fill_top S o a h hz)
  have ht : A.output ((A.align S o i)⁻¹ * v.val.val * A.align S o i) = 1 := by
    have h₀ : A.output v.val.val = 1 := v.property
    rw [map_mul,map_mul,map_inv,h₀,mul_one,inv_mul_cancel]
  have hm := (A.projectPick_mem S a h hz i).1
  rw [fillKernel,listGroup_map]
  refine (Subgroup.mem_map_iff_mem (f := (A.baseKernel S o).toMonoidHom)
    (A.baseKernel S o).injective).trans ?_
  rw [A.projectAtBase_iff,A.projectKernel_iff _ hm,and_iff_left ht,A.baseTable_iff,
    A.undoRow_mul,A.fill_undo S o a h hz,map_mul,MonoidHom.mem_ker.mp (A.baseKernel S o v).property,
    one_mul,hb,and_iff_right rfl,h i]
  rfl

def independentRows (z : (A.visible S).range) :=
  (A.baseRows S o y).insertAll (allRows I) (A.fillKernel S o a h z)

theorem independentRows_short (z : (A.visible S).range) :
    (A.independentRows S o a h z).length ≤ Fintype.card I * Fintype.card P ^ 2 := by
  have he := (A.baseRows S o y).insert_length (allRows I) (A.fillKernel S o a h z)
    _ (A.fillKernel_short S o a h z)
  rw [allRows_length] at he
  exact he

include hz in
theorem independentRows_eq (hw : A.fill S o a y z ∈ (A.baseRows S o y).solutions) :
    listGroup (A.independentRows S o a h z) =
      (A.baseRows S o y).source hw ⊓ (A.baseRows S o y).outer.ker := by
  let M := A.baseRows S o y
  apply M.insert_eq _ (allRows_complete I) _ _ inf_le_right
  intro f
  rw [Subgroup.mem_inf,and_iff_left (MonoidHom.mem_ker.mpr (M.separately_outer f)),
    M.source_iff,A.fill_top S o a h hz]
  exact forall_congr' fun i => (A.fillKernel_iff S o a h hz i (f i)).symm

def restored (c : GeneratorCoset (A.visible S).range) :=
  Types.complete c (A.fill S o a y) (A.independentRows S o a h c.rep)

theorem restored_short (c : GeneratorCoset (A.visible S).range) :
    (A.restored S o a h c).generators.length ≤ c.generators.length +
      Fintype.card I * Fintype.card P ^ 2 := by
  rw [restored,Types.completion_length]
  exact Nat.add_le_add_left (A.independentRows_short S o a h c.rep) _

theorem restored_exact (c : GeneratorCoset (A.visible S).range)
    (hc : c.solutions = Matches (A.newBlocks S) (A.projectEntries S a)) :
    (A.restored S o a h c).solutions = (A.baseRows S o y).solutions := by
  let M := A.baseRows S o y
  apply M.completion
  · rw [A.projected_eq S o a h]
    exact hc
  · intro z hz
    exact ⟨A.fill_top S o a h (hc.le hz),A.fill_mem S o a h (hc.le hz)⟩
  · exact A.independentRows_eq S o a h (hc.le (mem_rightSet_self _ _))


end GI.Vector.Homogeneous.Relative

