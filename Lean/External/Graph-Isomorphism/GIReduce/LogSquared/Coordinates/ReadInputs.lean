module

public import GIReduce.LogSquared.Coordinates.ReadyRead
public import GIReduce.LogSquared.Coordinates.ListedImage
public import GIReduce.LogSquared.Coordinates.SlotPivots

@[expose] public section

/-! # The recovered primal and dual bases and the actual image generators -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Models GI.Vector.Coordinates GI.FiniteAlgebra
open GI.Vector.Affine
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [Nontrivial N.V] [DecidableEq P]

open Module GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

namespace Pivots
variable (E : Type) [Field E] (n : ℕ)

def forms := List.ofFn (Pi.basisFun E (Fin n)).dualBasis

theorem separates : Spans E (forms E n) := by
  have he : {x | x ∈ forms E n} = Set.range (Pi.basisFun E (Fin n)).dualBasis := by
    ext
    simp [forms,List.mem_ofFn]
  rw [Spans,he]
  exact (Pi.basisFun E (Fin n)).dualBasis.span_eq

theorem evaluate (j : Fin n) (x : Fin n → E) :
    ((forms E n)[j.val]'(by rw [forms,List.length_ofFn]; exact j.isLt)) x = x j := by
  unfold forms
  erw [List.getElem_ofFn,Basis.dualBasis_apply,Pi.basisFun_repr]

end Pivots

def sourceLists (main : GI.CFSG) : Readout.Inputs (image C i main) where
  vectors := SlotFrame.vectors C i
  forms := SlotFrame.forms C i
  generators := (C.activeGenerators i).map (C.movingAut i).rangeRestrict
  spans := SlotFrame.primal C i
  separates := SlotFrame.dual C i
  generates := by
    rw [listGroup_map,C.activeGenerators_top,
      Subgroup.map_top_of_surjective _ (C.movingAut i).rangeRestrict_surjective]

end GI.LogSquared.Coordinates.Native
end
