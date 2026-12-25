module

public import Isomorphism.LogSquared.CoordinateRAM.PointCoupleOptional

@[expose] public section

/-! # Charge and encode the exact merged answer of one cut section -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates
open GI.RAM.ShortRead
attribute [local instance] pointType ambientEq
variable (a : PointBoard) [Fintype a.I] {r : ℕ}
    (l : LinearLayout a.A a.w a.u r a.p) (q : GeneratorCoset a.fixedGroup)

variable [∀ i, Fintype (x i).I] {m : α → ℕ}
    (L : ∀ i, LinearLayout (x i).A (x i).w (x i).u (m i) (x i).p)
    (h : Lengths Γ x) (cap : JobTape.HasRoom Γ x)

include h cap in
theorem Lengths.finish (k : ∀ i, (x i).ShortRow (m i))
    (u : ∀ i, GeneratorCoset (x i).fixedGroup)
    (w : ∀ i, Option (GeneratorCoset (x i).D.lifted.ambient))
    (hu : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (u i)))
    (hw : Word Γ (fun i => Solvable.reply (x i).fullAction (w i))) :
    Word Γ (fun i => Solvable.reply (x i).stabilizerAction
      ((x i).finishMeet (L i) (u i) (w i))) := by
  have v := h.optionalBack L cap u w hu hw
  have t := Listed.Merge.raw_word h.total ((Num.const Γ 1).put.append v)
  apply t.congr
  intro i
  have a := ((x i).cutRow (L i) (k i)).raw
    [(w i).bind ((x i).meetBack (L i) (u i))]
  rw [List.flatMap_cons,List.flatMap_nil,List.append_nil] at a
  exact a

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
