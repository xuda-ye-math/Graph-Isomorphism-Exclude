module

public import Isomorphism.LogSquared.FrameRAM.MovesAt

@[expose] public section

/-! # Concatenation of matrix descriptions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
namespace Moves
theorem append (c : Codec (List (List ℕ)))
    (x y : α → List (List (List ℕ))) {m n : α → ℕ}
    (hx : Word Γ (fun i => c.list.put (x i))) (hy : Word Γ (fun i => c.list.put (y i)))
    (hm : Num Γ m) (hn : Num Γ n) (ex : ∀ i, (x i).length = m i) (ey : ∀ i, (y i).length = n i) :
    Word Γ (fun i => c.list.put (x i ++ y i)) := by
  have l := hx.afterFields (Num.const Γ 1)
  have r := hy.afterFields (Num.const Γ 1)
  apply ((hm.add hn).put.append (l.append r)).congr
  intro i
  simp only [Codec.list,Restrict.after_one,List.length_append,List.flatMap_append,ex,ey]
end Moves

end Node

end GI.LogSquared.FrameRAM
end
