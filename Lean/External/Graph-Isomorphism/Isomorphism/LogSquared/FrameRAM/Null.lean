module

public import Isomorphism.LogSquared.FrameRAM.Route
public import GIReduce.LogSquared.Positions.TreePassiveNull

@[expose] public section

/-! # Return all seed generators without a recursive call in dimension zero -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.Tables.Subset

theorem Data.null (h : Data Γ a) (hz : ∀ i, (a i).v.d = 0) : Solved Γ a := by
  have one : Scan.Table Γ (fun i => (a i).act 1) :=
    Word.congr (Scan.Table.identity h.degree) fun i =>
      congrArg (Codec.permutation _).put (map_one (a i).act).symm
  refine ⟨fun i => whole (a i).seeds, (Word.bit Γ true).append (Word.append h.seeds one),?_⟩
  intro i
  refine (whole_correct (a i).seed_top).trans (Set.eq_univ_of_forall ?_).symm
  exact fun _ => ⟨1, ((a i).v.trivialSpace (hz i)).elim _ _⟩

end Node

end GI.LogSquared.FrameRAM
end
