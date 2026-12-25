module

public import Isomorphism.LogSquared.FrameRAM.MovesSpace

@[expose] public section

/-! # Equivariance at the same generator index -/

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
open BasisRAM GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
variable {p : ℕ} [Fact p.Prime] {a : Moves p} (u : a.Space)

namespace Space
theorem inner_size : u.inside.steps.length = a.steps.length := List.length_pmap
theorem upper_size : u.up.steps.length = a.steps.length := List.length_pmap

theorem inner_step (j : Fin u.inside.steps.length) (v : u.inside.V) :
    a.steps.get (j.cast u.inner_size) (u.U.subtype v) =
      u.U.subtype (u.inside.steps.get j v) := by
  have e : u.inside.steps.get j = u.restrict (a.steps.get (j.cast u.inner_size)) (List.get_mem _ _) :=
    List.getElem_pmap u.restrict (fun _ h => h) j.isLt
  rw [e]
  rfl

theorem up_step (j : Fin u.up.steps.length) (v : u.up.V) :
    u.U.mkQ (a.steps.get (j.cast u.upper_size) (u.rep v)) = u.up.steps.get j v := by
  have eq : u.U.mkQ (a.steps.get (j.cast u.upper_size) (u.rep v)) =
      u.up.steps.get j (u.U.mkQ (u.rep v)) := by
    have e : u.up.steps.get j = u.reduce (a.steps.get (j.cast u.upper_size)) (List.get_mem _ _) :=
      List.getElem_pmap u.reduce (fun _ h => h) j.isLt
    rw [e]
    rfl
  exact eq.trans (congrArg (u.up.steps.get j) (u.sectionRight v))

end Space
end Moves

end Node

end GI.LogSquared.FrameRAM
end
