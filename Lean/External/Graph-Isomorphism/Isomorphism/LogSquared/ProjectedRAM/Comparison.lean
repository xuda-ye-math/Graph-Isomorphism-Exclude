module

public import Isomorphism.LogSquared.ProjectedRAM.Visible

@[expose] public section

/-! # A zero coordinate makes a local decision and a nonzero pair makes exactly one call -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ProjectedPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic

namespace PairStage
variable (z : PairStage)

open Affine.Induced
variable (a b : z.N.V)

theorem singular_out (h : z.zero a b) :
    z.port.log (z.compare a b) = [] ∧
      (z.port.output (z.compare a b)).data = (shortCut z.N a b).data := by
  unfold compare Equations.Linear.compare
  rw [singular z.N h]
  exact ⟨rfl,rfl⟩

variable (hn : ¬ z.zero a b)

def request : z.N.VectorPair := ⟨a,b,(not_or.mp hn).1,(not_or.mp hn).2⟩

theorem regular_call :
    z.compare a b = (z.B.run (z.request a b hn)).bind fun x => .done (z.N.clip x) := by
  unfold compare Equations.Linear.compare
  rw [regular z.N (not_or.mp hn).1 (not_or.mp hn).2]
  rfl

theorem regular_log :
    z.port.log (z.B.run (z.request a b hn)) = z.port.log (z.compare a b) := by
  rw [regular_call z a b hn]
  simp only [Sweep.Port.log,events,Query.requests_bind,Query.requests,List.append_nil]

theorem regular_out (hv : z.Valid) :
    z.port.output (z.B.run (z.request a b hn)) = (z.port.output (z.compare a b)).data := by
  simp only [regular_call z a b hn,Sweep.Port.output,Query.run_bind,Query.run]
  exact (GI.Vector.Affine.Frame.clip_eq _
    (z.B.correct (z.request a b hn) z.port.f (fun q _ => hv q)).2).symm

end PairStage

end GI.LogSquared.Wide.Wire.ProjectedPlay
end
