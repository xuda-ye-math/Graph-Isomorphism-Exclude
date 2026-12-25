module

public import Isomorphism.LogSquared.RecoveryRAM.Terminal

@[expose] public section

/-! # The table is invoked once and its coset permits scalar correction -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation GI.Faithful.Ordinary
open GI.Bound GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Quartic
open scoped IsMulCommutative

namespace ServiceJob
variable (y : ServiceJob)

def Valid := ∀ q, Wide.valid q (y.port.f q)

def Exchanges := ∀ (I : GI.Tables.Input y.N.G) (hi : I.measure y.T ≤ Top.capacity y.port.j y.e ^ 14),
  ∃ (bound : I.measure y.T ≤ y.port.N)
    (margin : Labels.Margin y.split y.port.F y.port.c y.port.w y.port.u y.port.N),
    (y.A I hi).body = (y.port.tables y.split I bound margin).body

variable (q : y.N.VectorPair)

theorem log : y.port.log (y.call q) = y.port.log (y.run q) := by
  simp only [run,Top.run,Sweep.Port.log,events,Query.requests,Query.requests_bind,List.append_nil]

theorem result :
    GI.Vector.Affine.Frame.Coordinate.finish y.D.simple q (y.output q) =
      y.port.output (y.run q) := by
  simp only [run,Top.run,Sweep.Port.output,Query.run,Query.run_bind]
  rfl

theorem good (h : y.Valid) :
    (y.input q).Good (Fintype.card y.P) (y.output q) :=
  (y.A (y.input q) (y.Q q).small).exact y.port.f (fun t _ => h t)

theorem projective (h : y.Valid) :
    GI.FiniteAlgebra.Transport.answers (y.output q) ⊆ y.N.projectiveSet q.source q.target :=
  RecoveryPlay.projective y.D y.covers y.main y.polar y.hg y.hb y.hn y.origin q _
    (y.good q h)

end ServiceJob

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
