module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupBind
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryMatrixLift

@[expose] public section

/-! # Affine equations on a displayed prime space under the current subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
variable {s : Session}

structure Equation (s : Session) where
  V : Type
  [additive : AddCommGroup V]
  [space : Module (ZMod s.p) V]
  n : ℕ
  b : Basis (Fin n) (ZMod s.p) V
  E : Cut.Equation (ZMod s.p) s.G V

attribute [instance] Equation.additive Equation.space

namespace Equation
variable (d : Equation s)

abbrev ρ := d.E.linear
abbrev f := d.E.delta
abbrev y := d.E.target
abbrev fibre := Cut.fibre d.E
abbrev finite : Module.Finite (ZMod s.p) d.V := Module.Finite.of_basis d.b
attribute [local instance] finite

def silent : Prop := ∀ g ∈ s.f.ker, ∀ v, d.ρ.act g v = v
def still : Prop := ∀ g ∈ s.f.ker, d.f g = 0


end Equation

variable {α : Type} {Γ : Formula.Context α}
namespace Equation
structure Read (Γ : Formula.Context α) {s : α → Session}
    (d : ∀ i, Equation (s i)) : Prop where
  source : Session.Read Γ s
  base : BasisRAM.Shown Γ (fun i => (d i).b)
  target : Word Γ (fun i => BasisRAM.vector (d i).b (d i).y)
  action : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, (s (e i)).G, Scan.Table Δ (fun i => (s (e i)).old (g i)) →
    BasisRAM.Map Δ (fun i => (d (e i)).b) (fun i => (d (e i)).b)
      (fun i => (d (e i)).ρ.act (g i))
  change : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, (s (e i)).G, Scan.Table Δ (fun i => (s (e i)).old (g i)) →
      Word Δ (fun i => BasisRAM.vector (d (e i)).b ((d (e i)).f (g i)))

variable {s : α → Session} {d : ∀ i, Equation (s i)}
namespace Read
variable (h : Read Γ d)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Read Δ (s := fun i => s (e i)) (fun i => d (e i)) := by
  refine ⟨h.source.pull inc,h.base.weaken inc,h.target.weaken inc,?_,?_⟩
  · intro γ Ω j sub
    exact h.action (e := e ∘ j) ⟨sub.port ∘ inc.port,fun z i =>
      (sub.value (inc.port z) i).trans (inc.value z (j i))⟩
  intro γ Ω j sub
  exact h.change (e := e ∘ j) ⟨sub.port ∘ inc.port,fun z i =>
      (sub.value (inc.port z) i).trans (inc.value z (j i))⟩

end Read
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
