module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyStop
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyRideReady

@[expose] public section

/-! # Recover the two local linear tests in the new permutation order -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.LogSquared.Positions
namespace Stop
variable (s : Stop)
abbrev numbered := Numbered.node s.child s.order

def letters : Letters s.numbered s.order.sites where
  vec j := (s.w.a.atSite j).vectors
  dual j := (s.w.a.atSite j).forms

theorem prim (j : s.child.v.P.I) (u : s.child.v.P.T j) (x : s.child.v.P.L.V j) :
    (u ∈ (s.w.a.atSite j).D.action.vectors.stabilizer x) ↔
      Numbered.testVector s.child.v.P.L j u x := by
  unfold Numbered.testVector
  exact Iff.rfl

theorem cov (j : s.child.v.P.I) (u : s.child.v.P.T j)
    (x : Dual (s.child.v.P.L.E j) (s.child.v.P.L.V j)) :
    (u ∈ (Movement.dual (s.w.a.atSite j).D.action).vectors.stabilizer x) ↔
      Numbered.testForm s.child.v.P.L j u x := by
  unfold Numbered.testForm
  exact Iff.rfl



theorem rank (j : s.child.v.P.I) (u : s.child.v.P.T j) :
    Roster.rank (s.order.labels j) u = Roster.rank (s.w.a.atSite j).labels u := by
  dsimp only [order,Assembly.order]
  rfl

theorem vrank (j : s.child.v.P.I) (x : s.numbered.axes.V j) :
    Roster.rank (s.letters.vec j) x = Roster.rank (s.w.a.atSite j).vectors x := by
  dsimp only [letters]
  rfl

theorem frank (j : s.child.v.P.I) (x : s.numbered.axes.covectors j) :
    Roster.rank (s.letters.dual j) x = Roster.rank (s.w.a.atSite j).forms x := by
  dsimp only [letters]
  rfl

variable {s : α → Stop} (h : Read Γ (fun i => (s i).w.a))
include h

set_option maxHeartbeats 500000 in
theorem tables :
    Numbered.Tables (fun i => (s i).child) Γ (fun i => (s i).order) (fun i => (s i).letters) := by
  refine ⟨⟨h.count,?_⟩,⟨h.count,?_⟩,?_,?_,?_⟩
  · intro β Δ e inc j hj
    exact (h.slots inc j hj).length
  · intro β Δ e inc j hj
    exact (h.slots inc j hj).formLength
  · intro β Δ e inc j hj
    exact (h.slots inc j hj).identity
  · intro β Δ e inc x hj hx u hu
    let b := fun i => (s (e i)).w.a.atSite (x i).1
    let g : ∀ i, (b i).D.position := fun i => u i
    let y : ∀ i, (b i).D.space := fun i => (x i).2
    have d : Slot.Read Δ b := h.slots inc (fun i => (x i).1) hj
    have hg := hu.congr (fun i => (s (e i)).rank (x i).1 (u i))
    have hy := hx.congr (fun i => (s (e i)).vrank (x i).1 (x i).2)
    have k := Slot.Read.vector (u := b) d g y hg hy
    exact k.congr fun i => congrArg bit (propext ((s (e i)).prim (x i).1 (u i) (x i).2))
  intro β Δ e inc x hj hx u hu
  let b := fun i => (s (e i)).w.a.atSite (x i).1
  let g : ∀ i, (b i).D.position := fun i => u i
  let y : ∀ i, Dual (b i).D.model.field (b i).D.space := fun i => (x i).2
  have d : Slot.Read Δ b := h.slots inc (fun i => (x i).1) hj
  have hg := hu.congr (fun i => (s (e i)).rank (x i).1 (u i))
  have hy := hx.congr (fun i => (s (e i)).frank (x i).1 (x i).2)
  have k := Slot.Read.form (u := b) d g y hg hy
  exact k.congr fun i => congrArg bit (propext ((s (e i)).cov (x i).1 (u i) (x i).2))

theorem weights : Weights Γ (fun i => (s i).child) (fun i => (s i).order.sites.rows) :=
  Ride.weights (r := fun i => (s i).ride) (sceneRead (w := fun i => (s i).w) h) fun _ _ => rfl

theorem channel (z : Data Γ (fun i => (s i).before)) :
    Channel.Read Γ (fun i => (s i).ride.channel) :=
  Ride.line (r := fun i => (s i).ride) (sceneRead (w := fun i => (s i).w) h) z
end Stop
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
