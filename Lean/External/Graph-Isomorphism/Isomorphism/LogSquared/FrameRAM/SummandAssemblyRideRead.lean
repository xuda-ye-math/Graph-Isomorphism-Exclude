module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyRide

@[expose] public section

/-! # Pass the actual generators, coefficients, and solutions through the scalar kernel -/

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
namespace Route
structure Read (Γ : Formula.Context α) (w : α → Route) : Prop where
  degree : Num Γ (fun i => (w i).degree)
  order : RegularOrder.Read Γ (fun i => (w i).order)
  image : ∀ l : ∀ i, List (w i).B, PermList Γ (fun i => (l i).map (w i).act) →
    PermList Γ (fun i => (l i).map ((w i).regular.comp (w i).forth))
end Route

theorem sceneRead {w : α → Scene} (h : Read Γ (fun i => (w i).a)) :
    Route.Read Γ (fun i => (w i).route) :=
  ⟨h.degreeTotal,h.order,h.images⟩

namespace Ride
variable {r : α → Ride}

theorem line (h : Route.Read Γ (fun i => (r i).w))
    (data : Data Γ (fun i => (r i).before)) :
    Channel.Read Γ (fun i => (r i).channel) := by
  refine ⟨h.degree,h.order.degree,data.seeds,?_⟩
  have l := h.image (fun i => (r i).j.seeds.entries.map (r i).j.incl) (by
    apply Word.congr data.seeds
    intro i
    simp only [List.map_map]
    rfl)
  apply Word.congr l
  intro i
  simp only [List.map_map]
  rfl

theorem childData (h : Channel.Read Γ (fun i => (r i).channel))
    (data : Data Γ (fun i => (r i).before)) :
    Data Γ (fun i => (r i).child) := by
  refine ⟨data.field,data.n,data.m,h.n,h.generators,data.left,data.right,?_,?_⟩
  · intro β Δ e inc g x hg hx
    exact data.move inc (fun i => (r (e i)).channel.sectionAt (g i)) x
      ((h.pull inc).sectionAt g hg) hx
  intro β Δ e inc j x hj hx
  exact data.applyCoeff inc j x hj hx

theorem restore (h : Channel.Read Γ (fun i => (r i).channel))
    (u : Solved Γ (fun i => (r i).child)) :
    Solved Γ (fun i => (r i).before) := by
  obtain ⟨z,hz,he⟩ := u
  refine ⟨fun i => (r i).channel.back (z i),h.restore z hz,fun i => ?_⟩
  exact ((r i).channel.exact_back _).trans
    ((congrArg (Set.preimage (r i).channel.f) (he i)).trans (r i).exact.symm)
end Ride
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
