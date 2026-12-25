module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyStopSolve
public import Isomorphism.LogSquared.FrameRAM.CoveredBranch

@[expose] public section

/-! # A cyclic comparison in an arbitrary subgroup of the bridge -/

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
structure Request where
  w : Route
  d : ℕ
  j : Passive.Cyclic (ZMod w.p) w.B d Unit
  bases : JobBases j

namespace Request
variable (r : Request)
abbrev old := r.w.act.comp r.j.incl

theorem injective : Function.Injective r.old := r.w.faithful.comp r.j.injective

def label : r.j.H →* Full r.w.panel.T (Fin r.w.degree) :=
  (1 : r.j.H →* (∀ i, r.w.panel.T i)).prod r.old

theorem label_inj : Function.Injective r.label := by
  intro g h e
  exact r.injective (congrArg Prod.snd e)

/-- A copy of the local linear data on the joined permutation domain.
Only its Data and Solved predicates are used. -/
def before : Node where
  p := r.w.p
  Y := Fin r.w.degree
  z := r.w.limits
  v := ⟨r.w.panel,r.d,Unit,{
    H := r.j.H, incl := r.label, injective := r.label_inj, seeds := r.j.seeds,
    F := r.j.F, V := r.j.V, C := r.j.C, task := r.j.task,
    x := r.j.x, y := r.j.y, size := r.j.size, restore := r.j.restore }⟩
  B := ⟨_,_,_,r.bases.field,r.bases.coeff,r.bases.space⟩
  degree := r.w.degree
  act := r.old
  faithful := r.injective


abbrev f := r.w.forth.comp r.j.incl
def Scalar := scalarFibre r.j.task r.f.rangeRestrict
def ride (h : r.Scalar) : Ride := ⟨r.w,r.d,r.j,r.bases,h⟩
theorem same (h : r.Scalar) : (r.ride h).before = r.before := rfl

variable {r : α → Request}
theorem delivered (hs : ∀ i, (r i).Scalar)
    (solve : Solved Γ (fun i => ((r i).ride (hs i)).before)) :
    Solved Γ (fun i => (r i).before) := solve

end Request
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
