module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblySceneSweep

@[expose] public section

/-! # State the oracle used on scalar fibres in terms of represented subgroups alone -/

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
open GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower coeffAlg coeffTower oppTower

structure Piece (w : Route) where
  d : ℕ
  j : Passive.Cyclic (ZMod w.p) w.B d Unit
  bases : JobBases j

namespace Piece
variable {w : Route} (x : Piece w)
abbrev request : Request := ⟨w,x.d,x.j,x.bases⟩
abbrev node := x.request.before
abbrev scalar := x.request.Scalar

def stop {d : Scene} (u : Piece d.route) (h : u.scalar) : Stop :=
  ⟨d,u.d,u.j,u.bases,h⟩
end Piece

abbrev Request.piece (q : Request) : Piece q.w := ⟨q.d,q.j,q.bases⟩

/-- The caller must supply the actual charged subgroup instance. The
predicate does not assign a program or a witness to an arbitrary vertex. -/
def Endpoints (Γ : Formula.Context α) (w : α → Route) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : ∀ i, Piece (w (e i)), (∀ i, (x i).scalar) →
      Data Δ (fun i => (x i).node) →
      Nonunit.Visible Δ (fun i => (x i).node.scalarBasis) →
      Solved Δ (fun i => (x i).node)

def PrimaryService : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (x : α → Request),
    Route.Read Γ (fun i => (x i).w) →
    (∀ i, IsPGroup (x i).w.p (x i).w.forth.ker) → Endpoints Γ (fun i => (x i).w) →
    Data Γ (fun i => (x i).before) →
      Nonunit.Visible Γ (fun i => (x i).before.scalarBasis) →
      Solved Γ (fun i => (x i).before)

theorem Endpoints.pull {w : α → Route} (h : Endpoints Γ w)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Endpoints Δ (w ∘ e) := by
  intro γ Ω f j
  exact h (e := e ∘ f) ⟨j.port ∘ inc.port,fun z i =>
    (j.value (inc.port z) i).trans (inc.value z (f i))⟩

theorem branches {d : α → Scene} (main : PrimaryService)
    (h : Endpoints Γ (fun i => (d i).route)) : Scene.Branches Γ d := by
  intro β Δ e inc t s z u
  exact main (Γ := Δ) (fun i => (d (e i)).start (t i))
    (sceneRead (w := d ∘ e) s) (fun i => (d (e i)).primary) (h.pull inc) z u
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
