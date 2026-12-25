module

public import Isomorphism.LogSquared.FrameRAM.CoverService
public import Isomorphism.LogSquared.FrameRAM.SweepEnds

@[expose] public section

/-! # The surviving subgroup acts faithfully on the passive domain -/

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
open GI.LogSquared.Wide.Wire.CoordinatePlay

variable {v : Node} {n : ℕ} (d : CoverLists v v.residual n)

theorem CoverLists.silent (t : v.H) (g : (d.child t).H) (i : (d.child t).v.P.I) :
    (d.child t).labels i g = 1 := by
  have h : g.val ∈ v.residual := d.equal.le g.property
  exact congrFun (MonoidHom.mem_ker.mp h) i

theorem CoverLists.inj (t : v.H) : Function.Injective (d.child t).passiveMap := by
  intro g h e
  exact joint (d.child t).axes (d.child t).passiveMap (d.child t).labels
    (d.child t).detects g h (fun i => (d.silent t g i).trans (d.silent t h i).symm) e

theorem CoverLists.sub (t : v.H) : v.profile.Restricts (d.child t).profile :=
  v.currentProfile (d.coset t)

theorem CoverLists.dimension (t : v.H) : (d.child t).v.d = v.v.d := rfl

def Unmarked (v : Node) := ∀ (g : v.H) (i : v.v.P.I), v.labels i g = 1

theorem CoverLists.unmarked {n : ℕ} (d : CoverLists v v.residual n) (t : v.H) :
    (d.child t).Unmarked := d.silent t

theorem Unmarked.faithful (h : v.Unmarked) : Function.Injective v.passiveMap := by
  intro g k e
  exact joint v.axes v.passiveMap v.labels v.detects g k
    (fun i => (h g i).trans (h k i).symm) e

end Node

end GI.LogSquared.FrameRAM
end
