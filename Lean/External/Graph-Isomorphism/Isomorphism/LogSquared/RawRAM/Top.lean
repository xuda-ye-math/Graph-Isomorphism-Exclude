module

public import Isomorphism.LogSquared.RawRAM.Divide
public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Top
public import GIMachine.Quartic.Affine.TopOnly.Result

@[expose] public section

/-! # Testing factorization through the top permutation action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide
variable {ι : Type} {B : ι → Pass.Policy}

variable {extra : ι → Bits} {k : ℕ}

namespace Call

variable (c : Call B)
abbrev top := c.job.task.top c.v.x.F
def only := c.job.task.topOnly c.v.x.F

end Call

namespace Visible

variable {c : α → Call B} (v : Visible Γ c extra)
include v

theorem leaf : GI.RAM.First.Quartic.Inflation.Affine.Data Γ
    (M := fun i => (c i).q.frame) (fun i => cover (c i).q.frame) (fun i => (c i).q.job) :=
  GI.RAM.First.Quartic.Inflation.Affine.Data.read v.input

theorem images : PermList Γ (fun i => (c i).q.frame.gens.map (c i).top) :=
  GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route.tops_from (k := 0)
    (v := fun i => (c i).v) (q := fun i => (c i).q)
    v.header.given v.header.top.degree v.header.top.generators v.leaf (fun i => (c i).points)

theorem only : Num Γ (fun i => bit (c i).only) := by
  have D := fun i => GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route.view (c i).v (c i).q (c i).points
  apply (GI.RAM.First.Quartic.Inflation.Affine.TopOnly.tests v.leaf D
    (fun i => (c i).top) v.header.top.degree v.images).congr
  intro i
  exact congrArg bit (propext ((c i).job.task.topOnly_iff (c i).v.x.F).symm)

end Visible

end GI.LogSquared.Feedback.RawPlay
end
