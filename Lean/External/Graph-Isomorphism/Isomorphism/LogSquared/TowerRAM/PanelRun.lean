module

public import Isomorphism.LogSquared.TowerRAM.Pair

@[expose] public section

/-! # The first stage of the perfect branch meets the matrix contract -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.First.Quartic.Inflation GI.LogSquared.Feedback
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.LogSquared.Affine.Raw (Item)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open RecoveryPlay
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

open GI.Faithful.Ordinary.Frame.Mixed
open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
open GI.LogSquared.Affine (Marker)

namespace Grid
variable {t : Setup} (u : Grid t) (i j : u.nodes)


open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
variable (ht : u.H.Exact) (m : ℕ) (ord : u.q.task.Ordered)

def source : ShortPerfect.Source :=
  ⟨⟨⟨t.d,t.hd,u.g,u.H,ht,m⟩,u.q,ord,u.ha⟩,u.z,u.hn⟩

variable (good : ∀ q, Wide.valid q (t.port.f q))
include good

theorem compared :
    Panel.Compared t.port (u.source ht m ord) u.matrix rfl (u.checked ht good)
      (t.port.log (u.project ht)) (t.port.output (u.project ht)).val := by
  let ok := u.checked ht good
  obtain ⟨bound,margin,he⟩ := u.seen ht ok
  refine ⟨bound,margin,?_,?_⟩
  · exact (u.project_log ht ok).symm.trans (congrArg (fun D => t.port.log D) he)
  exact (u.actual ht ok good).trans (congrArg (fun D => t.port.output D) he)

theorem panel_before :
    Panel.Result t.port (u.source ht m ord) u.matrix rfl
      t.main t.e (t.port.log (u.run ht)) (t.port.output (u.project ht)).val := by
  refine ⟨u.eventsAt,t.port.log (u.project ht),u.checked ht good,
    fun a b => u.returned_at a b ht m ord,u.compared ht m ord good,?_⟩
  exact (u.timeline ht).symm.trans (congrArg (· ++ t.port.log (u.project ht)) u.order.symm)

theorem panel :
    Panel.Result t.port (u.source ht m ord) (t.port.output (u.run ht)).val.1 rfl
      t.main t.e (t.port.log (u.run ht)) (t.port.output (u.run ht)).val.2 := by
  simp only [u.output ht]
  exact u.panel_before ht m ord good

end Grid

end GI.LogSquared.Wide.Wire.TowerPlay
end
