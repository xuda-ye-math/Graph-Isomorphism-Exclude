module

public import Isomorphism.LogSquared.TowerRAM.Batch
public import Isomorphism.LogSquared.PerfectRAM.Checked

@[expose] public section

/-! # The checked table on the orbit action -/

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


variable (ht : u.H.Exact)

abbrev room := Active.gridRoom u.hg t.hd t.weak
abbrev top := u.q.task.orbitNumbered u.H ht
abbrev check := u.q.task.orbitValid u.H u.z ht u.matrix = true

abbrev project := Active.project u.q t.main u.z u.hn ht u.hs t.space t.provider u.room u.matrix
abbrev run := Active.run u.q t.main u.z u.hn ht u.hs t.space t.provider u.room u.cells

variable (ok : u.check ht)

abbrev table := u.q.task.orbitChecked u.H u.z ht u.matrix ok
abbrev matchTop := Active.matchGrid u.q t.main u.z u.hn ht u.hs t.space t.provider u.room
  u.matrix ok

variable (good : ∀ q, Wide.valid q (t.port.f q))
include good

theorem checked : u.check ht := by
  apply u.q.task.orbitValid_of_exact
  exact Active.batch_exact u.q u.z u.cells t.f (fun q _ => good q)

theorem compact : GI.Tables.Compact u.H.degree (t.port.output (u.matchTop ht ok).body) :=
  ((u.matchTop ht ok).exact t.f (fun q _ => good q)).2

theorem actual :
    (t.port.output (u.project ht)).val = t.port.output (u.matchTop ht ok).body := by
  have hs := u.compact ht ok good
  dsimp only [matchTop,Sweep.Port.output,Setup.port] at hs
  dsimp only [project,Sweep.Port.output,Setup.port]
  rw [Active.project,dite_eq_left ok,Query.run_bind,Query.run]
  dsimp only [matchTop,Active.clip]
  exact Linked.Input.clip_eq _ hs

end Grid

end GI.LogSquared.Wide.Wire.TowerPlay
end
