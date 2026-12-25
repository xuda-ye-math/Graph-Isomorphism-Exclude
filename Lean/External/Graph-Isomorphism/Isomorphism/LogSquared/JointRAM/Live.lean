module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Program
public import Isomorphism.LogSquared.JointRAM.Relay

@[expose] public section

/-! # Supplying the labelled interpreter with its ambient start and all live calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.JointPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.FactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.Quartic.TableRAM (Session)
open GI.RAM.ShortRead
namespace Visible
variable {z : α → Task} (v : Visible Γ z)
include v

variable (r : Rates)

theorem base : GI.Quartic.TableRAM.Base Γ (fun i => (z i).session r) :=
  ⟨v.data.size.add v.parsed.points,
    TableLocal.productList (fun i => (z i).x.R.action) (fun i => (z i).extra.group.subtype)
      (fun i => (z i).x.R.gens) (fun i => (z i).extra.gens) v.data.size v.parsed.points
      v.data.origin.coords.gens v.parsed.auxiliary⟩

theorem sent (w : ∀ i, WreathRequest (z i).x.X.d ((z i).x.G × (z i).extra.group))
    (q : Num Γ (fun i => (w i).q))
    (left : Word Γ (fun i => Pullback.coset
      (Blocks.number ((z i).session r).R (w i).q) (w i).left))
    (right : Word Γ (fun i => Pullback.coset
      (Blocks.number ((z i).session r).R (w i).q) (w i).right)) :
    Sent Γ (fun i => (z i).channel (w i)) :=
  ⟨v.data.origin.wire,v.data.size.add v.parsed.points,v.enlarged,v.split,q,
    left.congr (fun i => (z i).coset (w i) (w i).left),
    right.congr (fun i => (z i).coset (w i) (w i).right)⟩

theorem live : Labelled.Live Γ (fun i => (z i).problem r (v.data.bound i)) := by
  refine ⟨(v.base r).degree,fun i q _ => (z i).good r (v.data.origin.wire.valid i) q,?_⟩
  intro β Δ e inc w _ hq hl hr
  have t := (v.pull inc).sent r w hq hl hr
  exact t.play.congr (fun i => (z (e i)).step r (w i))
    (fun i => (z (e i)).response r (w i) (t.valid i))

theorem execute : Labelled.Runs Γ (fun i => (z i).problem r (v.data.bound i)) :=
  Labelled.Clusters.solver _ ⟨v.framed r,(v.base r).start⟩ (v.live r)

end Visible

end GI.LogSquared.Wide.Wire.JointPlay
end
