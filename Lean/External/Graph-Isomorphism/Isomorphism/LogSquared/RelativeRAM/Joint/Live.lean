module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Program
public import Isomorphism.LogSquared.RelativeRAM.Joint.Relay

@[expose] public section

/-! # Supplying the labelled interpreter with its ambient start and all live calls -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeJointPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeFactorPlay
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

theorem sent (w : ∀ i, WreathRequest (z i).x.k ((z i).x.G × (z i).extra.group))
    (h : ∀ i, (w i).q ≤ (z i).x.X.d)
    (q : Num Γ (fun i => (w i).q))
    (left : Word Γ (fun i => Pullback.coset
      (Blocks.number ((z i).session r).R (w i).q) (w i).left))
    (right : Word Γ (fun i => Pullback.coset
      (Blocks.number ((z i).session r).R (w i).q) (w i).right)) :
    Sent Γ (fun i => (z i).channel (w i) (h i)) :=
  ⟨v,q,left.congr (fun i => (GI.Quartic.TableRAM.padded (z i).enlarged (w i).left).symm),
    right.congr (fun i => (GI.Quartic.TableRAM.padded (z i).enlarged (w i).right).symm)⟩

theorem live : Labelled.Live Γ (fun i => (z i).problem r (v.data.bound i)) := by
  refine ⟨(v.base r).degree,fun i => (z i).accepted r,?_⟩
  intro β Δ e inc w _ hq hl hr
  let d := fun i => (z (e i)).x.X.d
  have test : Num Δ (fun i => bit ((w i).q ≤ d i)) := by
    apply ((v.data.origin.degree.weaken inc).iteLt hq (Num.const Δ 0) (Num.const Δ 1)).congr
    intro i
    by_cases h : d i < (w i).q
    · exact (ite_eq_left h).trans (by simp [bit,Nat.not_le.mpr h])
    exact (ite_eq_right h).trans (by simp [bit,Nat.le_of_not_gt h])
  apply Plays.cases test
  · let f := @Subtype.val β (fun i => (w i).q ≤ d i)
    have sub : Inclusion Δ (Δ.reindex f) f := ⟨id,fun _ _ => rfl⟩
    have t := ((v.pull inc).pull sub).sent r (fun i => w (f i)) (fun i => i.property)
      (hq.weaken sub) (hl.weaken sub) (hr.weaken sub)
    exact t.play.congr (fun i => (z (e (f i))).step r (w (f i)) i.property)
      (fun i => (z (e (f i))).response r (w (f i)) i.property)
  let f := @Subtype.val β (fun i => ¬ (w i).q ≤ d i)
  exact (Plays.done (Word.bit (Δ.reindex f) false)).congr
    (fun i => ((z (e (f i))).skip r (w (f i)) i.property).1)
    (fun i => ((z (e (f i))).skip r (w (f i)) i.property).2)

theorem execute : Labelled.Runs Γ (fun i => (z i).problem r (v.data.bound i)) :=
  Labelled.Clusters.solver _ ⟨v.framed r,(v.base r).start⟩ (v.live r)

end Visible

end GI.LogSquared.Wide.Wire.RelativeJointPlay
end
