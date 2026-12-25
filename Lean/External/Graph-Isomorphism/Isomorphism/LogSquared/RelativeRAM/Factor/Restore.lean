module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Clip

@[expose] public section

/-! # Returning a factor answer to the parent group and shortening its generators -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.RAM.First.Quartic GI.RAM.ShortRead
open GI.Graph.FirstPlans.Frame.Layers (columns header)
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

theorem restore (a : ∀ i, Answer (Work.aligned (p i) (y i)).acting)
    (v : Word Γ (fun i => (Work.inner (p i) (y i)).reply (a i))) :
    Word Γ (fun i => (p i).x.reply ((Work.aligned (p i) (y i)).restore (p i).x.D (a i))) := by
  have t := Adjusted.transporter_word h.extended
  apply (Adjusted.shift_word false h.size t v).congr
  intro i
  change Adjusted.shift false _ _ (First.Meet.tag ((a i).map (GeneratorCoset.project
    (Work.localScope (p i) (y i)).base.action))) = First.Meet.tag
      (((Work.aligned (p i) (y i)).restore (p i).x.D (a i)).map
        (GeneratorCoset.project (p i).x.D.base.action))
  rw [Adjusted.shift_eq,Work.restore]
  rfl

theorem compress (a : ∀ i, Answer (Work.aligned (p i) (y i)).acting)
    (v : Word Γ (fun i => (Work.inner (p i) (y i)).reply (a i))) :
    Word Γ (fun i => (p i).x.reply (shrink (p i).x.D.base
      ((Work.aligned (p i) (y i)).restore (p i).x.D (a i)))) :=
  GI.Quartic.TableRAM.shrinkWord (fun i => (p i).x.D.base)
    (fun i => (Work.aligned (p i) (y i)).restore (p i).x.D (a i)) h.size (h.restore a v)

theorem single : Word Γ (fun i => (p i).x.reply (Factors.single (p i).x.D (y i))) := by
  let e : ∀ i, Fin (y i).degree := fun i => ⟨0,(y i).p.positive (y i).a⟩
  exact h.compress (fun i => Work.restricted (p i) (y i) (e i) (e i))
    (h.clipped e e (Num.const Γ 0) (Num.const Γ 0))

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
