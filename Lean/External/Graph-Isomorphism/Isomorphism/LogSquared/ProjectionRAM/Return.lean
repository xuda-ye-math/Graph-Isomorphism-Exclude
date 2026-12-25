module

public import Isomorphism.LogSquared.ProjectionRAM.Packet
public import Isomorphism.LogSquared.ProjectionRAM.Account

@[expose] public section

/-! # Lift the successful response and preserve a prior rejection -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.Faithful.Layer GI.Simple GI.Tables.Fixed
open GI.Enumeration.Inflation (orderPower)
open GI.RAM.QuarticProjection.SingleExponential.Chief (SectionData ready Case)
open GI.RAM.QuarticProjection.Inflation.Chief (View)
open GI.RAM.First.Affine.Chart
namespace Selected
variable {x : α → Case}
open GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.QuarticProjection.Inflation.Chief (generators restored)
variable (main : GI.CFSG) (K : GI.LogSquared.Cyclic.Block)


abbrev reply (u : Case) :=
  Chief.test K (packet main u) (Chief.two _ _ _)

def pulled (u : Case) :=
  Pullback.reply (Wreath.square u.t.faithful)
    (Inflated.restore (number main u) (Inflated.image u.t (action main u)) (pair u)
      u.t.faithful u.t.faithful_injective (reply main K u))

def result (u : Case) := Chief.compare K (action main u) u.z u.N

theorem after_eq (u : Case) :
    (if (GI.RAM.QuarticProjection.Cyclic.pairs u.t u.z.data).headD false then pulled main K u else [false]) =
      GI.RAM.QuarticProjection.Cyclic.pairs u.t (result main K u).data := by
  symm
  unfold result Chief.compare
  split
  · rename_i h
    unfold GI.RAM.QuarticProjection.Cyclic.pairs Pullback.reply
    conv_rhs => rw [h]
    rfl
  · rename_i z h
    unfold pulled reply packet pair GI.RAM.QuarticProjection.Cyclic.pairs Pullback.reply
    conv_rhs => rw [h]
    rfl

namespace Seen
variable (h : Seen Γ x)
include h

theorem lift (w : Word Γ (fun i => (packet main (x i)).encodeReply (reply main K (x i)))) :
    Word Γ (fun i => pulled main K (x i)) :=
  restored (m := fun i => (x i).t.points) (d := fun i => Inflated.degree (x i).d (x i).N)
    (G := fun i => (x i).t.Source) (H := fun i => Inflated.Target (x i).t (action main (x i)))
    (n := fun i => (x i).t.q + (x i).t.q * (action main (x i)).n)
    (fun i => number main (x i)) (h.small main)
    (fun i => Inflated.image (x i).t (action main (x i))) (fun i => pair (x i)) (h.image main)
    (fun i => (x i).t.faithful) (fun i => (x i).t.faithful_injective) h.points h.source
    (fun i => reply main K (x i)) w

theorem exchange : Plays Γ (fun i => [(request main (x i)).event K])
    (fun i => GI.RAM.QuarticProjection.Cyclic.pairs (x i).t (result main K (x i)).data) := by
  apply Plays.finish (WindowCall.compare (v := fun i => packet main (x i)) K
    (h.send main) (fun _ => Chief.two _ _ _))
  intro β f hw
  have e := h.reindex f
  exact (e.pairs.iteTop (e.lift main K hw) (Word.bit _ false)).congr
    fun i => after_eq main K (x (f i))

end Seen
end Selected

end GI.LogSquared.ProjectionRAM
end
