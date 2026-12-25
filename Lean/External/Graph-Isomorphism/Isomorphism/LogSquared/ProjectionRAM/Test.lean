module

public import Isomorphism.LogSquared.ProjectionRAM.Receive

@[expose] public section

/-! # A one-call transcript for faithful intersection on a short domain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Window
open GI.RAM.Quartic GI.RAM.ShortRead
namespace WindowCall
variable {v : ∀ i, Faithful.Input (d i)}


def request {D : ℕ} (y : Faithful.Input D) (hy : 2 ≤ y.degree) : Request :=
  ⟨y.degree,task y,(sq _).ge,GI.LogSquared.Chief.fits y hy⟩

variable (K : Cyclic.Block)

theorem compare (h : Word Γ (fun i => (v i).payload.encode)) (two : ∀ i, 2 ≤ (v i).degree) :
    Plays Γ (fun i => [(request (v i) (two i)).event K])
      (fun i => (v i).encodeReply (GI.LogSquared.Chief.test K (v i) (two i))) := by
  have a := Plays.ask (send (v := v) h) (fun i => ((request (v i) (two i)).event K).2)
  apply Plays.finish a
  intro β f hw
  exact receive (v := fun i => v (f i)) (h.reindex f)
    (fun i => K.solve (v (f i)).degree (task (v (f i))) (sq _).ge
      (GI.LogSquared.Chief.fits (v (f i)) (two (f i)))) hw

end WindowCall

end GI.LogSquared.ProjectionRAM
end
