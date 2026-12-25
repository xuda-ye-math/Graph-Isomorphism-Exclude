module

public import Isomorphism.LogSquared.ExplicitRAM.Session
public import Isomorphism.First.Alternative.Short.Number.Program
public import Isomorphism.First.Alternative.Short.Compress.Visible
public import Isomorphism.First.Alternative.Short.Compress.Reply
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Rebase.HintQuestion
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Rebase.HintReply

@[expose] public section

/-!
# The ports of a projected table

Extend each local question with the denominator, number the resulting
permutations and compress before asking. The reply decodes on the same
numbering even for a negative answer.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame


namespace Transcript

variable {α : Type} {Γ : Context α} {x : α → Transcript} (main : GI.CFSG)

theorem ports (h : Given Γ (fun i => (x i).C)) :
    Lifted.Ports Γ (fun i => (x i).channel main) := by
  intro β Δ e addr he w _ word
  have g := h.extend e addr he
  let r := fun i => (x (e i)).small (w i)
  let a := fun i => (r i).internal
  have sent : Word Δ (fun i => (r i).encode) :=
    Rebase.hintQuestion (fun i => (x (e i)).R) (fun i => (x (e i)).H)
      (fun i => (w i).val) (fun i => (w i).small) g.gens g.relations
      (PermList.empty (fun i => (x (e i)).m)) word
  have packet : Word Δ (fun i => (a i).payload.encode) :=
    (First.FourLists.fields _ (ShortRead.raw_word (r := r) sent)).congr
      fun i => congrArg Payload.encode (Short.raw_compressed (r i))
  have p := Plays.ask packet (fun i => (a i).encodeReply ((x (e i)).f (a i)))
  apply p.finish
  intro γ t answer
  have raw := answer.congr fun i => ((r (t i)).extract_wire _).symm
  exact Rebase.hintResponse (fun i => (x (e (t i))).R) (fun i => (x (e (t i))).H)
    (fun i => (w (t i)).val) (fun i => (w (t i)).small)
    (fun i => (r (t i)).extract ((x (e (t i))).f _))
    (fun i => (r (t i)).extract_good _ ((x (e (t i))).good _))
    (sent.reindex t) raw

end Transcript
end GI.LogSquared.Explicit.Wire
end
