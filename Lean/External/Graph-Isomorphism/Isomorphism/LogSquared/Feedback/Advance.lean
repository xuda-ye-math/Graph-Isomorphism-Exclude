module

public import Isomorphism.LogSquared.Feedback.Turn

@[expose] public section

/-!
# Reconstituting the chronological tape after a reply

The general stack operation returns a marker, a framed snapshot and
the raw reply. Frame the reply before appending it to the old tape.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.CoreRAM

namespace Deck

def resumed (history reply : Bits) := true :: (Driver.frame history ++ reply)

theorem advance :
    Transform (fun z : Deck × Script × Bits × Bits => resumed (z.1.saved z.2.1) z.2.2.2)
      (fun z => z.1.saved (z.2.1 ++ [z.2.2])) := by
  intro α Γ e hw
  have h := (hw.drop (Num.const Γ 1)).congr (fun i =>
    First.Quartic.LabelStack.frame_eq ((e i).1.saved (e i).2.1) (e i).2.2.2)
  obtain ⟨prev,reply⟩ := readPair h
  obtain ⟨packet,old⟩ := readPair prev
  have next := old.append (reply.length.put.append reply)
  apply (writePair packet next).congr
  intro i
  simp only [saved,tape,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,Driver.frame_word]

theorem start :
    Block Deck.d Deck.body (fun x => x.saved []) := by
  apply CoreRAM.compile
  intro α Γ e hw
  exact writePair hw (Word.const Γ [])

end Deck

end GI.LogSquared.Feedback
end
