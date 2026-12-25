module

public import Isomorphism.LogSquared.ReplayRAM.Trace

@[expose] public section

/-! # Compute the next tag from a visible transcript -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Trace

def Visible (ok : Trace → Prop) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (x : α → Trace), (∀ i, ok (x i)) →
    Word Γ (fun i => (x i).full.input) →
    Plays Γ (fun i => (x i).full.log) (fun i => (x i).answer)

variable {ok : Trace → Prop}

theorem step (h : Visible ok) :
    Transform (fun c : Mark ok => c.x.saved c.pre) (fun c => c.x.signal c.pre c.rem) := by
  intro α Γ c hw
  obtain ⟨packet,history⟩ := readPair hw
  have res := (h (fun i => (c i).x) (fun i => (c i).valid) packet).next
    (fun i => (c i).pre.map Event.code) (fun i => (c i).rem.map Event.code)
    (fun i => (c i).x.split (c i).split) history
  unfold Deck.input expanded header at packet
  have d := (readNat (readNat packet).2).1
  have b := res.drop (Num.const Γ 1)
  have ask := (Word.bit Γ true).append (writePair hw
    (d.put.append (b.drop (Num.const Γ 1))))
  let f := Word.bit Γ false
  apply (res.iteTop (b.iteTop ask (f.append ask)) (f.append res)).congr
  intro i
  dsimp only
  cases (c i).rem with
  | nil => rfl
  | cons z l =>
    rcases z with ⟨t,q,r⟩
    cases t <;> simp only [List.map_cons,Event.code,event,List.headD_cons,ite_true,
      List.drop_succ_cons,List.drop_zero,signal,Driver.frame_word,List.cons_append,
      List.nil_append,pair,Labels.frame,header,full,Bool.false_eq_true,ite_false]

end Trace

end GI.LogSquared.Replay
end
