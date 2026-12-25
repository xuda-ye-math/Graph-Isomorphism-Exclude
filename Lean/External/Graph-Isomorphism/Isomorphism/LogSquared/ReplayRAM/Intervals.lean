module

public import Isomorphism.LogSquared.ReplayRAM.Record

@[expose] public section

/-! # Realize a faithful query on all of its return intervals -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

namespace Engine

open GI.Quartic.OrdinaryRAM.Regular.Layers (Script)
variable {ok : Deck → Prop} {k : ℕ} (E : Engine ok k) {x : Deck}

variable {d : ℕ} {j : Faithful.Input d}

variable {f : Children j}

theorem intervals (p : Plan j) {z : Bits} {e : Entry}
    (ha : Stream E.next k d (E.fee x) (j.encodeReply (p.run f)) (tapeOf p f) z)
    (hs : E.Starts x z e) :
    ∃ n, Intervals (L := LogSquared.frame d) (regs k) E.driver (ready k) (wire d)
      j f p e n ∧ n ≤ ((p.requests f).length+1) * E.turn x := by
  induction p generalizing e z with
  | done u =>
    change Stream _ _ _ _ _ [] _ at ha
    cases ha
    refine ⟨_,.done (n := 1 + E.rate x + (33*E.fee x+22)) ?_,?_⟩
    · exact fun s h _ l => E.done hs s h l
    · simpa only [Query.requests,List.length_nil,Nat.zero_add,one_mul,turn]
        using Nat.add_le_add_right (ticks e) (1 + E.rate x + (33*E.fee x+22))
  | charge w p ih =>
    obtain ⟨n,run,price⟩ := ih ha hs
    exact ⟨n,.charge w run,price⟩
  | ask y c ih =>
    rw [tape_ask] at ha
    cases ha with
    | ask hw run tail =>
      obtain ⟨n,a,price⟩ := ih (f y) tail (E.resume hw run)
      refine ⟨_,.ask (n := 1 + E.rate x + (33*E.fee x+22)) ?_ a,?_⟩
      · exact fun s h _ l => E.ask hw hs s h l
      · rw [Query.requests,List.length_cons,Nat.succ_mul _ (E.turn x)]
        rw [Nat.add_comm _ (E.turn x)]
        exact Nat.add_le_add (Nat.add_le_add_right (ticks e) _) price

def elapsed (x : Deck) := (x.log.length + 1) * E.turn x

theorem realize (p : Plan j) (hx : ok (record p f)) :
    ∃ n, Intervals (L := LogSquared.frame d) (regs k) E.driver (ready k) (wire d)
      j f p (.start ((wire d).request j)) n ∧ n ≤ E.elapsed (record p f) := by
  rw [elapsed,show (record p f).log.length = (p.requests f).length from tape_length p f]
  obtain ⟨z,r,t⟩ := E.start hx
  exact E.intervals p t r

end Engine

end GI.LogSquared.Replay
end
