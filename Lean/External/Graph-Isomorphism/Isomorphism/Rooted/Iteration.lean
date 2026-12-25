module

public import Isomorphism.Rooted.Bounds.Prices
public import Isomorphism.Rooted.Checkpoint

@[expose] public section

/-!
# Running the three service sites and the frame update

Local commands always read the prepared degree register. The response
to one call is left in register zero and used in forming the next.
Each command starts with the same polynomial cap on visible data.
-/

namespace GI.Graph.Rooted

open RAM RAM.Rooted

variable {n deg d w x j : ℕ} {hd : 40 ≤ deg} {s t : State} {m data : Bits}
    {f : StringSolver d} {q₁ q₂ q₃ : Request d}

def Command.ask {F : State → State} (c : Command deg F) : Block :=
  .seq (.basic c.code) .call

theorem Command.invoke {F : State → State} (c : Command deg F)
    (h : RAM.Rooted.Ready deg n t) (free : Free deg s)
    (hey : s.reg deg = Codec.nat.put d) (q : Request d)
    (he : F t = s.set 0 q.payload.encode) :
    Run (channel deg hd) f c.ask t (s.set 0 (replyBits q (f q))) (1+c.fee n) [q] := by
  have body := c.execute h
  rw [he] at body
  exact (Run.basic body).seq (Run.invoke free hey q)

namespace Engine

variable (E : Engine deg)

def iteration : Block :=
  .seq E.equal.ask (.seq E.color.ask (.seq E.edge.ask (.basic E.next.code)))

theorem iteration_run (hd : 40 ≤ deg) (hs : s.reg 0 = [])
    (ready : RAM.Rooted.Ready deg (Pair.cap n) (frame s m x data (j+1)))
    (hey : (frame s m x data (j+1)).reg deg = Codec.nat.put d)
    (hf : Compressed f) (hw : w ≤ width n)
    (round : Round f (viewAt s m) x data w q₁ q₂ q₃) :
    Run (channel deg hd) f E.iteration (frame s m x data (j+1))
      (frame s (Pair.advance (viewAt s m)) ((viewAt s m).fresh.size*(viewAt s m).fresh.size)
        (replyBits q₃ (f q₃)) j) (E.roundFee n) [q₁,q₂,q₃] := by
  have size (q : Request d) (h : Fits w q) : (replyBits q (f q)).length ≤ Pair.cap n :=
    (Pair.data_bound hf hw h).trans (by unfold Pair.cap; omega)
  have a := E.equal.invoke (hd := hd) (f := f) ready ready.free hey q₁
    (by rw [first_frame,round.first])
  have b := E.color.invoke (hd := hd) (f := f)
    (ready.set (i := 0) (by omega) (size _ round.fitFirst)) ready.free hey q₂
    (by rw [second_frame,round.second])
  have c := E.edge.invoke (hd := hd) (f := f)
    (ready.set (i := 0) (by omega) (size _ round.fitSecond)) ready.free hey q₃
    (by rw [third_frame,round.third])
  have e := E.next.execute (ready.set (i := 0) (by omega) (size _ round.fitThird))
  rw [advance_frame hs] at e
  exact (a.seq (b.seq (c.seq (Run.basic e)))).mono (by unfold roundFee; omega)

end Engine
end GI.Graph.Rooted
