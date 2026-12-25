module

public import Isomorphism.First.Alternative.Short.Compress.Reply
public import GIReduce.Bound.Intersection.Resolve

@[expose] public section

/-!
# Visible words for a second-pass projection

A positive reply consists of a numbered top coset preceded by a
single success bit. A negative reply uses the same word as a negative
answer to the original short request.
-/

namespace GI.Faithful.Short

variable {d : ℕ} (r : Short d)

def topWire (z : GeneratorCoset r.Top) : Bits :=
  (Payload.cosetCodec r.topDegree).put (z.project r.onTop)

def topReply (a : r.topQuestion.Reply) : Bits :=
  (Payload.cosetCodec r.topDegree).option.put (a.map (GeneratorCoset.project r.onTop))

theorem some_top (z : GeneratorCoset r.Top) : r.topReply (some z) = true :: r.topWire z := rfl

theorem none_top : r.topReply none = [false] := rfl

theorem negative : r.topReply none = r.wireReply none := rfl

end GI.Faithful.Short
