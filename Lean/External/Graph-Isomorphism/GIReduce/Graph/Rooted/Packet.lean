module

public import GIReduce.Graph.Controller.Reply

@[expose] public section

/-!
# Rectangular permutation packets

The three graph filters share this shape. All entries and array indices
are zero-based until encoding. The functions are total, with no condition
on indices outside the transmitted rectangles.
-/

namespace GI.Graph.Rooted

structure Packet where
  p : ℕ
  x : ℕ
  count : ℕ
  first : ℕ → ℕ → ℕ
  second : ℕ → ℕ → ℕ
  color : ℕ → ℕ

namespace Packet

def encode (a : Packet) : Bits :=
  Codec.nat.put a.p ++ Codec.nat.put a.x ++ Codec.nat.put a.count ++
    (List.range a.count).flatMap (fun i =>
      Codec.nat.put a.p ++
        (List.range a.p).flatMap (fun j => Codec.nat.put (a.first i j + 1)) ++
      Codec.nat.put a.x ++
        (List.range a.x).flatMap (fun j => Codec.nat.put (a.second i j + 1))) ++
    Codec.nat.put a.x ++ (List.range a.x).flatMap (fun i => Codec.nat.put (a.color i))

structure Exact (a : Packet) (w : Payload) : Prop where
  degree : a.p = w.p
  positions : a.x = w.x
  length : a.count = w.body.1.length
  faithful : ∀ i : Fin w.body.1.length, ∀ j : Fin w.p,
    a.first i.val j.val = ((w.body.1.get i).1 j).val
  action : ∀ i : Fin w.body.1.length, ∀ j : Fin w.x,
    a.second i.val j.val = ((w.body.1.get i).2 j).val
  colors : ∀ j : Fin w.x, a.color j.val = w.body.2 j

end Packet
end GI.Graph.Rooted
