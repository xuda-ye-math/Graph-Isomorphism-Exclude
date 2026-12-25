module

public import Isomorphism.First.Caller.Resolve.Interface
public import GIReduce.Table.Primitive.Reduction

@[expose] public section

/-!
# Interfaces for the outer orbit loop

Every subroutine returns an optional coset in the faithful action.
Register 30 plus the outer frame size retains the original packet.
The other three loop registers hold the index, remaining count and
saved accumulator. Subroutines must restore these registers.
-/

namespace GI.Graph.FirstPlans.Frame.Orbits

open GI.RAM GI.Tables GI.Faithful

variable {d : ℕ} {r : Rates} (w : Graph.Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst)

def bits := ((w.firstTable h hf).packet (w.firstBase h hf)).encode

def wire (z : Tables.Answer w.baseGroup) :=
  (Faithful.Payload.cosetCodec w.p).option.put
    (z.map (GeneratorCoset.project (w.firstBase h hf).action))

def cost (f : w.FirstReplies h hf r)
    (D : One.Dialogue r (w.firstBase h hf) (w.firstTable h hf)) :=
  (bits w h hf).length + 2 + d + D.localCost f +
    ((D.requests f).map (Resolve.volume w h hf)).sum

def Ready (deg : ℕ) (s : State) :=
  (localPort (deg+4)).prepared d s ∧ s.reg (30+deg) = bits w h hf

structure Meet (deg k : ℕ) (r : Rates) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Graph.Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r),
      (∀ q : w.FirstTask h hf r, q.val.Good w.p (f q)) →
    ∀ a z : Tables.Answer w.baseGroup, Compact w.p a → Compact w.p z →
      let D := Pair.meet (w.firstBase h hf) ((by decide : 1 ≤ 5).trans hd) r (w.firstTable h hf) a z
      ∀ s, Ready w h hf deg s → s.reg 0 = wire w h hf a ++ wire w h hf z →
        ∃ n, Block.Eval (Resolve.rawPort k w h hf f) code s
          (s.set 0 (wire w h hf (D.run f))) n (D.requests f) ∧
          n ≤ A * (cost w h hf f D)^b

end GI.Graph.FirstPlans.Frame.Orbits
