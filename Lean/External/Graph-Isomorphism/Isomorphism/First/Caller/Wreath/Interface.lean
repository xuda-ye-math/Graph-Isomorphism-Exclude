module

public import GIMachine.First.Wreath.Data
public import Isomorphism.First.Caller.Layer.Interface
public import Isomorphism.First.Caller.Orbit.Cost

@[expose] public section

/-!
# The matched-cell step of a hierarchy

The source matrix is already aligned by a transporter. The word in
slot zero contains the matched packet, and all outer frame registers
are restored when the answer has been recompressed.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables

variable {d n m : ℕ} (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) {ρ : RightAction w.baseGroup (Fin n)}
    {σ : RightAction w.baseGroup (Fin m)}

def alignedWord (p : Layer ρ σ) (a : Fin m) (c : Cells w.baseGroup n)
    (u : w.baseGroup) (z : (p.grid a c u).Assignment) :=
  (First.Blocks.aligned (w.firstBase h hf) p a c u z).encode

structure Send (deg k : ℕ) (r : Rates) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
      (f : w.FirstReplies h hf r), (∀ q : w.FirstTask h hf r, q.val.Good w.p (f q)) →
    ∀ {n m : ℕ} {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
      (p : Layer ρ σ) (a : Fin m) (c : Cells w.baseGroup n) (u : w.baseGroup)
      (hd : (p.children a).points.length ≤ d) (z : (p.grid a c u).Assignment),
      (∀ i j, Compact w.p ((p.grid a c u).cell i j)) →
      let D := p.send (w.firstBase h hf) a c u r (w.firstTable h hf) hd z
      ∀ s, (localPort (deg+12)).prepared d s → s.reg 0 = alignedWord w h hf p a c u z →
        ∃ n, Block.Eval (Resolve.rawPort k w h hf f) code s
          (s.set 0 (Orbits.wire w h hf (D.run f))) n (D.requests f) ∧
          n ≤ A * (Orbits.cost w h hf f D)^b

end GI.Graph.FirstPlans.Frame.Layers
