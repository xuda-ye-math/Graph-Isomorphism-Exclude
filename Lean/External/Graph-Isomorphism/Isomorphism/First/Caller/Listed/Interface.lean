module

public import Isomorphism.First.Caller.Align.Interface
public import Isomorphism.First.Caller.Layer.Cell
public import GIReduce.Table.Listed.Merge

@[expose] public section

/-!
# The listed branch of a hierarchy cell

The first packet consists of the ordered lifts of the child action.
The second is the raw aligned matrix. The actual layer algorithm can
use the same stabilizer repeatedly and can also present an empty list.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables GI.Faithful

variable {G : Type} [Group G] {n m d s : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (a : Fin m)

def lifts (l : List (σ.stabilizer a)) :=
  l.map (fun g => (R.action g.val,(p.children a).action.toPerm g))

def listedInput (c : Cells G n) (u : G) (l : List (σ.stabilizer a)) :=
  (Tables.Packet.columnCodec s (p.children a).points.length).list.put (lifts R p a l) ++
    alignedRaw R p a c u

structure ListedBlock (deg k : ℕ) (r : Rates) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Graph.Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r),
      (∀ q : w.FirstTask h hf r, q.val.Good w.p (f q)) →
    ∀ {n m : ℕ} {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
      (p : Layer ρ σ) (a : Fin m) (c : Cells w.baseGroup n) (u : w.baseGroup)
      (l : List (σ.stabilizer a)), n ≤ (w.firstTable h hf).rows → SmallCells w.p c →
      let R := w.firstBase h hf
      let D := p.listed R a c u r (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd) l
      ∀ s, (localPort (deg+12)).prepared d s → s.reg (30+deg) = Orbits.bits w h hf →
        s.reg 0 = listedInput R p a c u l →
        ∃ n, Block.Eval (Resolve.rawPort k w h hf f) code s
          (s.set 0 (Orbits.wire w h hf (D.run f))) n (D.requests f) ∧
          n ≤ A * (Orbits.cost w h hf f D + l.length + (alignedRaw R p a c u).length)^b

end GI.Graph.FirstPlans.Frame.Layers
