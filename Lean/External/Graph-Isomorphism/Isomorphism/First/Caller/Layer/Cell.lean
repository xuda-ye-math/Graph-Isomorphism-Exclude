module

public import Isomorphism.First.Caller.Layer.Interface
public import Isomorphism.First.Caller.Orbit.Cost
public import GIMachine.First.Sweep.Bounded

@[expose] public section

/-!
# Exact local interfaces for one layer of the hierarchy

The same reply function governs every ordered pair. The traversal owns
eight registers between the outer orbit frame and the cell frame.
Both blocks preserve the original packet needed by the raw port.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {r : Rates} {d a : ℕ} {α : Type}

abbrev Dialogue (r : Rates) (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (α : Type) :=
  Query (fun q : w.FirstTask h hf r => q.val.Reply) α

def cost (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r) (D : Dialogue r w h hf α) :=
  (Orbits.bits w h hf).length + 2 + d + D.localCost f +
    ((D.requests f).map (Resolve.volume w h hf)).sum

structure Cell (deg k : ℕ) (M : Orbits.Services r a) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r),
    (∀ q : w.FirstTask h hf r, q.val.Good w.p (f q)) →
    ∀ {n m : ℕ} {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
      (p : Layer ρ σ) (c : Cells w.baseGroup n) (hn : n ≤ (w.firstTable h hf).rows)
      (hp : ∀ i, (p.children i).action.Primitive),
      m < n → ρ.Transitive → Compatible ρ (entries c) → SmallCells w.p c →
      ∀ i j : Fin m,
      let R := w.firstBase h hf
      let D := p.resolve R i j c (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd) hn (hp i)
        (M d hd)
      ∀ s, (localPort (deg+12)).prepared d s → s.reg (30+deg) = Orbits.bits w h hf →
        s.reg 0 = Codec.nat.put i.val ++ (Codec.nat.put j.val ++ context R p c) →
        LocalRun (Resolve.rawPort k w h hf f) code s
          (s.set 0 (Orbits.wire w h hf (D.run f))) (D.requests f)
          (A * (Orbits.cost w h hf f D)^b)

structure Stage (deg k : ℕ) (M : Orbits.Services r a) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r),
    (∀ q : w.FirstTask h hf r, q.val.Good w.p (f q)) →
    ∀ {n m : ℕ} {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
      (p : Layer ρ σ) (c : Cells w.baseGroup n) (hn : n ≤ (w.firstTable h hf).rows)
      (hp : ∀ i, (p.children i).action.Primitive),
      m < n → ρ.Transitive → Compatible ρ (entries c) → SmallCells w.p c →
      let R := w.firstBase h hf
      let D := p.advance R c (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd) hn hp (M d hd)
      ∀ s, Orbits.Ready w h hf deg s → s.reg 0 = context R p c →
        LocalRun (Resolve.rawPort k w h hf f) code s
          (s.set 0 (packet R σ (D.run f)).encode) (D.requests f)
          (A * (cost w h hf f D)^b)

end GI.Graph.FirstPlans.Frame.Layers
