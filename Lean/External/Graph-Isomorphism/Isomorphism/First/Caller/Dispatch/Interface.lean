module

public import Isomorphism.First.Caller.Listed.Interface
public import Isomorphism.First.Caller.Wreath.Short
public import Isomorphism.First.Caller.Align.Size
public import Isomorphism.First.Caller.Layer.Size
public import GIMachine.First.Cap.Launch

@[expose] public section

/-!
# The aligned long-block interface

Only an image-list overflow invokes the residual primitive service.
Its word describes the original faithful columns, the parent shift,
the child action of the stabilizer and the entire aligned grid.
All machine calls are recorded in the raw numbered port.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {r : Rates} {d a : ℕ}

def ready (deg : ℕ) (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (s : State) :=
  (localPort (deg+12)).prepared d s ∧ s.reg (30+deg) = Orbits.bits w h hf

theorem ready.set {deg : ℕ} {w : Payload} {h : GammaHat d w.baseGroup}
    {hf : w.FaithfulFirst} {s : State} (hr : ready deg w h hf s) (v : Bits) :
    ready deg w h hf (s.set 0 v) := by
  refine ⟨⟨fun i hi => ?_,hr.1.2⟩,?_⟩
  · rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hr.1.1 i hi
  · rw [State.set_other _ (show 30+deg ≠ 0 by omega),hr.2]

def longCost (a : ℕ) (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r)
    (D : Orbits.Task r w h hf) (raw : Bits) :=
  Orbits.cost w h hf f D + raw.length + limit (w.firstBase h hf) (w.firstTable h hf) a

structure ResidualBlock (deg k : ℕ) (M : Orbits.Services r a) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r),
    (∀ q : w.FirstTask h hf r, q.val.Good w.p (f q)) →
    ∀ x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) a, x.Valid →
      let R := w.firstBase h hf
      let D := (M d hd).expand R (w.firstTable h hf) x
      let raw := alignedRaw R x.p x.a x.c x.u
      ∀ s, ready deg w h hf s → s.reg 0 = raw →
        LocalRun (Resolve.rawPort k w h hf f) code s
          (s.set 0 (Orbits.wire w h hf (D.run f))) (D.requests f)
          (A * (longCost a w h hf f D raw)^b)

structure Long (deg k : ℕ) (M : Orbits.Services r a) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r),
    (∀ q : w.FirstTask h hf r, q.val.Good w.p (f q)) →
    ∀ {n m : ℕ} {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
      (p : Layer ρ σ) (i : Fin m) (c : Cells w.baseGroup n) (u : w.baseGroup)
      (hn : n ≤ (w.firstTable h hf).rows) (hp : (p.children i).action.Primitive)
      (hl : ¬ (p.children i).points.length ≤ d),
      Compatible ρ (entries c) → SmallCells w.p c →
      let R := w.firstBase h hf
      let D := p.dispatch R i c u (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd)
        hn hp hl (M d hd)
      let raw := alignedRaw R p i c u
      ∀ s, ready deg w h hf s → s.reg 0 = raw →
        LocalRun (Resolve.rawPort k w h hf f) code s
          (s.set 0 (Orbits.wire w h hf (D.run f))) (D.requests f)
          (A * (longCost a w h hf f D raw)^b)

end GI.Graph.FirstPlans.Frame.Layers
