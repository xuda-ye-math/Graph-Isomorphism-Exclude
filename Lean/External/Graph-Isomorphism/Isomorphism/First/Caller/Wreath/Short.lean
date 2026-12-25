module

public import Isomorphism.First.Caller.Wreath.Interface
public import Isomorphism.First.Caller.Align.Interface

@[expose] public section

/-!
# From the raw aligned grid to a short-layer answer

A failed matching makes no service call. The raw length is charged
separately because alignment constructs the stabilizer list even in
that case.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables

variable {G : Type} [Group G] {d s n m : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}

def matchedWord (R : Faithful.Numbered d s G) (p : Layer ρ σ) (a : Fin m)
    (c : Cells G n) (u : G) :=
  match e : (p.grid a c u).find with
  | none => [false]
  | some _ => true :: (First.Blocks.aligned R p a c u ((p.grid a c u).success e)).encode

structure Match (deg : ℕ) where
  program : Program
  A : ℕ
  b : ℕ
  run : ∀ {G : Type} [Group G] {d s n m : ℕ}
      {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
      (R : Faithful.Numbered d s G) (p : Layer ρ σ) (a : Fin m)
      (c : Cells G n) (u : G) (x : State),
    (∀ i, 30+deg ≤ i → x.reg i = []) →
    RunsTo program (x.set 0 (alignedRaw R p a c u)) (x.set 0 (matchedWord R p a c u))
      (A * ((alignedRaw R p a c u).length + 2)^b)

structure Short (deg k : ℕ) (r : Rates) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
      (f : w.FirstReplies h hf r), (∀ q : w.FirstTask h hf r, q.val.Good w.p (f q)) →
    ∀ {n m : ℕ} {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
      (p : Layer ρ σ) (a : Fin m) (c : Cells w.baseGroup n) (u : w.baseGroup)
      (hd : (p.children a).points.length ≤ d),
      (∀ i j, Compact w.p ((p.grid a c u).cell i j)) →
      let D := p.align (w.firstBase h hf) a c u r (w.firstTable h hf) hd
      let raw := alignedRaw (w.firstBase h hf) p a c u
      ∀ s, (localPort (deg+12)).prepared d s → s.reg 0 = raw →
        ∃ n, Block.Eval (Resolve.rawPort k w h hf f) code s
          (s.set 0 (Orbits.wire w h hf (D.run f))) n (D.requests f) ∧
          n ≤ A * (Orbits.cost w h hf f D + raw.length)^b

end GI.Graph.FirstPlans.Frame.Layers
