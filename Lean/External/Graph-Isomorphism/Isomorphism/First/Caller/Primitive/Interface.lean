module

public import Isomorphism.First.Caller.Primitive.Selector
public import Isomorphism.First.Caller.Primitive.Dialogue
public import Isomorphism.First.Caller.Adjusted.Frame

@[expose] public section

/-!
# Two disjoint services after choosing the first factor

Each branch runs on the first image generators followed by the
adjusted packet. Both produce the faithful coordinates of a compact
stabilizer answer. The cost includes the reserve for a long block
and the actual requests of that branch alone.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive

open GI.RAM GI.RAM.First.Sweep GI.Tables

abbrev AutFamily (a : ℕ) := ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a

variable {d a : ℕ} {r : Rates} {α : Type}

def services (r : Rates) (A : AutFamily a) :
    Orbits.Services (Fixed.Prefix.finalRates r a) 10 :=
  fun d hd => Fixed.Prefix.service r hd (A d hd)

def work (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r)
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10)
    (D : Dialogue r w h hf α) :=
  cost w h hf f D + (adjustInput x).length + limit (w.firstBase h hf) (w.firstTable h hf) 10

structure AffineBlock (deg k : ℕ) (r : Rates) (aut : AutFamily a) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (Fixed.Prefix.finalRates r a)),
    (∀ q : w.FirstTask h hf (Fixed.Prefix.finalRates r a), q.val.Good w.p (f q)) →
    ∀ x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10, x.Valid →
      let F := picked r hd (aut d hd) x
      ∀ ha : IsMulCommutative F.U,
      let D := affine (Fixed.Prefix.engine r hd (aut d hd)) hd (aut d hd)
        (Fixed.Prefix.merge r hd (aut d hd)) x F ha
      ∀ s, (localPort (deg+13)).prepared d s → s.reg (30+deg) = Orbits.bits w h hf →
        s.reg (42+deg) = (adjustInput x).reverse →
        LocalRun (Resolve.rawPort k w h hf f) code
          (s.set 0 (factorInput (Fixed.task x) F x.restricted))
          (s.set 0 (AdjustedBlock.answer x (D.run f))) (D.requests f)
          (A * (work w h hf f x D)^b)

structure DirectBlock (deg k : ℕ) (r : Rates) (aut : AutFamily a) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (Fixed.Prefix.finalRates r a)),
    (∀ q : w.FirstTask h hf (Fixed.Prefix.finalRates r a), q.val.Good w.p (f q)) →
    ∀ x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10, x.Valid →
      let F := picked r hd (aut d hd) x
      ∀ ha : ¬ IsMulCommutative F.U,
      let D := direct (Fixed.Prefix.merge r hd (aut d hd)) x F a ha
      ∀ s, (localPort (deg+13)).prepared d s → s.reg (30+deg) = Orbits.bits w h hf →
        s.reg (42+deg) = (adjustInput x).reverse →
        LocalRun (Resolve.rawPort k w h hf f) code
          (s.set 0 (factorInput (Fixed.task x) F x.restricted))
          (s.set 0 (AdjustedBlock.answer x (D.run f))) (D.requests f)
          (A * (work w h hf f x D)^b)

end GI.Graph.FirstPlans.Frame.Layers.Primitive
