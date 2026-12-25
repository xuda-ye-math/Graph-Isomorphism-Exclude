module

public import Isomorphism.First.Caller.Image.Program
public import GIReduce.Table.Fixed.Prefix.Service

@[expose] public section

/-!
# Numbered interface for the first normal factor

The threshold is calculated by the cap routine and supplied in unary.
The result is the ordered generator list in the image's own coordinates.
The same program must serve all choices of price parameters.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables

def firstData {d a : ℕ} {x : Fixed.ImageTask d a} (F : Fixed.First x) :=
  Codec.nat.put x.b ++ (Codec.permutation x.b).list.put (F.gens.map x.P.subtype)

def finderInput {d a : ℕ} (x : Fixed.ImageTask d a) :=
  Codec.nat.put (Fixed.SplitWork.threshold x) ++ imageData x

structure FinderRoutine where
  program : ℕ → Program
  A : ℕ → ℕ
  b : ℕ
  run : ∀ k {d a : ℕ} (r : Rates) (hd : 5 ≤ d) (aut : Simple.ExceptionalAut.{0} d a)
    (x : Fixed.ImageTask d 10) (s : State), First.low s → First.high k s →
    let F := ((Fixed.Prefix.engine r hd aut).first.choose x).1
    RunsTo (program k) (s.set 0 (finderInput x)) (s.set 0 (firstData F))
      (A k * (Fixed.SplitWork.threshold x+2)^b)

end GI.Graph.FirstPlans.Frame.Layers
