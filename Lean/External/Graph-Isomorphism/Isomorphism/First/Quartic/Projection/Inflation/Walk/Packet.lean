module

public import Isomorphism.First.Quartic.Projection.Ordinary
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs
public import GIReduce.Bound.Inflation.Plan

@[expose] public section

/-!
# Words for the reverse inflation walk

A plan starts with its terminal slice. The remaining frames are
ordered from larger to smaller denominators. A row contains the
operation tag and the two lists of short normal generators.
Intermediate answers are paired permutations on the original
faithful domain. The visit counter is accounting data only.
-/

namespace GI.RAM.QuarticProjection.Inflation

open GI.Faithful GI.Faithful.Layer GI.Faithful.Inflated

variable {d cap : ℕ} {J : TopBase d}

def slice (B : Slice J) :=
  (Codec.permutation J.degree).list.put (B.gens.map J.cover.group.subtype)

def tag {B U : Slice J} : Mode cap B U → Bits
  | .basic (.listed _) => [false,false]
  | .basic (.linear _ _) => [false,true]
  | .vector _ _ _ => [true,false]
  | .chief _ _ => [true,true]

def row (B U : Slice J) (m : Mode cap B U) :=
  tag m ++ (Driver.frame (slice B) ++ slice U)

def plan : {B : Slice J} → Chain cap B → Bits
  | _, .done B _ => Driver.frame (slice B)
  | _, .step B z m next => plan next ++ Driver.frame (row B z.upper m)

def payload (N : ℕ) (t : TopQuestion d) (B U : Slice t.J) (z : t.AtSlice U) :=
  Driver.frame (capped N t) ++ (Driver.frame (slice B) ++
    (Driver.frame (slice U) ++ Cyclic.pairs t z.data))

def initial (N : ℕ) (t : TopQuestion d) (B : Slice t.J) :=
  Driver.frame (capped N t) ++ slice B

abbrev ShortAt {t : TopQuestion d} {U : Slice t.J} (z : t.AtSlice U) :=
  ∀ a, z.data.answer = some a → a.generators.length ≤ t.measure^108

end GI.RAM.QuarticProjection.Inflation
