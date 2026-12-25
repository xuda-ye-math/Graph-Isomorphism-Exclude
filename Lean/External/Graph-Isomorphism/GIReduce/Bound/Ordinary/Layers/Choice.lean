module

public import GIReduce.Bound.Ordinary.Layers.Vector
public import GIReduce.Bound.Ordinary.Perfect.Price
public import GIReduce.Bound.Ordinary.Linear.Hard

@[expose] public section

/-!
# Decisions at the end of each cheap run

Use the bounded affine service on a small elementary section, or
the diagonal question on a perfect section of small multiplicity.
In the other cases the obstruction records the failed numerical
test as well as the witnesses for the large section.
-/

namespace GI.Faithful.Ordinary.Layers

open GI.Faithful.Layer GI.Faithful.Inflated

variable {d : ℕ} {j : Internal d} (F : Frame j) (hd : 5 ≤ d) (c : Rules)
  (B U : Slice (j.single hd).J)

inductive Mode
  | vector (hb : j.cover.denominator ≤ B.group) (v : B.VectorLayer U)
      (small : Bounded (j.single hd) B U c.index)
  | chief (w : PerfectStep B U) (narrow : Perfect.Narrow F hd c w)

inductive Failure
  | vector (v : B.VectorLayer U)
      (large : (d+2+Nat.clog 2 (j.single hd).measure)^c.index < Nat.clog 2 (B.width U))
  | chief (w : PerfectStep B U)
      (wide : (F.meanCount hd+1)*c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)
        < w.multiplicity)

def choose (hb : j.cover.denominator ≤ B.group) (hu : B.group < U.group)
    (hc : B.Classified U) : Mode F hd c B U ⊕ Failure F hd c B U := by
  letI := U.leTest (B.derived U)
  if hl : U.group ≤ (B.derived U).group then
    let w := Inflated.perfect hb hu hl hc
    if hs : Perfect.Narrow F hd c w then exact .inl (.chief w hs)
    else exact .inr (.chief w (lt_of_not_ge hs))
  else
    let v := B.vectorLayer U hu (Inflated.elementary hl hc)
    if hs : Bounded (j.single hd) B U c.index then exact .inl (.vector hb v hs)
    else exact .inr (.vector v (lt_of_not_ge hs))

abbrev Run (B : Slice (j.single hd).J) :=
  Stairs (Frame.allowance (j := j) hd) (F.goal hd) B

structure Obstacle (B : Slice (j.single hd).J) where
  z : B.Found (F.goal hd)
  large : Frame.allowance (j := j) hd < B.width z.upper
  hard : B.NoSolvable z.upper
  reason : Failure F hd c B z.upper

inductive Path {J : TopBase d} (T : Slice J) (cap : ℕ)
    (Next : Slice J → Slice J → Type) (Stop : Slice J → Type) : Slice J → Type
  | done {B : Slice J} (p : Stairs cap T B) (he : p.last.group = T.group) :
      Path T cap Next Stop B
  | stop {B : Slice J} (p : Stairs cap T B) (blocked : Stop p.last) :
      Path T cap Next Stop B
  | step {B : Slice J} (p : Stairs cap T B) (z : p.last.Found T)
      (m : Next p.last z.upper) (next : Path T cap Next Stop z.upper) :
      Path T cap Next Stop B

abbrev Chain := Path (F.goal hd) (Frame.allowance (j := j) hd)
  (Mode F hd c) (Obstacle F hd c)

namespace Chain

def build (B : Slice (j.single hd).J) (hb : j.cover.denominator ≤ B.group) (ht : B.group ≤ F.kernel) :
    Chain F hd c B := by
  let p : Run F hd B := Stairs.build _ _ _ ht
  letI := (F.goal hd).leTest p.last
  if he : (F.goal hd).group ≤ p.last.group then exact .done p (le_antisymm p.contained he)
  else
    let o := p.obstruction (fun h => he h.ge)
    let z := o.val
    match choose F hd c p.last z.upper (hb.trans p.ascending) z.strict z.classified with
    | .inl m =>
        exact .step p z m (build z.upper ((hb.trans p.ascending).trans z.strict.le) z.small)
    | .inr w => exact .stop p ⟨z,o.property.1,o.property.2,w⟩
termination_by (F.goal hd).rank - B.rank
decreasing_by
  change (F.goal hd).rank - z.upper.rank < (F.goal hd).rank - B.rank
  have hs := B.rank_mono z.upper (lt_of_le_of_lt p.ascending z.strict)
  have hq := B.rank_mono (F.goal hd) (lt_of_lt_of_le
    (lt_of_le_of_lt p.ascending z.strict) z.small)
  omega

end Chain
end GI.Faithful.Ordinary.Layers
