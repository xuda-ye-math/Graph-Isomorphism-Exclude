module

public import GIReduce.Graph.Rooted.Coordinates
public import GIReduce.Graph.Rooted.Pair.Label

@[expose] public section

/-!
# Reading the answer from a final generator table

Select the first row moving the source root. Its entries are ranks
among the reached vertices. Invert those ranks before subtracting the
offset of the right component and converting to one-based wire labels.
-/

namespace GI.Graph.Rooted.Pair

/-- The mask on generator rows for one distinguished point. -/
def movers (t : Table) (a : ℕ) : Domain :=
  ⟨t.count, fun i => if t.image i a = a then 0 else 1⟩

/-- Return to the original vertex labels, recovering gaps in the mask. -/
def imageLabel (p : Picture) (t : Table) (row i : ℕ) : ℕ :=
  p.oldDomain.select (t.image row (p.oldDomain.rank i))

def value (n : ℕ) (p : Picture) (t : Table) (row i : ℕ) : ℕ :=
  if p.old i = 1 then imageLabel p t row i - n + 1 else 0

def finish (n a : ℕ) (p : Picture) (t : Table) : Bits :=
  let d := movers t (p.oldDomain.rank a)
  if d.size = 0 then [false] else
    true :: (Codec.nat.vector n).put (fun i => value n p t (d.select 0) i.val)

end GI.Graph.Rooted.Pair
