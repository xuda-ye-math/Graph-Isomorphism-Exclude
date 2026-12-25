module

public import GIMachine.Driver.Frames
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIReduce.Vector.Affine.Search.Run

@[expose] public section

/-!
# Framed report of the visible-section search

The first bit selects a shortened answer or a perfect section.
All three parts of a section use the original faithful numbering.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open GI.Faithful GI.Vector.Affine

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : Job M} (u : M.G →* Perm m)

def seedBytes (w : x.Seed) :=
  Driver.frame ((Codec.permutation m).list.put (w.lower.gens.map u)) ++
    (Driver.frame ((Codec.permutation m).list.put (w.upper.gens.map u)) ++
      Driver.frame ((Codec.permutation m).put (u w.seed)))

def dispatch : x.Reply ⊕ x.Seed → Bits
  | .inl b => false :: Driver.frame (Solvable.reply u b.answer)
  | .inr w => true :: seedBytes u w

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
