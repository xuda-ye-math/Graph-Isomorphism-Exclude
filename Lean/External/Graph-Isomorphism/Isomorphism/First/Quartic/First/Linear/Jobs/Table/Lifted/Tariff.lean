module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Chain

@[expose] public section

/-!
# The radical profile of an overflowing primitive image

The covering presentation does not affect the order locator. Its
radical is determined by the image and its actual degree. The local
area allowance is computed for each orbit in the traversal.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)


namespace PrimitiveCase

variable (c : PrimitiveCase)

abbrev Bundle := Row.Enumeration.Prepared c.image Row.Enumeration.familyExponent

abbrev Built (z : c.Bundle) :=
  ∀ F : Primitive.Abelian.Family Row.Enumeration.familyExponent,
    z.z = Affine.result (Row.seed 0) F c.x.hd c.image

theorem built : c.Built (Row.Enumeration.prepare (Row.seed 0) c.x.hd c.aut c.image) := Preparation.result (Row.seed 0) c.x.hd c.aut c.image

def source (z : c.Bundle) (h : c.Built z) : Cover.Source where
  d := c.x.d
  hd := c.x.hd
  x := c.image
  main := c.x.main
  z := z.z
  computed := h

end PrimitiveCase

end GI.Quartic.TableRAM.Lifted
