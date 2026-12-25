module

public import GIMachine.Quartic.Affine.Induced.Numbered
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-!
# The packet and reply of an ordered affine view

If the visible point list is the exact base order, both the job and
its response have identical encodings on that view and on the frame's
canonical numbered domain. The degree equality is used before changing
the permutation map, so no casts survive in either word.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent.View

open GI.Faithful GI.Vector.Affine

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d}
    {u : M.G →* Perm m} (v : View M u)

include v

theorem numbered_packet (x : Job M) : packet u x = packet M.numberedDomain.ρ.toPerm x := by
  have e := v.size
  subst m
  have h := v.numbered_eq
  subst u
  rfl

theorem numbered_reply (r : Option (GeneratorCoset M.G)) :
    Solvable.reply M.numberedDomain.ρ.toPerm r = Solvable.reply u r := by
  have e := v.size
  subst m
  have h := v.numbered_eq
  subst u
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Descent.View
