module

public import GIMachine.First.Quartic.Restriction.Wire

@[expose] public section

/-!
# Inputs to the cell intersection and to the two rectangular transitions

The cell program receives the ambient presentation separately. The two
representatives are the fragment labels in the same order as the new
rectangular table. None of the parent row indices have to be transmitted.
-/

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

variable {H I J : Type} [Group H] {d p n m : ℕ} (R : Numbered d p H)
    (L : Side H I) (B : Side H J) (c : Grid H I J)


variable {M K P Q : Subgroup H}

def fragment (u : I × H) := (Codec.permutation p).put (R.action (u.2 * L.label u.1))

def request (l : Name P) (u : I × H) (v : J × H) :=
  First.Labels.pair (perms R l.gens)
    (First.Labels.pair (fragment R L u)
      (First.Labels.pair (fragment R B v) (cell R (c u.1 v.1))))

def groupData (l : Name M) := perms R l.gens

def refineData (e : Refinement M K P Q) :=
  First.Labels.pair (perms R e.lower.gens)
    (First.Labels.pair (perms R e.upper.gens) (perms R e.reps))

def envelope (header profile : Bits) := First.Labels.pair header
  (First.Labels.pair profile (rect R L B c))

end GI.RAM.First.Quartic.Restriction
