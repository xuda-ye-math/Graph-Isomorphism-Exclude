module

public import GIReduce.Bound.Ordinary.Internalize

@[expose] public section

/-!
# The uncompressed payload of a short intersection

All four generator lists and the two representatives use the same
numbered source action. The quotient map is kept by the parent.
-/

namespace GI.Faithful.Short

def raw {d : ℕ} (r : Short d) : Payload :=
  ⟨r.sourceDegree,r.numbered.gens.map r.onSource,r.relations.map r.onSource,
    r.left.project r.onSource,r.right.project r.onSource⟩

end GI.Faithful.Short
