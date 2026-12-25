module

public import GIReduce.Bound.Small.Equalizer
public import GIReduce.Bound.Faithful

@[expose] public section

/-!
# Single-exponential intersection in a faithful degree

The local group is trivial. The positions are exactly the permutation
points of the cover. This also solves a lifted quotient intersection if
the cover itself is small, independently of its composition factors.
-/

namespace GI.Faithful

open GI.Position GI.Position.Batches GI.Position.Equalizer

namespace Positions

def numbers (n : ℕ) : Tables.Subset.Domain (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange n,List.mem_finRange⟩

end Positions

namespace Internal

variable {d : ℕ} (x : Internal d)

def faithfulMap : x.cover.group →* Wreath Unit (Fin x.degree) where
  toFun g := ⟨fun _ => 1,g.val⟩
  map_one' := rfl
  map_mul' _ _ := Wreath.ext (Subsingleton.elim _ _) rfl

theorem faithfulMap_injective : Function.Injective x.faithfulMap :=
  fun _ _ h => Subtype.ext (congrArg Wreath.outer h)

def anchors : Domain x.faithfulMap (Fin x.degree × Unit) :=
  Domain.regularDomain x.faithfulMap_injective (List.finRange _) [()] List.mem_finRange
    (by simp)

def pair : Coupling.Pair x.cover.group := ⟨x.left,x.right⟩

def direct : x.Reply := intersect x.anchors (Positions.numbers _) x.pair

theorem direct_good : x.Good x.direct := by
  refine ⟨intersect_exact _ _ _ x.faithfulMap_injective,?_⟩
  intro z hz
  exact (Positions.short x.anchors (Positions.numbers _) x.pair x.cover.group.subtype
    x.cover.group.subtype_injective hz).trans_eq (by rw [Nat.card_fin])

def visits := (run x.anchors (Positions.numbers _) x.pair).visits

theorem visits_bound : x.visits ≤ 2 ^ (6*x.degree) :=
  (Equalizer.visits _ _ _).trans_eq (by rw [Fintype.card_fin])

def scan (cap : ℕ) : Option x.Reply :=
  Relative.attempt x.left x.right x.cover.group.subtype x.cover.group.subtype_injective cap

theorem scan_good {cap : ℕ} {r : x.Reply} (hr : x.scan cap = some r) : x.Good r := by
  obtain ⟨he,_,hl⟩ := Relative.attempt_good _ _ _ _ _ hr
  exact ⟨he,hl⟩

theorem scan_iff (cap : ℕ) :
    (x.scan cap).isSome ↔ Relative.smaller x.left x.right ≤ cap :=
  Relative.attempt_iff _ _ _ _ _

end Internal
end GI.Faithful
