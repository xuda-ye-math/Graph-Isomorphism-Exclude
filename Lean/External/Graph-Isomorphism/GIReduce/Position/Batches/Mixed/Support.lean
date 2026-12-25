module

public import GIReduce.Position.Batches.Mixed.Domain
public import GIReduce.Position.Batches.Mixed.Generators

@[expose] public section

/-!
# Computing the two independent ambient subgroups

A point stabilizer computation fixes all identity points outside the
specified support. Applied to the retained positions this gives the
whole complementary group, regardless of the actual subgroup. Applied
to the batch it gives a short list from which to enumerate the batch.
-/

namespace GI.Position.Batches.Mixed.Layout

universe v
variable {G X : Type v} {ι P : Type*} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
  (A : Layout G X ι) [Fintype P] [DecidableEq P]
  (R : Domain A.action P) (xs : List X) (s : List A.ambient)
  (hx : ∀ i, i ∈ xs) (hs : listGroup s = ⊤) (B : Finset X)

def supported : List A.ambient :=
  insideList xs R.action R.anchor s R.points B

include hx hs in
theorem supported_group : listGroup (A.supported R xs s B) = A.batch B :=
  insideList_correct _ _ _ _ _ _ R.exact hx R.injective hs R.complete B

theorem supported_length :
    (A.supported R xs s B).length ≤ s.length + (xs.length + R.points.length)*Fintype.card P := by
  refine (Sift.fastPointwise_length _ _ _
    (Sift.isBase_of_faithful _ R.injective _ (fun p => List.mem_append_right _ (R.complete p)) _)).trans ?_
  rw [List.length_map]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (List.length_filter_le _ _) _)) _

def independent : List A.ambient := A.supported R xs s (A.kept B)

include hx hs in
theorem independent_group : listGroup (A.independent R xs s B) = A.complement B :=
  A.supported_group R xs s hx hs (A.kept B)

def batchGenerators : List (A.batch B) :=
  internalGenerators _ _ (A.supported_group R xs s hx hs B)

theorem batchGenerators_top : listGroup (A.batchGenerators R xs s hx hs B) = ⊤ :=
  internalGenerators_top _ _ _

theorem batchGenerators_length :
    (A.batchGenerators R xs s hx hs B).length ≤
      s.length + (xs.length + R.points.length)*Fintype.card P := by
  rw [batchGenerators,internalGenerators,List.length_pmap]
  exact A.supported_length R xs s B

end GI.Position.Batches.Mixed.Layout
