module

public import GIReduce.LogSquared.Positions.PrefixAll
public import GIReduce.Position.Batches.Mixed.Support

@[expose] public section

/-!
# Computing the ambient batch generators after fixing all heavy names
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)


attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq
attribute [local instance] pointType
open GI.FiniteAlgebra.Transport
variable [Fintype ι] [DecidableEq G] {r : ℕ} (h : LinearLayout A w u r p)
    (s : List A.ambient) (B : Short A w u r)

abbrev rawBatch := D.lifted.batch (region B.val)

def onSupport : List (rawBatch D B) :=
  let P := D.presentation h s
  D.lifted.batchGenerators P.domain P.positions P.ambient P.complete P.ambient_top (region B.val)

theorem onSupport_top : listGroup (onSupport D h s B) = ⊤ :=
  let P := D.presentation h s
  D.lifted.batchGenerators_top P.domain P.positions P.ambient P.complete P.ambient_top (region B.val)

theorem onSupport_length :
    let P := D.presentation h s
    (onSupport D h s B).length ≤
      P.ambient.length + (P.positions.length + P.domain.points.length)*Fintype.card D.lifted.Point :=
  let P := D.presentation h s
  D.lifted.batchGenerators_length P.domain P.positions P.ambient P.complete P.ambient_top (region B.val)

def onFixed := (nameGenerators D (rawBatch D B).subtype (onSupport D h s B)).map
  (rawBatch D B).subtype

theorem onFixed_eq : listGroup (onFixed D h s B) = batch D B.val := by
  let _ : Finite D.lifted.ambient := Finite.of_injective _ D.lifted.mixed_faithful
  have he := (name_output D (rawBatch D B).subtype (onSupport D h s B)
    (onSupport_top D h s B) h.slots).1.generated
  rw [onFixed,listGroup_map,he,naming,Subgroup.map_comap_eq,Subgroup.subtype_range]
  rfl

def batchList : List (batch D B.val) := asMembers _ _ (onFixed_eq D h s B)

theorem batchList_top : listGroup (batchList D h s B) = ⊤ := asMembers_generated _ _ _

theorem batchList_length : (batchList D h s B).length ≤
    2^(LinearLayout.mass A w)*(2*(onSupport D h s B).length) := by
  let _ : Finite D.lifted.ambient := Finite.of_injective _ D.lifted.mixed_faithful
  simp only [batchList,asMembers,List.length_map,List.length_attach,onFixed]
  exact (name_output D (rawBatch D B).subtype (onSupport D h s B)
    (onSupport_top D h s B) h.slots).2.2

end Chart

end Mixed
end GI.LogSquared.Positions
end

