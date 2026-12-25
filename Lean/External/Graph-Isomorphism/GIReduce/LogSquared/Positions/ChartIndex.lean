module

public import GIReduce.LogSquared.Positions.ChartChild
public import GIReduce.LogSquared.Positions.ChartLeft
public import GIReduce.LogSquared.Positions.ChartBasis

@[expose] public section

/-!
# Indexing all mixed comparisons by marked left cosets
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
variable [Fintype ι] {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) {r : ℕ}
    (x y : V) (E : Choices D R x) (z : D.lifted.ambient)
    (B J : Short A w u r) (q : GeneratorCoset S)
    (a : Pivot D η R x y z B J q) (hc : D.lifted.LocalCommutes R)
    (l : List (eligible D R x B)) (hl : listGroup l = ⊤) (h : LinearLayout A w u r p)
    (t : (globalHeavy D).Frame × Option (Heavy A w u))

def representatives := leftList D (eligible D R x B).subtype
  (span_names D R B.val (spaceAt D R x B)) (eligible D R x B).subtype_injective l hl t.1 t.2 r

include h in
theorem representatives_spec (ht : t ∈ marks D r) :
    (representatives D R x B l hl t).length ≤ rowCap u r ∧
      ∀ g, ∃ w ∈ representatives D R x B l hl t, w⁻¹*g ∈ marked D R x B t := by
  have hp := left_cover D (eligible D R x B).subtype
    (span_names D R B.val (spaceAt D R x B)) (eligible D R x B).subtype_injective
    l hl h t.1 t.2 B.property (fun g => g.property.1) ((marks_iff D r t.1 t.2).mp ht)
  refine ⟨hp.1,fun g => ?_⟩
  obtain ⟨w,hw,c,hc,rfl⟩ := hp.2 g
  exact ⟨w,hw,by rw [inv_mul_cancel_left]; exact hc⟩

def queries := (marks D r).flatMap fun m =>
  (representatives D R x B l hl m).map fun w => (m,w)

include h in
theorem queries_count :
    (queries D R x B l hl).length ≤ 2^(14*r^2) * rowCap u r := by
  refine (Query.flatMap_length_le _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ (marks_count D h))
  intro m hm
  rw [List.length_map]
  exact (representatives_spec D R x B l hl h m hm).1

end Chart

end Mixed
end GI.LogSquared.Positions
end

