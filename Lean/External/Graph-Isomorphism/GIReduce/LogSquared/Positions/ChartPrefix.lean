module

public import GIReduce.LogSquared.Positions.PrefixCount
public import GIReduce.LogSquared.Positions.ChartRead

@[expose] public section

/-!
# Preparing the prefix solver from the real transversals and mixed child replies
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

open GI.FiniteAlgebra.Transport GI.Tables.Subset Coupling
attribute [local instance] vectorEq heavyVectors formEq forms pointType

variable (reply : ((globalHeavy D).Frame × Option (Heavy A w u)) →
    eligible D R x B → Option (GeneratorCoset (remainder D η B)))


def menu (i : Heavy A w u) : List (Prefix.Letter (globalHeavy D) i) :=
  (alphabet D (Main D).subtype (main_names D) i).rows.map Sum.inl ++
    (dualAlphabet D (Main D).subtype (main_names D) i).rows.map Sum.inr

omit [Fintype ι] in
theorem menu_complete (i : Heavy A w u) (v : Prefix.Letter (globalHeavy D) i) :
    v ∈ menu D i := by
  cases v with
  | inl x =>
    exact List.mem_append_left _ (List.mem_map_of_mem
      ((alphabet D (Main D).subtype (main_names D) i).all x))
  | inr y =>
    exact List.mem_append_right _ (List.mem_map_of_mem
      ((dualAlphabet D (Main D).subtype (main_names D) i).all y))

def data : Prefix.Data (atBatch D R x B) (remainder D η B) where
  frames := (roster D (Main D).subtype (main_names D)).frames (4*r)
  indices := heavyOrder D
  letters := menu D
  reps m i := representatives D R x B l hl (m,i)
  gens m i := rowList D R B.val (spaceAt D R x B) l hl m i r
  member m := checkRow D (eligible D R x B).subtype
    (span_names D R B.val (spaceAt D R x B)) (eligible D R x B).subtype_injective l m none
  reply m i := reply (m,i)

variable (hr : ∀ i ∈ queries D R x B l hl, answers (reply i.1 i.2) =
      compareAt D η R x y E z B J q a hc i.1 i.2)
include h hr in
theorem data_correct :
    Prefix.Correct (atBatch D R x B) (localLight D R B.val (spaceAt D R x B))
      (check D η R x y E z B J q a) (data D η R x B l hl reply) (4*r) := by
  constructor
  · intro m
    exact Named.Catalogue.frames_iff (roster D (Main D).subtype (main_names D)) (4*r) m
  · exact suborder_full D _
  · exact menu_complete D
  · exact fun m g => checkRow_iff D (eligible D R x B).subtype
      (span_names D R B.val (spaceAt D R x B)) (eligible D R x B).subtype_injective
      l hl m none g
  · intro m hm i
    change (globalHeavy D).length m ≤ 4*r at hm
    dsimp only [data]
    exact rowList_generated D R B.val (spaceAt D R x B) l hl h B.property m hm i
  · intro m hm i g
    change (globalHeavy D).length m ≤ 4*r at hm
    dsimp only [data]
    exact (representatives_spec D R x B l hl h (m,i)
      ((marks_iff D r m i).mpr hm)).2 g
  · intro m hm i w hw g hg
    change (globalHeavy D).length m ≤ 4*r at hm
    dsimp only [data] at hw ⊢
    have hi : ((m,i),w) ∈ queries D R x B l hl :=
      List.mem_flatMap.mpr ⟨(m,i),(marks_iff D r m i).mpr hm,List.mem_map.mpr ⟨w,hw,rfl⟩⟩
    change g.2 ∈ answers (reply (m,i) w) ↔ _
    rw [hr ((m,i),w) hi]
    exact (compare_iff D η R x y E z B J q a hc (m,i) g.1 w g.2 hg).symm

end Chart

end Mixed
end GI.LogSquared.Positions
end


