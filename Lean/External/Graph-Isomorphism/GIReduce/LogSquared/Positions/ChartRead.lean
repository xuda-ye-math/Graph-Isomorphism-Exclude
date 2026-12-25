module

public import GIReduce.LogSquared.Positions.ChartIndex

@[expose] public section

/-!
# Characterizing the entire product relation by the saved complement answers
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

open GI.FiniteAlgebra.Transport

variable (reply : ((globalHeavy D).Frame × Option (Heavy A w u)) →
    eligible D R x B → Option (GeneratorCoset (remainder D η B)))

def Reads (g : eligible D R x B) (v : remainder D η B) :=
  ∀ i ∈ queries D R x B l hl, i.2⁻¹*g ∈ marked D R x B i.1 → v ∈ answers (reply i.1 i.2)

include h in
theorem reads_iff
    (hr : ∀ i ∈ queries D R x B l hl, answers (reply i.1 i.2) =
      compareAt D η R x y E z B J q a hc i.1 i.2)
    (g : eligible D R x B) (v : remainder D η B) :
    Reads D η R x B l hl reply g v ↔
      ∀ m ∈ marks D r, passesMark D η R x y E z B J q a g v m := by
  constructor
  · intro hd m hm
    obtain ⟨w,hw,hg⟩ := (representatives_spec D R x B l hl h m hm).2 g
    have hi : (m,w) ∈ queries D R x B l hl :=
      List.mem_flatMap.mpr ⟨m,hm,List.mem_map.mpr ⟨w,hw,rfl⟩⟩
    apply (compare_iff D η R x y E z B J q a hc m g w v hg).mpr
    rw [← hr (m,w) hi]
    exact hd _ hi hg
  · intro hd i hi hg
    rw [hr i hi]
    obtain ⟨m,hm,hmem⟩ := List.mem_flatMap.mp hi
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hmem
    exact (compare_iff D η R x y E z B J q a hc m g w v hg).mp (hd m hm)

end Chart

end Mixed
end GI.LogSquared.Positions
end

