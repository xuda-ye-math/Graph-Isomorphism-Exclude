module

public import GIReduce.LogSquared.Positions.BlockSliceTest

@[expose] public section

/-!
# Recompress inside the new subgroup before the next comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {G : Type} [Group G]
namespace Tail
variable (c : GeneratorCoset G)

abbrev group := listGroup c.generators

variable {mem : List G → G → Bool} (hm : MembershipSpec mem)

def gens (hm : MembershipSpec mem) : List (group c) :=
  Service.fullList (group c) (compressWith mem c.generators)
    (listGroup_compressWith hm c.generators)

theorem top : listGroup (gens c hm) = ⊤ := Service.fullList_eq _ _ _

theorem length [Finite G] : 2^(gens c hm).length ≤ Nat.card (group c) := by
  rw [gens,Service.fullList,Service.liftList_length]
  have he := compressWith_order hm c.generators
  rwa [listGroup_compressWith hm] at he

variable {W : Type} (ρ : RightAction G W) (x y : W)

def smaller := {g : group c | ρ.act x g.val = ρ.act y c.rep⁻¹}

theorem restore_set (needed : ∀ g, ρ.act x g = y → g ∈ c.solutions) :
    (fun h => (group c).subtype h * c.rep) '' smaller c ρ x y = {g | ρ.act x g = y} := by
  ext g
  constructor
  · rintro ⟨h,he,rfl⟩
    change ρ.act x (h.val*c.rep) = y
    change ρ.act x h.val = ρ.act y c.rep⁻¹ at he
    rw [ρ.act_mul,he,ρ.inv_act]
  · intro he
    refine ⟨⟨_,needed g he⟩,?_,inv_mul_cancel_right _ _⟩
    change ρ.act x (g*c.rep⁻¹) = ρ.act y c.rep⁻¹
    rw [ρ.act_mul, show ρ.act x g = y from he]

def restore [Finite G] (needed : ∀ g, ρ.act x g = y → g ∈ c.solutions)
    (r : Stack.Reply (smaller c ρ x y)) : Stack.Reply {g | ρ.act x g = y} where
  answer := Dispatch.Result.shift (group c).subtype c.rep r.answer
  sound := by rw [Dispatch.Result.shift_exact,r.sound,restore_set c ρ x y needed]
  short := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [List.length_map]
    exact (r.short w hw).trans (Subgroup.card_le_card_group _)

end Tail

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

