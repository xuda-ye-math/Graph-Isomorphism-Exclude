module

public import GIReduce.LogSquared.Positions.TreePassiveRoundScalarDescent

@[expose] public section

/-!
# A normalized section, the exact kernel and short generators for the actual image
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Service Function GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {G H X Y : Type} [Group G] [Group H]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (D : Domain G X) (E : Domain H Y) (f : G →* H) (s : Seeds G)

variable [DecidableEq H]

def siftSection (g : f.range) : G :=
  if g = 1 then 1 else D.lift (E.restrict f.range) f.rangeRestrict s.entries g

theorem siftSection_one : siftSection D E f s 1 = 1 := by simp [siftSection]

theorem siftSection_right : RightInverse (siftSection D E f s) f.rangeRestrict := by
  intro g
  rw [siftSection]
  split
  · subst g; exact map_one _
  exact D.lift_eq _ _ _ s.top f.rangeRestrict_surjective _

def rangeSeeds : Seeds f.range := by
  let U := E.restrict f.range
  let _ := Finite.of_injective _ U.faithful
  let l := s.entries.map f.rangeRestrict
  refine ⟨U.reduce l, ?_, (compressWith_order U.member_iff l).trans
    (Subgroup.card_le_card_group _)⟩
  rw [Domain.reduce_eq,listGroup_map,s.top,Subgroup.map_top_of_surjective _ f.rangeRestrict_surjective]

variable [DecidableEq G]

def sectionKernel := D.reduce (D.ρ.kernelList (E.ρ.comap f) D.points E.points s.entries)

omit [DecidableEq H] in
theorem sectionKernel_eq : listGroup (sectionKernel D E f s) = f.rangeRestrict.ker := by
  rw [sectionKernel,Domain.reduce_eq,RightAction.kernelList_correct _ _ _ _ _ E.covers
    (D.ρ.sum_base_of_faithful _ _ _ D.covers D.faithful _),s.top,top_inf_eq]
  ext g
  rw [RightAction.ker_iff_fixed,MonoidHom.mem_ker,Subtype.ext_iff]
  exact ⟨fun h => E.ρ.eq_of_act_eq E.faithful (fun x => (h x).trans (E.ρ.act_one x).symm),
    fun h x => by change E.ρ.act x (f g) = x; rw [show f g = 1 from h,E.ρ.act_one]⟩

def sectionAnswer {S : Set f.range} (a : Stack.Reply S) : Stack.Reply (f.rangeRestrict ⁻¹' S) :=
  Batch.preimageReply f.rangeRestrict _ _ (siftSection_right D E f s)
    (sectionKernel_eq D E f s) D a

end Passive

end Mixed
end GI.LogSquared.Positions
end

