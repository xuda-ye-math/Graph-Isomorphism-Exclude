module

public import GIReduce.LogSquared.Positions.TreePassiveRoundAlignedList

@[expose] public section

/-!
# Complete the compatible pairs by adjoining only the computed left kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Service Function
variable {B G Q X Y : Type} [Group B] [Group G] [Group Q] (π : B →* Q) (η : G →* Q)

variable (l : List (B × G)) (d : List B)
    (compat : ∀ a ∈ l, π a.1 = η a.2)
    (projects : listGroup (l.map Prod.snd) = ⊤)
    (hd : listGroup d = π.ker)

def coverRows := l ++ d.map (MonoidHom.inl B G)

include compat projects hd in
theorem coverRows_eq : listGroup (coverRows l d) = bridge π η := by
  let f := MonoidHom.snd B G
  have hs : listGroup l ≤ bridge π η :=
    (Subgroup.closure_le _).mpr fun x hx => compat x hx
  have ht : (listGroup l).map f = ⊤ := (listGroup_map f l).symm.trans projects
  have he : (listGroup l).map f = (bridge π η).map f :=
    le_antisymm (Subgroup.map_mono hs) (ht.symm ▸ le_top)
  rw [coverRows,listGroup_append,listGroup_map,hd]
  refine (congrArg (fun A => listGroup l ⊔ A) ?_).trans (generated_by_image_kernel f hs he)
  ext ⟨b,g⟩
  constructor
  · rintro ⟨x,hx,h⟩
    change (x,1) = (b,g) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨(MonoidHom.mem_ker.mp hx).trans (map_one η).symm,rfl⟩
  rintro ⟨ha,hb⟩
  change g = 1 at hb
  subst g
  exact ⟨b,MonoidHom.mem_ker.mpr ((show π b = η 1 from ha).trans (map_one η)),rfl⟩

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq B] [DecidableEq G]
    (D : Domain B X) (E : Domain G Y)

def coverSeeds : Seeds (bridge π η) := by
  let U := bridgeDomain π η D E
  let _ := Finite.of_injective _ U.faithful
  let s := fullList _ _ (coverRows_eq π η l d compat projects hd)
  refine ⟨U.reduce s, (U.reduce_eq s).trans (fullList_eq _ _ _), ?_⟩
  exact (compressWith_order U.member_iff s).trans (Subgroup.card_le_card_group _)

end Passive

end Mixed
end GI.LogSquared.Positions
end

