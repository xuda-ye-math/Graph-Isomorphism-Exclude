module

public import GIReduce.Bound.LogSquared.Boards.Tag

@[expose] public section

/-!
# A common slot representative across moving rows
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian.Heavy.Compute.Central GI.Faithful GI.Faithful.Rows GI.Height
open GI.Tables.Fixed GI.Simple
variable {B X I H : Type} [Group B] [Fintype X] [Group H]
    [DecidableEq X] [DecidableEq B] {F : I → Board B X}

variable (S : System F H) [DecidableEq I]
def positions := RightAction.ofPerm (numberedSlots S)
def partition := OrbitLayer.build (positions S) S.gens S.full

variable (a : Slot F)
def label := (partition S).layer.parent (slotNumber S a)
def anchor := (slotNumber S).symm ((partition S).child (label S a))

theorem same (y : Slot F) :
    label S a = label S y ↔ ∃ g, slots S g a = y := by
  have key (g : H) :
      (positions S).act (slotNumber S a) g =
        slotNumber S (slots S g⁻¹ a) := by
    change (numberedSlots S g)⁻¹ _ = _
    rw [← map_inv,numberedSlots_apply]
  rw [label,label,(partition S).same]
  constructor
  · rintro ⟨g,_,he⟩
    rw [key] at he
    exact ⟨g⁻¹,(slotNumber S).injective he⟩
  rintro ⟨g,rfl⟩
  exact ⟨g⁻¹,Subgroup.mem_top _,by rw [key,inv_inv]⟩

theorem stable (g : H) :
    anchor S (slots S g a) = anchor S a := by
  have h := (same S a _).mpr ⟨g,rfl⟩
  rw [anchor,anchor,h]

theorem reaches : ∃ g, slots S g (anchor S a) = a := by
  apply (same S _ _).mp
  rw [label,anchor,Equiv.apply_symm_apply,OrbitLayer.child_parent]

omit [DecidableEq I] in
theorem letters_move (g : H) :
    letters (Atom (slots S g a)) = letters (Atom a) :=
  (letters_congr (iso S g a)).symm

theorem letters_anchor :
    letters (Atom (anchor S a)) = letters (Atom a) := by
  obtain ⟨g,hg⟩ := reaches S a
  exact (letters_move S (anchor S a) g).symm.trans (by rw [hg])

end GI.LogSquared.Boards
end
