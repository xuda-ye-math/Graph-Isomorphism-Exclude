module

public import GIReduce.Bound.LogSquared.Marks.Tag

@[expose] public section

/-!
# A common origin for isomorphic positions in an orbit

The choice is made on position orbits under the full cover. Using
separate local orders in different fibers could break invariance.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

def positions := RightAction.ofPerm (F.numberedPositions b)
def partition := OrbitLayer.build (positions F b) j.cover.generators j.cover.generated

variable (a : F.Active b)
def label := (partition F b).layer.parent (F.positionNumber b a)
def anchor := (F.positionNumber b).symm ((partition F b).child (label F b a))

theorem same (y : F.Active b) :
    label F b a = label F b y ↔ ∃ g, F.activeSlots b g a = y := by
  have key (g : j.cover.group) :
      (positions F b).act (F.positionNumber b a) g =
        F.positionNumber b (F.activeSlots b g⁻¹ a) := by
    change (F.numberedPositions b g)⁻¹ _ = _
    rw [← map_inv,F.numberedPositions_apply]
  rw [label,label,(partition F b).same]
  constructor
  · rintro ⟨g,_,he⟩
    rw [key] at he
    exact ⟨g⁻¹,(F.positionNumber b).injective he⟩
  rintro ⟨g,rfl⟩
  exact ⟨g⁻¹,Subgroup.mem_top _,by rw [key,inv_inv]⟩

theorem stable (g : j.cover.group) :
    anchor F b (F.activeSlots b g a) = anchor F b a := by
  have h := (same F b a _).mpr ⟨g,rfl⟩
  rw [anchor,anchor,h]

theorem reaches : ∃ g, F.activeSlots b g (anchor F b a) = a := by
  apply (same F b _ _).mp
  rw [label,anchor,Equiv.apply_symm_apply,OrbitLayer.child_parent]

theorem letters_move (g : j.cover.group) :
    letters (F.Atom (F.activeSlots b g a).val) = letters (F.Atom a.val) :=
  (letters_congr (F.axisIso g a.val)).symm

theorem letters_anchor :
    letters (F.Atom (anchor F b a).val) = letters (F.Atom a.val) := by
  obtain ⟨g,hg⟩ := reaches F b a
  exact (letters_move F b (anchor F b a) g).symm.trans (by rw [hg])

end GI.LogSquared.Marks
end
