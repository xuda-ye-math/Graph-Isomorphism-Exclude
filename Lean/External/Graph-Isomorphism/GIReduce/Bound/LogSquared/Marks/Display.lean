module

public import GIReduce.Bound.LogSquared.Marks.Number

@[expose] public section

/-!
# The original rows with the smaller point fibers

Row orbits, numbering and the action on rows are unchanged. Only
the permutation representation of the symbols is replaced.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)
open Function
variable {F} (x : F.RowSource)

def points := RightAction.ofPerm ((action F b).comp x.D.subtype)

theorem points_act (g : x.D) (p : Point F b) :
    (points b x).act (index F b p) g = index F b (restrict F b g.val⁻¹ p) := by
  change (action F b g.val)⁻¹ _ = _
  rw [← map_inv,apply_index]

theorem slot (g : j.cover.group) (p : Point F b) :
    (restrict F b g p).val.1 = F.activeSlots b g p.val.1 := rfl

def owner (i : Fin (count F b)) := x.rowOf b ((index F b).symm i).val.1

theorem owner_number (p : Point F b) :
    owner b x (index F b p) = x.rowOf b p.val.1 := by
  rw [owner,Equiv.symm_apply_apply]

theorem covers : Surjective (owner b x) := by
  intro r
  obtain ⟨i⟩ := populated F b (x.origin b r)
  let p : Point F b := tuple F b ⟨x.origin b r,i⟩
  exact ⟨index F b p,(owner_number b x p).trans (x.row_origin b r)⟩

theorem equivariant (i : Fin (count F b)) (g : x.D) :
    owner b x ((points b x).act i g) = (x.layer b).action.act (owner b x i) g := by
  obtain ⟨p,rfl⟩ := (index F b).surjective i
  rw [points_act b x,owner_number b x,owner_number b x,slot,x.row_act]

def display : Display x.D x.S where
  n := count F b
  k := (x.layer b).count
  points := points b x
  rows := (x.layer b).action
  owner := owner b x
  onto := covers b x
  equivariant := equivariant b x
  trivial := (x.layer b).kernel

theorem points_class : GammaHat d (points b x).toPerm.range := by
  rw [points,RightAction.toPerm_ofPerm]
  have h : ((action F b).comp x.D.subtype).range ≤ (action F b).range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  exact GammaHat.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective _)
    (classBound F b)

theorem points_ker (g : x.D) :
    (points b x).toPerm g = 1 ↔ ∀ w : j.cover.group, w ∈ (F.partSlice (some b)).group →
      j.cover.project (g.val * w * g.val⁻¹) = j.cover.project w := by
  rw [points,RightAction.toPerm_ofPerm,MonoidHom.comp_apply,Subgroup.subtype_apply,
    ← MonoidHom.mem_ker,kernel F,MonoidHom.mem_ker,F.marked_iff]


theorem same_kernel : (display b x).points.toPerm.ker = (x.display b).points.toPerm.ker := by
  ext g
  exact (points_ker b x g).trans (x.points_ker b g).symm

end GI.LogSquared.Marks
end
