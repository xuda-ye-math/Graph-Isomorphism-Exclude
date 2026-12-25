module

public import GIReduce.Bound.LogSquared.Boards.System

@[expose] public section

/-!
# Equivariance of the map from marks to simple projections
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian.Heavy.Compute.Central GI.Faithful GI.Faithful.Rows GI.Height
open GI.Tables.Fixed GI.Simple
variable {B X I H : Type} [Group B] [Fintype X] [Group H]
    [DecidableEq X] [DecidableEq B] {F : I → Board B X}

variable (S : System F H)

def move (g : H) (a : Slot F) : Slot F :=
  ⟨S.action.rows g a.1,(S.action.pass g a.1 _ rfl).move a.2⟩

def iso (g : H) (a : Slot F) : Atom a ≃* Atom (move S g a) :=
  (S.action.pass g a.1 _ rfl).iso a.2

theorem place_send (g : H) (p : Point F) :
    place (marks S g p) = move S g (place p) := rfl

omit [DecidableEq X] [DecidableEq B] in
theorem onto : Function.Surjective (place (F := F)) :=
  fun a => ⟨atSlot a ⟨0,(alpha a).positive⟩,rfl⟩

theorem move_one (a : Slot F) : move S 1 a = a := by
  obtain ⟨p,rfl⟩ := onto a
  rw [← place_send,map_one,Equiv.Perm.one_apply]

theorem move_mul (g h : H) (a : Slot F) :
    move S (g*h) a = move S g (move S h a) := by
  obtain ⟨p,rfl⟩ := onto a
  rw [← place_send,← place_send,← place_send,map_mul,Equiv.Perm.mul_apply]

def slots : H →* Equiv.Perm (Slot F) :=
  MonoidHom.mk' (fun g => {
    toFun := move S g
    invFun := move S g⁻¹
    left_inv a := by rw [← move_mul,inv_mul_cancel,move_one]
    right_inv a := by rw [← move_mul,mul_inv_cancel,move_one]
  }) (fun g h => Equiv.ext (move_mul S g h))

theorem slot (p : Point F) (g : H) : place (marks S g p) = slots S g (place p) := rfl

def slotList := S.rows.sigma fun i => List.finRange (F i).factors.maps.length
def pointList := S.rows.sigma fun i => (F i).points

omit [DecidableEq X] [DecidableEq B] in
theorem mem_slots (a : Slot F) : a ∈ slotList S :=
  List.mem_sigma.mpr ⟨S.covers _,List.mem_finRange _⟩

omit [DecidableEq X] [DecidableEq B] in
theorem mem_points (p : Point F) : p ∈ pointList S :=
  List.mem_sigma.mpr ⟨S.covers _,(F _).covers _⟩

variable [DecidableEq I]
def slotNumber := GI.Faithful.Rows.rank (slotList S) (mem_slots S)
def pointNumber := GI.Faithful.Rows.rank (pointList S) (mem_points S)

def numberedSlots := (slotNumber S).permCongrHom.toMonoidHom.comp (slots S)
def numberedMarks := (pointNumber S).permCongrHom.toMonoidHom.comp (marks S)

theorem numberedSlots_apply (g : H) (a : Slot F) :
    numberedSlots S g (slotNumber S a) = slotNumber S (slots S g a) :=
  Equiv.permCongr_apply _ _ _ |>.trans (by rw [Equiv.symm_apply_apply])

theorem numberedMarks_apply (g : H) (p : Point F) :
    numberedMarks S g (pointNumber S p) = pointNumber S (marks S g p) :=
  Equiv.permCongr_apply _ _ _ |>.trans (by rw [Equiv.symm_apply_apply])

end GI.LogSquared.Boards
end
