module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Width
public import GIReduce.Bound.LogSquared.Marks.Kernel

@[expose] public section

/-!
# The common action on the disjoint union of the preliminary boards

A row can move to another row. A mark on that row records an
individual simple projection and a letter for that projection.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian.Heavy.Compute.Central GI.Faithful GI.Faithful.Rows GI.Height
open GI.Tables.Fixed GI.Simple
variable {B X I H : Type} [Group B] [Fintype X] [Group H]
    [DecidableEq X] [DecidableEq B] {F : I → Board B X}

structure System (F : I → Board B X) (H : Type) [Group H] where
  action : Board.RowAction F H
  rows : List I
  covers : ∀ i, i ∈ rows
  gens : List H
  full : listGroup gens = ⊤

abbrev Slot (F : I → Board B X) := Σ i, (F i).Index
abbrev Point (F : I → Board B X) := Σ i, (F i).Mark
abbrev Atom (a : Slot F) := (F a.1).Atom a.2
abbrev alpha (a : Slot F) := (F a.1).alphabet a.2
def place (p : Point F) : Slot F := ⟨p.1,p.2.1⟩
def atSlot (a : Slot F) (t : (alpha a).Index) : Point F := ⟨a.1,a.2,t⟩

omit [DecidableEq X] [DecidableEq B] in
theorem atSlot_injective (a : Slot F) : Function.Injective (atSlot a) := by
  intro t u he
  have h := eq_of_heq (Sigma.mk.inj he).2
  exact eq_of_heq (Sigma.mk.inj h).2

variable (S : System F H)

def send (g : H) (p : Point F) : Point F :=
  ⟨S.action.rows g p.1,(S.action.pass g p.1 _ rfl).shift p.2⟩

theorem send_apply (g : H) (i j : I) (h : S.action.rows g i = j) (p : (F i).Mark) :
    send S g ⟨i,p⟩ = ⟨j,(S.action.pass g i j h).shift p⟩ := by
  subst j
  rfl

theorem send_mul (g h : H) (p : Point F) :
    send S (g*h) p = send S g (send S h p) := by
  obtain ⟨i,p⟩ := p
  let j := S.action.rows h i
  let k := S.action.rows g j
  have he : S.action.rows (g*h) i = k := by rw [map_mul]; rfl
  rw [send_apply S (g*h) i k he,send_apply S h i j rfl,send_apply S g j k rfl]
  refine congrArg (Sigma.mk k) (Board.Pass.shift_comp _ _ _ ?_ p)
  intro x
  apply Subtype.ext
  change S.action.act (g*h) x.val = S.action.act g (S.action.act h x.val)
  rw [map_mul,MulAut.mul_apply]

theorem send_inner (g : H) (i : I) (hi : S.action.rows g i = i)
    (x : B) (hx : S.action.act g = MulAut.conj x) (p : (F i).Mark) :
    send S g ⟨i,p⟩ = ⟨i,(F i).marked x p⟩ := by
  rw [send_apply S g i i hi]
  refine congrArg (Sigma.mk i) (Board.Pass.shift_inner _ x ?_ p)
  intro y
  apply Subtype.ext
  change S.action.act g y.val = MulAut.conj x y.val
  rw [hx]

theorem send_one (p : Point F) : send S 1 p = p := by
  obtain ⟨i,p⟩ := p
  rw [send_inner S 1 i (by rw [map_one,Equiv.Perm.one_apply]) 1
    (by rw [map_one,map_one]),map_one,Equiv.Perm.one_apply]

def marks : H →* Equiv.Perm (Point F) :=
  MonoidHom.mk' (fun g => {
    toFun := send S g
    invFun := send S g⁻¹
    left_inv p := by rw [← send_mul,inv_mul_cancel,send_one]
    right_inv p := by rw [← send_mul,mul_inv_cancel,send_one]
  }) (fun g h => Equiv.ext (send_mul S g h))

end GI.LogSquared.Boards
end
