module

public import GIReduce.Bound.LogSquared.Boards.Rank

@[expose] public section

/-!
# A permutation action on the equally padded short rows
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian.Heavy.Compute.Central GI.Faithful GI.Faithful.Rows GI.Height
open GI.Tables.Fixed GI.Simple
variable {B X I H : Type} [Group B] [Fintype X] [Group H]
    [DecidableEq X] [DecidableEq B] {F : I → Board B X}

variable (S : System F H) [DecidableEq I]

def translateRow (g : H) (z : I × Fin (width S)) : I × Fin (width S) :=
  (S.action.rows g z.1,stretch S g z.1 _ rfl z.2)

theorem row_apply (g : H) (i j : I) (h : S.action.rows g i = j) (a : Fin (width S)) :
    translateRow S g (i,a) = (j,stretch S g i j h a) := by
  subst j
  rfl

theorem row_mul (g t : H) (z : I × Fin (width S)) :
    translateRow S (g*t) z = translateRow S g (translateRow S t z) := by
  obtain ⟨i,a⟩ := z
  let j := S.action.rows t i
  let k := S.action.rows g j
  have he : S.action.rows (g*t) i = k := by rw [map_mul]; rfl
  rw [row_apply S (g*t) i k he,row_apply S t i j rfl,row_apply S g j k rfl]
  by_cases hz : a.val < count S i
  · obtain ⟨p,rfl⟩ := letter_exists S i a hz
    rw [stretch_letter,stretch_letter,stretch_letter]
    refine congrArg (Prod.mk k) (congrArg (letter S k) (Subtype.ext ?_))
    refine Board.Pass.shift_comp (S.action.pass t i j rfl) (S.action.pass g j k rfl)
      (S.action.pass (g*t) i k he) ?_ p.val
    intro x
    apply Subtype.ext
    change S.action.act (g*t) x.val = S.action.act g (S.action.act t x.val)
    rw [map_mul,MulAut.mul_apply]
  have hn : ¬ a.val < count S j := by rwa [← count_eq S t i j rfl]
  simp only [stretch,dite_eq_right hz,dite_eq_right hn]

theorem row_inner (g : H) (i : I) (hi : S.action.rows g i = i) (x : B)
    (hx : S.action.act g = MulAut.conj x) (hS : Inner S) :
    (∀ z, translateRow S g (i,z) = (i,z)) ↔ (F i).marked x = 1 := by
  have hh (p : Row S i) : (carry S g i i hi p).val = (F i).marked x p.val := by
    refine Board.Pass.shift_inner (S.action.pass g i i hi) x ?_ _
    intro y
    apply Subtype.ext
    change S.action.act g y.val = MulAut.conj x y.val
    rw [hx]
  rw [← kernel S hS]
  constructor
  · intro hf p hp
    let y : Row S i := ⟨p,hp⟩
    have h := hf (letter S i y)
    rw [row_apply S g i i hi,stretch_letter,Prod.mk.injEq] at h
    exact (hh y).symm.trans (congrArg Subtype.val (letter_injective S i h.2))
  intro hf z
  rw [row_apply S g i i hi]
  by_cases hz : z.val < count S i
  · obtain ⟨p,rfl⟩ := letter_exists S i z hz
    have he : carry S g i i hi p = p := Subtype.ext ((hh p).trans (hf p.val p.property))
    rw [stretch_letter,he]
  rw [stretch,dite_eq_right hz]

variable (hS : Inner S)
include hS in
theorem row_one (z : I × Fin (width S)) : translateRow S 1 z = z := by
  obtain ⟨i,z⟩ := z
  exact (row_inner S 1 i (by rw [map_one,Equiv.Perm.one_apply]) 1
    (by rw [map_one,map_one]) hS).mpr (map_one _) z

def padded : H →* Equiv.Perm (I × Fin (width S)) :=
  MonoidHom.mk' (fun g => {
    toFun := translateRow S g
    invFun := translateRow S g⁻¹
    left_inv z := by rw [← row_mul,inv_mul_cancel,row_one S hS]
    right_inv z := by rw [← row_mul,mul_inv_cancel,row_one S hS]
  }) (fun g t => Equiv.ext (row_mul S g t))

end GI.LogSquared.Boards
end
