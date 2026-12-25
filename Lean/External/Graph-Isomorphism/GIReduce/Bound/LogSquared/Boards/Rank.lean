module

public import GIReduce.Bound.LogSquared.Boards.Number

@[expose] public section

/-!
# Bijections on compressed rows and unchanged padding
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian.Heavy.Compute.Central GI.Faithful GI.Faithful.Rows GI.Height
open GI.Tables.Fixed GI.Simple
variable {B X I H : Type} [Group B] [Fintype X] [Group H]
    [DecidableEq X] [DecidableEq B] {F : I → Board B X}

variable (S : System F H) [DecidableEq I]

variable (g : H) (i j : I) (h : S.action.rows g i = j)

theorem shift_kept (p : (F i).Mark) :
    Keep S ⟨j,(S.action.pass g i j h).shift p⟩ ↔ Keep S ⟨i,p⟩ := by
  rw [← send_apply S g i j h]
  exact invariant S _ g

def carry : Row S i ≃ Row S j :=
  (S.action.pass g i j h).equiv.subtypeEquiv (fun p => (shift_kept S g i j h p).symm)

include h in
theorem count_eq : count S i = count S j :=
  Fin.equiv_iff_eq.mp ⟨(index S i).symm.trans ((carry S g i j h).trans (index S j))⟩

def letter (p : Row S i) : Fin (width S) := (index S i p).castLE (fits S i)

theorem letter_injective : Function.Injective (letter S i) :=
  fun _ _ e => (index S i).injective (Fin.ext (congrArg (@Fin.val (width S)) e))

theorem letter_exists (z : Fin (width S)) (hz : z.val < count S i) :
    ∃ p, letter S i p = z := by
  refine ⟨(index S i).symm ⟨z.val,hz⟩,?_⟩
  rw [letter,Equiv.apply_symm_apply]
  rfl

def stretch (z : Fin (width S)) : Fin (width S) :=
  if hz : z.val < count S i then
    letter S j (carry S g i j h ((index S i).symm ⟨z.val,hz⟩))
  else z

theorem stretch_letter (p : Row S i) :
    stretch S g i j h (letter S i p) = letter S j (carry S g i j h p) := by
  rw [stretch,dite_eq_left (show (letter S i p).val < count S i from (index S i p).isLt)]
  change letter S j (carry S g i j h ((index S i).symm (index S i p))) = _
  rw [Equiv.symm_apply_apply]

end GI.LogSquared.Boards
end
