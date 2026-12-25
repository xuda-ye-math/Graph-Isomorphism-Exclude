module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPureList

@[expose] public section

/-!
# Generator lists for the perfect lifts and the joint primary kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.Vector.Source GI.Service GI.LogSquared.Models
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {B I X : Type} [Group B] {T : I → Type} [∀ i, Group (T i)]
    [Fintype I] [DecidableEq I] [∀ i, DecidableEq (T i)]
    [Fintype X] [DecidableEq X] [DecidableEq B]
    (π : B →* ∀ i, T i) (D : Domain B X) (s : List B) (hs : listGroup s = ⊤)
    (tabs : ∀ i, CoverTable (T i))

local notation "depthX" => Fintype.card X^2

def axisList (i : I) := Terminal.derive D (pureGroup π i)
  (pureList π D s tabs i) (pureList_eq π D s hs tabs i)

theorem axisList_eq (i : I) :
    listGroup (axisList π D s hs tabs i) = terminalAxis π depthX i :=
  Terminal.derive_eq D _ _ _

theorem axisList_size (i : I) : (axisList π D s hs tabs i).length ≤ depthX :=
  Terminal.derive_size D _ _ _

def bracketList (i : I) := NormalList.bracket D.ρ D.points s (axisList π D s hs tabs i)
  (freezeAxes π D s tabs Finset.univ.toList)

theorem bracketList_eq (i : I) :
    listGroup (bracketList π D s hs tabs i) = axisDefect π depthX i := by
  let _ : (listGroup (axisList π D s hs tabs i)).Normal := by
    rw [axisList_eq]
    exact terminal_normal _ _ _
  let _ : (listGroup (freezeAxes π D s tabs Finset.univ.toList)).Normal := by
    rw [allAxes_eq π D s hs]
    infer_instance
  rw [bracketList,NormalList.bracket_correct D.ρ D.points s D.faithful D.covers hs,
    axisList_eq,allAxes_eq π D s hs]
  rfl

def defectList := Terminal.merge D (bracketList π D s hs tabs) Finset.univ.toList

theorem defectList_eq : listGroup (defectList π D s hs tabs) = jointDefect π depthX := by
  rw [defectList,Terminal.merge_eq]
  simp only [Finset.mem_toList,Finset.mem_univ,iSup_pos,bracketList_eq,jointDefect]

theorem defectList_size : (defectList π D s hs tabs).length ≤ depthX :=
  Terminal.merge_bound D _ _

end Passive

end Mixed
end GI.LogSquared.Positions
end

