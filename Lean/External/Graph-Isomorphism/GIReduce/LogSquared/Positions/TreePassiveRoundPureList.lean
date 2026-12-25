module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSelectedPrime
public import GIReduce.LogSquared.Positions.TreePassiveFreeze
public import GIReduce.LogSquared.Positions.Derived

@[expose] public section

/-!
# Compute pure preimages on one simple table at a time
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

def freezeAxes (l : List I) :=
  let : ∀ i, Fintype (T i) := fun i => Fintype.ofList (tabs i).rows (tabs i).all
  freeze (RightAction.ofPerm (1 : B →* Equiv.Perm Unit)) (coord π) D s l

omit [Fintype I] [DecidableEq I] in
include hs in
theorem freezeAxes_iff (l : List I) (g : B) :
    g ∈ listGroup (freezeAxes π D s tabs l) ↔ ∀ i ∈ l, π g i = 1 := by
  let : ∀ i, Fintype (T i) := fun i => Fintype.ofList (tabs i).rows (tabs i).all
  rw [freezeAxes,freeze_iff _ _ D s hs,RightAction.toPerm_ofPerm]
  exact and_iff_right rfl

omit [Fintype I] [DecidableEq I] in
theorem freezeAxes_size (l : List I) :
    (freezeAxes π D s tabs l).length ≤ Fintype.card X^2 := by
  let : ∀ i, Fintype (T i) := fun i => Fintype.ofList (tabs i).rows (tabs i).all
  exact freeze_length _ _ D s l

def pureList (i : I) := freezeAxes π D s tabs (Finset.univ.erase i).toList

include hs in
theorem pureList_eq (i : I) : listGroup (pureList π D s tabs i) = pureGroup π i := by
  ext g
  rw [pureList,freezeAxes_iff π D s hs,pureGroup,MonoidHom.mem_ker]
  simp only [Finset.mem_toList,Finset.mem_erase,Finset.mem_univ,and_true]
  exact ⟨fun h => funext fun j => h j.val j.property,fun h j hj => congrFun h ⟨j,hj⟩⟩

omit [DecidableEq I] in
include hs in
theorem allAxes_eq : listGroup (freezeAxes π D s tabs Finset.univ.toList) = π.ker := by
  ext g
  rw [freezeAxes_iff π D s hs,MonoidHom.mem_ker]
  exact ⟨fun h => funext fun j => h j (by simp),fun h j _ => congrFun h j⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

