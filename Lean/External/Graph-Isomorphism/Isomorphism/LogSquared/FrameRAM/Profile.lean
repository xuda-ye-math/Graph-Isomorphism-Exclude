module

public import Isomorphism.LogSquared.FrameRAM.Node

@[expose] public section

/-! # Keep the exact panel and passive projection through each recursive call -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

abbrev passiveImage (v : Node) := (perm v.v.q.incl).toPerm.range

/-- The data relevant to the product change survive both subgroup restriction
and a change of the space on which the cyclic problem is posed. -/
structure Profile where
  p : ℕ
  degree : ℕ
  z : Limits
  P : Panel z
  Y : Type
  passive : Subgroup (Equiv.Perm Y)

def profile (v : Node) : Profile :=
  ⟨v.p,v.degree,v.z,v.v.P,v.Y,v.passiveImage⟩

namespace Profile

variable (s : Profile)

def thin (J : Subgroup (Equiv.Perm s.Y)) : Profile := { s with passive := J }

def erase (B : Finset s.P.I) (J : Subgroup (Equiv.Perm s.Y)) : Profile :=
  { s with passive := J, P := s.P.without B }

def Restricts (w : Profile) : Prop := ∃ J ≤ s.passive, w = s.thin J
def Deletes (w : Profile) : Prop := ∃ B, ∃ J ≤ s.passive, w = s.erase B J

variable {s w u : Profile}

theorem Restricts.before (h : s.Restricts w) (e : w.Deletes u) : s.Deletes u := by
  obtain ⟨K,hK,rfl⟩ := h
  obtain ⟨B,J,hJ,rfl⟩ := e
  exact ⟨B,J,hJ.trans hK,rfl⟩

theorem Deletes.limits (h : s.Deletes w) : w.z = s.z := by
  obtain ⟨B,J,_,rfl⟩ := h
  rfl

theorem Deletes.solvable (h : s.Deletes w) (hs : Group.IsSolvable s.passive) :
    Group.IsSolvable w.passive := by
  obtain ⟨B,J,e,rfl⟩ := h
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective e)

end Profile

end Node

end GI.LogSquared.FrameRAM
end
