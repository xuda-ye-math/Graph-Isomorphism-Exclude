module

public import Isomorphism.LogSquared.FrameRAM.Profile
public import Isomorphism.LogSquared.FrameRAM.SweepNode

@[expose] public section

/-! # Subgroup screens preserve the panel and restrict only its passive projection -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
variable (v : Node) (c : GeneratorCoset v.H)

theorem currentProfile : v.profile.Restricts (v.current c).profile := by
  refine ⟨(v.current c).passiveImage,?_,rfl⟩
  change (perm (v.current c).v.q.incl).toPerm.range ≤ (perm v.v.q.incl).toPerm.range
  rw [perm,perm,RightAction.toPerm_ofPerm,RightAction.toPerm_ofPerm]
  rintro _ ⟨g,rfl⟩
  exact ⟨g.val,rfl⟩

theorem tailProfile (K : Subgroup (v.ambient c)) (s : Seeds K) :
    v.profile.Restricts (v.tailNode c K s).profile := by
  refine ⟨(v.tailNode c K s).passiveImage,?_,rfl⟩
  change (perm (v.tailNode c K s).v.q.incl).toPerm.range ≤ (perm v.v.q.incl).toPerm.range
  rw [perm,perm,RightAction.toPerm_ofPerm,RightAction.toPerm_ofPerm]
  rintro _ ⟨g,rfl⟩
  exact ⟨v.embed c K g,rfl⟩

end Node

end GI.LogSquared.FrameRAM
end
