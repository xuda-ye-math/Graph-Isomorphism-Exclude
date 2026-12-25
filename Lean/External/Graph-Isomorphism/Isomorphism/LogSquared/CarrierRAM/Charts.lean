module

public import Isomorphism.LogSquared.CarrierRAM.Limits
public import Isomorphism.LogSquared.LinearRAM.Packet
public import Isomorphism.LogSquared.MarkedRAM.Packet
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Profiles

@[expose] public section

/-! # Both chart formats share an explicit request profile -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.Carrier
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track
variable {d e : ℕ} {j : Internal d} {R : Frame j}

open GI.Quartic.Large.Linear GI.Quartic.OrdinaryRAM
open Jobs.Visible.Limits
open GI.RAM GI.RAM.Formula

open GI.Faithful.Ordinary.Elementary GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open scoped IsMulCommutative GI.Faithful.Layer.Slice
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
variable {hd : 5 ≤ d}

open Jobs.ChartRAM

def principal (v : Wide.Principal.Packet R e hd) (b : GI.Tables.Answer (v.item.task.Γ v.frame))
    (y : v.item.task.PrincipalRequest v.frame v.item.inside v.live) : Jobs.ChartRAM.Query :=
  Jobs.ChartRAM.Query.ofChart (v.item.task.principalDirect v.frame v.item.inside v.live v.exact b)
    (v.item.task.principalLayout v.frame v.item.inside v.live v.exact b)
    (v.item.task.principalGenerators v.frame v.item.inside v.live)
    (v.item.task.top v.frame).range.subtype j.measure (v.item.task.gamma v.frame).length y

theorem principal_profile (v : Wide.Principal.Packet R e hd) (b : GI.Tables.Answer (v.item.task.Γ v.frame))
    (y : v.item.task.PrincipalRequest v.frame v.item.inside v.live)
    (hy : v.item.task.LinearFits v.frame v.item.inside v.live y) :
    Profile (principal v b y) (v.item.task.linearCounts v.frame v.item.inside v.live) := by
  have roots := v.item.task.principal_direct_lengths v.frame v.item.inside v.live v.exact b
  exact ⟨rfl,rfl,rfl,rfl,v.item.task.principal_generators_length v.frame v.item.inside v.live,
    roots.1,roots.2,hy.1,hy.2⟩

def marked (v : Active.Packet R e hd) : Jobs.ChartRAM.Query :=
  Jobs.ChartRAM.Query.ofChart (Active.presentation v.item v.seed v.mark) (Active.layout v.item v.seed v.mark)
    (MarkedChart.basis v.item v.seed v.mark) (v.item.task.top v.frame).range.subtype
    j.measure (v.item.task.gamma v.frame).length v.request

def markedCounts (v : Active.Packet R e hd) : OrbitSolver.Counts :=
  {v.item.task.orbitCounts v.frame v.seed with chart := Active.degree v.item v.seed v.mark}

set_option maxHeartbeats 1100000 in
theorem marked_profile (v : Active.Packet R e hd) : Profile (marked v) (markedCounts v) := by
  have h := v.small
  simp only [Active.Fits,GI.Vector.Affine.Job.Seed.orbitListBound,Nat.card_eq_fintype_card] at h
  refine ⟨rfl,rfl,rfl,List.length_finRange,?_,Active.roots_length v.item v.seed v.mark,
    Nat.zero_le _,h.1,h.2⟩
  dsimp only [marked,Jobs.ChartRAM.Query.ofChart,MarkedChart.basis]
  rw [List.length_map,v.seed.orbitGenerators_length]
  rfl

end GI.LogSquared.Wide.VectorEntry.Carrier
end
