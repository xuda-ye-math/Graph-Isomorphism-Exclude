module

public import Isomorphism.LogSquared.ReplayRAM.AssemblyCut

@[expose] public section

/-! # Identify the complete list of lower calls in the first trace -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses WholeJob Site Phase)
namespace Assembly

variable {c : Rules} {w e : ℕ} (S : Assembly c w e)

variable (v : Visit)

def response (j : Mid c w e v) : ∀ y, GI.Quartic.ProposedReply (params c w e) j.val y :=
  fun y => S.f v.d v.hd y.val

def wholeRun (j : Mid c w e v) :=
  round (S.family.use v.d v.hd) v.hd e (S.proj.use v.d v.hd) (S.proj.correct _ v.hd) j.val

def subjects (j : Mid c w e v) :=
  ((S.wholeRun v j).requests (S.response v j)).map Subtype.val

theorem visits (h : S.source.Active v) :
    (S.source.offers v h).map Subtype.val = (S.mids v h).flatMap (S.subjects v) := by
  change (((Pass.join (S.T v.d v.hd) v.hd).expand v.j h.size h.large).requests
    (S.answers v)).map Subtype.val = _
  rw [Pass.requests,funext (S.second v),List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  rw [S.whole_eq,List.map_map]
  rfl

end Assembly

end GI.LogSquared.Replay
end
