module

public import Isomorphism.LogSquared.ReplayRAM.AssemblyRequests

@[expose] public section

/-! # Keep the top projection even when the faithful branch is empty -/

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
variable (j : Mid c w e v)

abbrev Row := Wide.Packet (whole j.val) c w

def batch := (S.family.use v.d v.hd).expand j.val (whole j.val) (whole_exact _)

def site (z : Row v j) : Site c w := ⟨v.d,v.hd,j.val,z⟩

def ans (z : Row v j) := (site v j z).answer S.proj S.f e

def rows := (S.batch v j).requests (S.ans v j)
def phase (z : Row v j) := (site v j z).phase S.proj S.f

def projection (y : Phase) : Bits × Bits :=
  (ShortRead.Second.project y.N y.r.topQuestion,y.r.topReply y.z)

def requests (y : Phase) : List (Command y.d) :=
  .inl (projection y) :: (y.dispatch.requests y.f).map (fun z => .inr z.val)

def script (z : Row v j) : List (Command v.d) := requests (S.phase v j z)

def commands := (S.rows v j).flatMap (S.script v j)

theorem filtered (y : Phase) :
    (requests y).filterMap proposed = (y.dispatch.requests y.f).map Subtype.val := by
  unfold requests
  generalize y.dispatch.requests y.f = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    change _ :: _ = _ :: _
    exact congrArg (x.val :: ·) ih

theorem sent (z : Row v j) :
    (S.script v j z).filterMap proposed =
      (((site v j z).step S.proj e).requests (S.response v j)).map Subtype.val := by
  refine (filtered (S.phase v j z)).trans ?_
  dsimp only [site,Wide.Wire.Site.step,Wide.localStep]
  rw [Query.reindex_requests,List.map_map]
  rfl

theorem kept : (S.commands v j).filterMap proposed = S.subjects v j := by
  rw [commands,List.filterMap_flatMap,subjects,wholeRun,Wide.round,Query.requests_substitute,
    List.map_flatMap]
  apply List.flatMap_congr
  intro z _
  exact S.sent v j z

end Assembly

end GI.LogSquared.Replay
end
