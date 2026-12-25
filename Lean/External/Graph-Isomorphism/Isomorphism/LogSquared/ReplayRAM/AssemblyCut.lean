module

public import Isomorphism.LogSquared.ReplayRAM.AssemblyBase

@[expose] public section

/-! # Use the same faithful reply during the cut and after projection -/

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

abbrev Mid (c : Rules) (w e : ℕ) (v : Visit) :=
  GI.Quartic.First (params c w e) v.j

def answers : GI.Quartic.Replies (params c w e) v.j := fun y => S.f v.d v.hd y.val

def result (j : Mid c w e v) :=
  Wide.Wire.reply S.family S.proj S.f e v.d v.hd j.val

theorem second (j : Mid c w e v) :
    Query.induced ((S.T v.d v.hd).second v.hd v.j) (S.answers v) j =
      S.result v j := by
  rw [Query.induced,Enumeration.Passes.second,Query.reindex_run,S.whole_eq]
  rfl

def cut (h : S.source.Active v) := (S.T v.d v.hd).cut v.j h.size
def mids (h : S.source.Active v) := (S.cut v h).requests (S.result v)

theorem finish (h : S.source.Active v) :
    (S.source.plan v h).run (S.source.response v) = (S.cut v h).run (S.result v) := by
  change ((S.cut v h).substitute ((S.T v.d v.hd).second v.hd v.j)).run (S.answers v) = _
  rw [Query.run_substitute,funext (S.second v)]

theorem compact (h : S.source.Active v) (j : Mid c w e v) (mem : j ∈ S.mids v h) :
    v.d + 2 + j.val.degree ≤ (v.size+2)^S.u ∧ j.val.Compact ∧
      First (params c w e).domains v.d v.size j.val.measure j.val.logOrder :=
  ((S.cost _ v.hd).cut v.j h.size h.large (S.result v)).2.2 j mem

theorem count (h : S.source.Active v) : (S.mids v h).length ≤ (v.size+2)^S.r :=
  ((S.cost _ v.hd).cut v.j h.size h.large (S.result v)).2.1

end Assembly

end GI.LogSquared.Replay
end
