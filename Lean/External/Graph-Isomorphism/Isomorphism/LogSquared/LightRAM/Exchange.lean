module

public import Isomorphism.LogSquared.LightRAM.Service

@[expose] public section

/-! # Bind requests to the framed child selected by the weighted recursion -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset


abbrev Exchange := Bits × Bits

namespace Exchange

variable (x : Job) (i : x.Index)

abbrev Replies := ∀ q : x.N.Vector x.z.p i, q.Over (x.N.A.projection x.N.η x.z.p i)

def atQuestion (f : Replies x i) (q : x.N.Vector x.z.p i) : Option Exchange :=
  (x.lower i q).map fun y => (y.packet, Pullback.reply (x.childAct i) (f q).answer)

end Exchange

namespace Branch

variable (r : Branch) (f : Service r.b)

abbrev exchange := Exchange.atQuestion r.b.x r.b.i (Stages.first f.f)
abbrev questions := (r.follow.requests f.f).filterMap Sum.getLeft?
abbrev journal := (r.questions f).filterMap (r.exchange f)
abbrev result := r.follow.run f.f
abbrev output := Pullback.reply r.b.x.act (r.result f)

theorem empty (h : r.aim = none) : r.journal f = [] := by
  rw [journal,questions,r.reject h]
  rfl

theorem rejected (h : r.aim = none) : r.output f = [false] := by
  rw [output,result,r.reject h]
  rfl

end Branch

namespace Win

variable (w : Win) (f : Service w.b)

abbrev record (q : w.b.taskType) : Exchange :=
  (Job.packet (w.child q),(w.sheet f).response q)

theorem exchange (q : w.b.taskType) : w.r.exchange f (w.issue q) = some (w.record f q) := by
  unfold Branch.exchange Exchange.atQuestion
  rw [w.lower q]
  rfl

private theorem firstOnly {A B C : Type*} (x : List A) (y : List B) (z : List C) :
    (x.map Sum.inl ++ (y.map (fun p => Sum.inr (Sum.inl p)) ++
      z.map (fun q => Sum.inr (Sum.inr q)))).filterMap Sum.getLeft? = x := by
  simp only [List.filterMap_append,List.filterMap_map,Function.comp_def,
    Sum.getLeft?,List.filterMap_none,List.filterMap_some,List.append_nil]

theorem questions : w.r.questions f = w.taskList.map w.issue := by
  rw [Branch.questions,w.program]
  have stages := Stages.chain_requests f.f w.gather w.middle w.last
  refine (congrArg (List.filterMap Sum.getLeft?) stages).trans ((firstOnly _ _ _).trans ?_)
  exact GI.Position.Batches.Context.Corrections.gatherOver_requests
    (D := w.b.x.N.D) w.b.E _ _ _ _ _ _ _ _ _ _

theorem journal : w.r.journal f = w.taskList.map (w.record f) := by
  rw [Branch.journal,w.questions f,List.filterMap_map]
  have e : w.r.exchange f ∘ w.issue = fun q => some (w.record f q) := funext (w.exchange f)
  rw [e]
  exact congrFun (List.filterMap_eq_map (f := w.record f)) _

theorem incoming : (w.r.journal f).map Prod.snd = (w.sheet f).replies := by
  rw [w.journal,List.map_map]
  rfl

end Win

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
