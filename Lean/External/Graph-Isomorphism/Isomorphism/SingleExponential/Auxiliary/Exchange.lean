module

public import Isomorphism.SingleExponential.Auxiliary.Service

@[expose] public section

/-!
# Child packets and replies at one coupling coset

The record uses the canonical coefficient basis. At every question
in the trace the basis computed by row saturation is that same basis.
Invalid questions are not emitted and have no records.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed Prime Cut
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset


abbrev Exchange := Bits × Bits

namespace Exchange

variable (x : Prime.Job) (C : x.N.Cover) (i : C.p.Index)

abbrev First := ∀ q : x.N.Vector C.p i, q.Over (x.N.A.projection x.N.η C.p i)

abbrev reader := actual (x.N.R.child C.p i) x.B.v

def child (q : x.N.Vector C.p i) (h : x.N.Valid C.p i q) (a : x.N.Coefficients C.p i q) :
    Prime.Job :=
  ⟨x.B,⟨x.N.child C.p i q h a,(x.N.decreases C i).le.trans x.z.property⟩⟩

def atQuestion (f : First x C i) (q : x.N.Vector C.p i) : Option Exchange := by
  classical
  exact if h : x.N.Valid C.p i q then
    some (Mail.packet (child x C i q h (x.N.canonical C.p i q)),
      Pullback.reply (reader x C i) (f q).answer)
    else none

end Exchange

namespace Branch

variable (r : Branch) (f : Service r.b)

abbrev exchange := Exchange.atQuestion r.b.x r.b.x.a.C r.b.i (Stages.first f.f)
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
  (Mail.packet (w.child q),(w.sheet f).response q)

theorem exchange (q : w.b.taskType) : w.r.exchange f (w.issue q) = some (w.record f q) := by
  unfold Branch.exchange Exchange.atQuestion
  erw [dite_eq_left (w.valid q),← w.standard q]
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

end GI.RAM.Auxiliary.SingleExponential.Mixed
