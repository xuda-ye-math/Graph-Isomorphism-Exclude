module

public import GIReduce.LogSquared.Positions.TreeRowSchedule
public import GIReduce.Query.Saved

@[expose] public section

/-!
# One stored answer per reachable roster pair, shared by all quotient branches
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
namespace Schedule
open Coupling
variable {G I : Type} [Group G] {W : RightAction G I} [DecidableEq I]
    (D : Schedule W) (P : G → I → Prop)

abbrev Answer (p : I × G) := Stack.Reply (ordered W P p.1 (W.act p.1 p.2))

def save (p : I × G) (a : Answer (W := W) P p) := a.answer

abbrev Table := Query.Saved (save (W := W) P) id D.asks

variable (M : D.Table P)

def lookup (i : I) (t : G) :=
  M.data.find? fun z => decide (z.1.1 = i ∧ W.act z.1.1 z.1.2 = W.act i t)

theorem present (i : I) (t : G) : ∃ z, D.lookup P M i t = some z := by
  obtain ⟨r,hr,he⟩ := D.has_pair i t
  obtain ⟨a,ha⟩ := M.get hr
  apply Option.isSome_iff_exists.mp
  rw [lookup,List.find?_isSome]
  exact ⟨_,ha,decide_eq_true ⟨rfl,he⟩⟩

def entry (i : I) (t : G) := (D.lookup P M i t).bind Prod.snd

theorem entry_ok (i : I) (t : G) :
    answers (D.entry P M i t) = ordered W P i (W.act i t) ∧
      BudgetTest.Short (D.entry P M i t) := by
  obtain ⟨z,hz⟩ := D.present P M i t
  rw [entry,hz,Option.bind_some]
  have hx := List.find?_some hz
  obtain ⟨he,ha⟩ := of_decide_eq_true hx
  obtain ⟨a,h⟩ := M.valid _ (List.mem_of_find?_eq_some hz)
  change a.answer = z.2 at h
  rw [← h]
  refine ⟨a.sound.trans ?_,a.short⟩
  change ordered W P z.1.1 (W.act z.1.1 z.1.2) = _
  rw [ha,he]

end Schedule
end Batch

end Mixed
end GI.LogSquared.Positions
end

