module

public import Isomorphism.LogSquared.FrameRAM.Cascade

@[expose] public section

/-! # Cost and external log of a list of internal requests -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
variable (f : Policy)
def call (t : Ticket) : GI.Quartic.OrdinaryRAM.Call := ⟨true,t.arg,answer f t,[],t.fee⟩

theorem script (l : List Ticket) :
    GI.LogSquared.Feedback.Stack.script (l.map (call f)) = dialogue f l := by
  rw [GI.LogSquared.Feedback.Stack.script,List.map_map]
  rfl

theorem cost (l : List Ticket) :
    GI.LogSquared.Feedback.Stack.weight (l.map (call f)) = debit l := by
  rw [GI.LogSquared.Feedback.Stack.weight,List.map_map]
  rfl

theorem log (l : List Ticket) : (l.map (call f)).flatMap GI.Quartic.OrdinaryRAM.Call.log = [] := by
  induction l with
  | nil => rfl
  | cons t l ih => exact ih

theorem smaller {V : Ticket → Prop} {M : ℕ} {t : Ticket} {l : List Ticket} {y : Bits}
    (h : Safe V M t l y) {q : Ticket} (e : q ∈ l) : q.fee < t.fee := by
  have a := h.2.2.2.2
  have b : q.fee ≤ debit l :=
    List.single_le_sum (l := l.map Ticket.fee) (fun _ _ => Nat.zero_le _) q.fee (List.mem_map_of_mem e)
  omega

theorem enlarge {R : GI.LogSquared.Feedback.Stack.Rule} {M n b : ℕ} {x y : Bits} {l : Script}
    (p : GI.LogSquared.Feedback.Stack.Executes R M x y l n) (h : n ≤ b) : GI.LogSquared.Feedback.Stack.Executes R M x y l b := by
  refine ⟨p.1,?_⟩
  intro w t v seen rest saved
  obtain ⟨j,run,steps⟩ := p.2 seen rest saved
  exact ⟨j,run,by omega⟩
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
