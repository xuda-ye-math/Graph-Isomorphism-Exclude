module

public import Isomorphism.LogSquared.BoardRAM.Trial

@[expose] public section

/-! # Read the decoded answer without extending the diagonal transcript -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

open GI.Faithful.Linked GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.RAM.Quartic.Focus
open GI.RAM.ShortRead.Pullback

namespace Trial
variable {G Q H : Type} [Group G] [Group Q] {m s k n : ℕ}
    {x : Sweep.Port} {t : Paired x.d m s k n G Q}
    (r : Trial x t) (u v : Perm n) (decode : Answer G → Answer H)

theorem accept (ht : t.test = true) :
    x.log (r.branch u v decode) = x.log (r.run u v ht) ∧
    x.output (r.branch u v decode) = decode (x.output (r.run u v ht)) := by
  rw [branch,dite_eq_left ht,x.log_bind]
  constructor
  · exact List.append_nil _
  rw [Sweep.Port.output,GI.Query.run_bind]
  rfl

theorem reject (hn : t.test ≠ true) :
    x.log (r.branch u v decode) = [] ∧ x.output (r.branch u v decode) = none := by
  rw [branch,dite_eq_right hn]
  exact ⟨rfl,rfl⟩

end Trial

end GI.LogSquared.Wide.Wire.ShortBoards
end
