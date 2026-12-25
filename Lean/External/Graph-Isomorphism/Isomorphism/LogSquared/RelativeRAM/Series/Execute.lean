module

public import Isomorphism.LogSquared.RelativeRAM.Series.Schedule

@[expose] public section

/-! # Depth-first execution with one root workspace and one root visit allowance -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

theorem enlarge {R : Stack.Rule} {M n b : ℕ} {x y : Bits} {l : Script}
    (p : Stack.Executes R M x y l n) (h : n ≤ b) : Stack.Executes R M x y l b := by
  refine ⟨p.1,?_⟩
  intro w t v seen rest saved
  obtain ⟨j,run,steps⟩ := p.2 seen rest saved
  exact ⟨j,run,by omega⟩

namespace Schedule
variable {x : Fiber} {main : GI.CFSG} {he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1}
    {r : Rates} {hd : 5 ≤ x.X.d} (s : Schedule (x := x) main he r hd)

theorem run {root : ℕ} (u : Node x) (h : u.Fits root) :
    Stack.Executes s.rule (room x root) u.input (x.result (u.solve main he r hd))
      (x.X.log (u.solve main he r hd)) u.fuel := by
  induction u using WellFounded.induction (measure (fun v : Node x => v.C.depth)).wf with
  | h u ih =>
    have localRun : s.rule u.input (Stack.script (s.calls u)) (x.result (u.solve main he r hd)) :=
      ⟨u,rfl,rfl,rfl⟩
    have short := (u.reply_le main he r hd).trans (Nat.le_add_left _ (root + extent x ^ 14))
    rw [← (s.valid u).log]
    apply enlarge _ (s.valid u).price
    apply Stack.execute localRun h.2 short _ rfl
    intro e mem
    rcases (s.valid u).proper e mem with ⟨q,rfl⟩ | ⟨v,hv,rfl⟩
    · exact ⟨by intro he; contradiction,fun _ => ⟨rfl,rfl⟩⟩
    · exact ⟨fun _ => ih v hv.1 (v.small_fits (hv.2.2.trans h.1) hv.2.1),
        by intro he; contradiction⟩

end Schedule

end GI.LogSquared.Wide.Wire.RelativeCascade
end
