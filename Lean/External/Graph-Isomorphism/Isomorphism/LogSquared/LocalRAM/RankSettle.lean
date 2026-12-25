module

public import Isomorphism.LogSquared.LocalRAM.RankOpen
public import Isomorphism.LogSquared.LocalRAM.RankSpin

@[expose] public section

/-! # From the initial test through all reached rank reductions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Quartic.OrdinaryRAM.Regular
open GI.Height GI.Height.Alignment
open GI.RAM.ShortRead
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Linked.Presented.Side

namespace Rank

private theorem log_step (p : Port) {A B : Type} (u : p.Program A)
    (v : A → p.Program B) (fee : ℕ) :
    p.log u ++ p.log (v (p.output u)) = p.log (.charge fee (u.bind v)) := by
  unfold Port.log events
  rw [Query.requests,Query.requests_bind,List.flatMap_append]

private theorem reply_step (p : Port) {A B : Type} (u : p.Program A)
    (v : A → p.Program B) (fee : ℕ) :
    p.output (v (p.output u)) = p.output (.charge fee (u.bind v)) := by
  unfold Port.output
  rw [Query.run,Query.run_bind]

namespace Run

variable {r : ℕ} (x : Run r)

abbrev settle :=
  Joined.settle x.main x.address x.entry x.R (x.ord x.main) (x.s.contains x.w)
    x.A x.B (x.s.left_aligned x.w) (x.s.right_aligned x.w)
    x.station.space x.station.tables x.fee x.u

abbrev settled := x.port.output x.settle

def next (a : Answer (x.A.Product x.B)) : x.port.Program (Option x.Ready) :=
  match x.A.accept x.B x.u a with
  | none => .done none
  | some z => Joined.loop x.round none x.fuel z

theorem split : x.settle = Query.charge x.fee (x.seed.bind x.next) := by
  unfold settle Joined.settle Joined.fixed
  apply congrArg (Query.charge x.fee)
  apply congrArg (Query.bind x.seed)
  funext a
  unfold next
  cases x.A.accept x.B x.u a <;> rfl

theorem next_eq : x.next x.initialValue = x.spin x.start := by
  unfold next start
  cases x.A.accept x.B x.u x.initialValue <;> rfl

theorem log_settle :
    x.port.log x.seed ++ x.port.log (x.spin x.start) = x.port.log x.settle := by
  rw [split,← next_eq]
  exact log_step x.port x.seed x.next x.fee

theorem out_settle :
    x.wire.done (x.port.output (x.spin x.start)) = x.wire.done x.settled := by
  rw [settled,split,← next_eq]
  exact congrArg x.wire.done (reply_step x.port x.seed x.next x.fee)

end Run

variable {α : Type} {Γ : Formula.Context α} {r : ℕ}
    {x : α → Run r}
    (ports : Ports Γ x)
    (h : Row.LongBasis Γ (fun i => (x i).row))
include ports h

theorem settle :
    Plays Γ (fun i => (x i).port.log (x i).settle)
      (fun i => (x i).wire.done (x i).settled) := by
  have a := (seed ports.main (fun i => (x i).toVisit) ports.tables ports.good ports.visible ports.scale).bind
    (r := fun i => (x i).port.log ((x i).spin (x i).start))
    (v := fun i => (x i).wire.done ((x i).port.output ((x i).spin (x i).start)))
    (fun e hw => spin (x := fun i => x (e i)) (ports.reindex e) (h.reindex e)
      (fun i => (x (e i)).start)
      (open_word (x := fun i => x (e i)) (ports.reindex e) (h.reindex e) hw))
  exact a.congr (fun i => (x i).log_settle) (fun i => (x i).out_settle)

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
