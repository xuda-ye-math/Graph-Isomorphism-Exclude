module

public import Isomorphism.LogSquared.RelativeRAM.Table.Register

@[expose] public section

/-! # The terminal packet has one entry and no further requests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

namespace Atlas.Board

variable {x : Atlas} {z : x.Task} (b : x.Board z) (main : GI.CFSG) (r : Rates)

abbrev atStep (k : ℕ) := (state main r)^[k] b
abbrev terminal := b.atStep main r b.n
abbrev script (j : Fin b.n) := (b.atStep main r j.val).events main r
abbrev zero := (⟨0,b.positive⟩ : Fin b.n)

theorem stopped : ¬2 ≤ (b.terminal main r).n :=
  descent (state main r) Board.n (fun t => t.drops main r)
    (fun t => t.fixed main r) b.n b le_rfl

theorem full :
    (List.finRange b.n).flatMap (b.script main r) = x.X.log (b.solve main r) := by
  have eq := emit_prefix (state main r) (fun t => t.events main r)
    (fun t => x.X.log (t.solve main r)) (fun t => t.trace main r) b.n b
  change _ = _ ++ x.X.log ((b.terminal main r).solve main r) at eq
  rw [(b.terminal main r).last main r (b.stopped main r)] at eq
  exact (eq.trans (List.append_nil _)).symm

theorem same (k : ℕ) :
    x.X.output (b.solve main r) = x.X.output ((b.atStep main r k).solve main r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [atStep,Function.iterate_succ_apply']
    exact ih.trans ((b.atStep main r k).value main r)

theorem answer :
    let t := b.terminal main r
    x.X.output (b.solve main r) = shrink x.self.D.base (t.cell t.zero t.zero) := by
  rw [b.same main r b.n,(b.terminal main r).last main r (b.stopped main r)]
  rfl

end Atlas.Board

end GI.LogSquared.Wide.Wire.RelativeRun
end
