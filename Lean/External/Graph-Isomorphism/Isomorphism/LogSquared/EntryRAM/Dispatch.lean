module

public import Isomorphism.LogSquared.EntryRAM.Cells

@[expose] public section

/-! # The validated displacement table in the relative algorithm -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.RelativeEntry

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.RAM.First.Quartic.Inflation GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear GI.Quartic.Large.Linear.Jobs.VectorRAM
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Vector.Homogeneous.Relative
open GI.LogSquared.Feedback GI.Tables GI.Tables.Fixed
open GI.LogSquared.Wide.Wire.Payload GI.LogSquared.Wide.Wire.RelativeRun
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : ℕ}
variable {main : GI.CFSG} {r : Rates}

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open GI.Bound GI.Faithful.Ordinary.Frame.Mixed GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Wide.Wire.ProjectedPlay (PairStage PairData Runs)

namespace Trial
variable (z : Trial e r) (main : GI.CFSG) (hn : z.x.origin = none) (w : z.x.Seed)

include hn in
theorem fixed : z.N.action.left.ker ≤ (z.rows main w).action.toPerm.ker :=
  TerminalEntry.fixed_prepared w z.simple (z.x.origin_none hn) main

include hn in
theorem room : Equations.Room z.s ((z.source w).orbit main).points.length
    (TerminalEntry.width z.scene.size) z.N.gens.length :=
  TerminalEntry.displacement_room (GI.LogSquared.Affine.prepare w z.simple
    (z.x.origin_none hn) main) z.bounds z.hd

include hn in
theorem checked : TerminalEntry.validateRows z.D z.b.i (z.rows main w) (z.grid main w) = true :=
  TerminalEntry.valid_rows z.D z.b.i _ _ (z.fixed main hn w) (z.accurate main w)

include hn in
theorem visible : GI.Vector.Homogeneous.Terminal.Visible
    (z.scene.y.problem.denote.comp z.b.i.into) (z.table main w) :=
  TerminalEntry.visible_rows z.D z.b.i _ _ (z.fixed main hn w) (z.checked main hn w)

include hn in
theorem fits : (z.table main w).measure z.T ≤ z.scene.a.n :=
  (Equations.table_size (z.rows main w) z.T (z.grid main w)
    (z.accepted main w) (z.room main hn w)).trans z.hc

abbrev last := (z.p.tables main z.b.i z.bounds (z.table main w)
  (z.visible main hn w) (z.fits main hn w)).body

abbrev submit (v : z.Index main w × z.Index main w → z.N.Clipped) :=
  (TerminalEntry.dispatch z.D z.b.i (z.rows main w) (Equations.grid v)
    (z.fixed main hn w) (z.p.tables main) z.bounds (z.room main hn w) z.hc z.simple).body

theorem last_eq : z.submit main hn w (z.port.output (z.batch main w)) = z.last main hn w := by
  unfold submit TerminalEntry.dispatch
  erw [dite_eq_left (z.checked main hn w)]
  rfl

theorem seed : z.tail main hn (.inr w) =
    .charge z.fee ((z.batch main w).bind (z.submit main hn w)) := rfl

theorem seed_log : z.port.log (z.tail main hn (.inr w)) =
    z.port.log (z.batch main w) ++ z.port.log (z.last main hn w) := by
  rw [z.seed main hn w]
  change z.port.log ((z.batch main w).bind (z.submit main hn w)) = _
  erw [z.port.log_bind,z.last_eq]

theorem seed_out :
    z.port.output (z.tail main hn (.inr w)) = z.port.output (z.last main hn w) := by
  rw [z.seed main hn w]
  change z.port.output ((z.batch main w).bind (z.submit main hn w)) = _
  unfold Sweep.Port.output
  erw [Query.run_bind,z.last_eq]

end Trial

end GI.LogSquared.Wide.Wire.RelativeEntry
end
