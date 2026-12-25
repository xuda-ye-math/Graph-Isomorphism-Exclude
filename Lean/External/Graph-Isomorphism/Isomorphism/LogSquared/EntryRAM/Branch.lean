module

public import Isomorphism.LogSquared.EntryRAM.Trial

@[expose] public section

/-! # The origin test and the first successful affine reply -/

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
variable (z : Trial e r)

variable (main : GI.CFSG)

theorem translation (a : z.N.V) (ha : z.x.origin = some a) :
    z.solve main = .charge z.fee ((z.compare a (z.x.target + a)).bind fun r => .done r.data) := by
  unfold solve TerminalEntry.simpleCase
  dsimp only [TerminalEntry.Stage.charge]
  split
  · rename_i b hb
    have e := Option.some.inj (hb.symm.trans ha)
    subst b
    rfl
  · rename_i h
    exact (Option.some_ne_none _ (ha.symm.trans h)).elim

variable (hn : z.x.origin = none)

abbrev first := z.x.first z.simple (z.x.origin_none hn)

abbrev tail (a : z.x.Reply ⊕ z.x.Seed) :=
  (TerminalEntry.alternative z.D (z.p.tables main) z.fee main z.hd z.hc z.b.i
    z.x z.bounds z.simple z.B (z.x.origin_none hn) a).body

theorem search :
    z.solve main = .charge z.fee (.charge ((z.first hn).rounds + (z.first hn).steps)
      (z.tail main hn (z.first hn).out)) := by
  unfold solve TerminalEntry.simpleCase
  dsimp only [TerminalEntry.Stage.charge]
  split
  · rename_i _ h
    exact (Option.some_ne_none _ (h.symm.trans hn)).elim
  · rfl

theorem search_log :
    z.port.log (z.solve main) = z.port.log (z.tail main hn (z.first hn).out) := by
  rw [z.search main hn]
  rfl

theorem search_out :
    z.port.output (z.solve main) = z.port.output (z.tail main hn (z.first hn).out) := by
  rw [z.search main hn]
  rfl

theorem hit (b : z.x.Reply) :
    z.tail main hn (.inl b) = .done b.answer := rfl

theorem translation_log (a : z.N.V) (ha : z.x.origin = some a) :
    z.port.log (z.solve main) = z.port.log (z.compare a (z.x.target + a)) := by
  rw [z.translation main a ha]
  change z.port.log ((z.compare a (z.x.target + a)).bind fun v => .done v.data) = _
  erw [z.port.log_bind]
  exact List.append_nil _

theorem translation_out (a : z.N.V) (ha : z.x.origin = some a) :
    z.port.output (z.solve main) = (z.port.output (z.compare a (z.x.target + a))).data := by
  rw [z.translation main a ha]
  change ((z.compare a (z.x.target + a)).bind fun v => .done v.data).run z.port.f = _
  erw [Query.run_bind]
  rfl

end Trial

end GI.LogSquared.Wide.Wire.RelativeEntry
end
