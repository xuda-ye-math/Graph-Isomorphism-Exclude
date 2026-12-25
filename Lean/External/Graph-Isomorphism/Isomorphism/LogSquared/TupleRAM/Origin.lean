module

public import Isomorphism.LogSquared.TupleRAM.Installed
public import Isomorphism.LogSquared.LocalRAM.TableOrigin

@[expose] public section

/-! # The installed hierarchy table program needs no primitive or refinement oracle -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.Bound GI.Tasks Track Job.Late
open GI.Quartic.OrdinaryRAM (AuxWire)
universe i
variable {l w u b m k : ℕ} {α : Type} {Γ : Formula.Context α} {y : α → Wire.Job}
    {main : GI.CFSG} {r : Rates} (A C : Monomial) (a : ℕ)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hw : Early.required l ≤ w) (hu : Early.sources l w ≤ u)
    (fee : α → ℕ) (pay : ∀ t, fee t ≤ Cost.workFee (y t).j k)
    (hs : Hierarchy.comparisonWork r l w a k ≤ b)
    (hc : Hierarchy.comparisonCalls r l w ≤ m)
    (N : ∀ t, Job.Net.{i} (y t) main (Early.rules l w A C) w u l a b m)
    (h : ∀ t, Stair.Hard (y t).F (y t).hd (Early.rules l w A C))
    (E : ∀ t, AuxWire (N t).X)
    (P : Projections (Early.rules l w A C) w) (f : Responses) (e : ℕ)

local notation "office" => fun t => Sweep.Station.port (desk (N t) (h t) (E t) P f e
  (origin (x := y t) (fee t) r a main A C he hw hu (pay t) hs hc))

theorem installed_tables
    (hy : Job.Reads Γ y) (hf : ∀ d hd (v : Faithful.Input d), v.Good (f d hd v)) :
    Sweep.TablesPlay Γ (office) :=
  tables_at_origin A C a he hw hu fee pay hs hc N h E P f e
    (TuplePlay.cells main r) hy hf

end GI.LogSquared.Wide.Wire.TablesRun
end
