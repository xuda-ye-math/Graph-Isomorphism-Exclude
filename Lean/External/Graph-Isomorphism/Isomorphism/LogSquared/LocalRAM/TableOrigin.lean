module

public import Isomorphism.LogSquared.LocalRAM.TableSolve

@[expose] public section

/-! # The precise table provider of the network on every extended input -/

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

theorem tables_at_origin (run : CellRuns main r) (hy : Job.Reads Γ y)
    (hf : ∀ d hd (v : Faithful.Input d), v.Good (f d hd v)) :
    Sweep.TablesPlay Γ (office) := by
  let X := office
  intro β Δ g inc G inst s R S t ht fits split packet
  let x : β → Atlas := fun j => ⟨X (g j),G j,s j,R j,S j,fee (g j),fits j⟩
  let z : ∀ j, (x j).Task := fun j => ⟨t j,ht j,he,(y (g j)).hd⟩
  have data : ContextData Δ x z :=
    ⟨⟨packet,split⟩,⟨(Num.const Δ 16).add (hy.packet.weaken inc).length,
      fun _ q => Job.supply_good hf q,fun _ _ => rfl⟩,hy.degree.weaken inc,hy.scale.weaken inc,
      Cap.fixed_power ((hy.degree.weaken inc).add (Num.const Δ 2)) (w+1),
      (Cap.fixed_power ((hy.degree.weaken inc).add (Num.const Δ 2)) (w+2)).mul
        (Cap.fixed_power ((Num.const Δ 16).add (hy.packet.weaken inc).length) (w+2))⟩
  exact solve run data

end GI.LogSquared.Wide.Wire.TablesRun
end
