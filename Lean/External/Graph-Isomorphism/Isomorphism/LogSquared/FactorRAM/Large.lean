module

public import Isomorphism.SingleExponential.Ordinary.Alphabet.Display
public import Isomorphism.LogSquared.FactorRAM.Images

@[expose] public section

/-! # Reading every natural generator from a successful large recognition -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.FactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.Cascade (allowance capacity)

open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks (Catalogue)
open GI.Abelian.Realize GI.Height.Compute GI.Tables.Label.Decode

namespace Natural
variable {x : α → Catalogue}

theorem images (r : Catalogue.Display Γ x) (a : ∀ i, (x i).degree ≠ 0) :
    PermList Γ (fun i => (x i).s.map
      (fun g => (((x i).chart (a i)).z.recognize g).val)) := by
  let n := fun i => (x i).s.length
  have p := (r.liftFin n).pad (g := fun z => (x z.1).s.get z.2)
    (Atom.Probe.entries (l := fun i => (x i).s) (f := fun i => (x i).v.act) r.gens r.length)
  apply Atom.Probe.mapTables (l := fun i => (x i).s)
    (fun i g => (((x i).chart (a i)).z.recognize g).val) r.gen_count
  exact ((r.chart_ready a).liftFin n).natural (g := fun z => (x z.1).s.get z.2) p

end Natural

end GI.LogSquared.Wide.Wire.FactorPlay
end
