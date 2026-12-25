module

public import Isomorphism.LogSquared.FactorRAM.Projection

@[expose] public section

/-! # Reading the exact large alternating degree of the seed -/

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

open GI.RAM.First.Quartic GI.RAM.ShortRead
open GI.Graph.FirstPlans.Frame.Layers (columns header)
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.Large.Linear.Engine.Order (binary_order)
open GI.Height.Compute
namespace Work
variable (z : Problem) (t : Request z)

abbrev detected : Option ℕ :=
  letI := (seed z t).equality
  Detect.recognize (Factors.domain (seed z t)) (seed z t).generators (seed z t).generates

end Work
variable {p : α → Problem} {main : GI.CFSG} {r : Tables.Rates}
    {y : ∀ i, Tables.Fixed.Job (p i).x.s (p i).x.H}

namespace Data
variable (h : Data Γ p y)
include h

theorem displayed : Num Γ (fun i => (Display.image (Work.part (p i) (y i))
    (Work.seed (p i) (y i))).n) ∧
    PermList Γ (fun i => (Work.seed (p i) (y i)).generators.map
      (Display.image (Work.part (p i) (y i)) (Work.seed (p i) (y i))).act) :=
  Display.visible (fun i => Work.part (p i) (y i)) (fun i => Work.seed (p i) (y i))
    h.size h.low h.seeded.root

theorem detected : Num Γ (fun i => (Work.detected (p i) (y i)).getD 0) :=
  recognized binary_order (trials binary_order) profiles
    (fun i => Display.image (Work.part (p i) (y i)) (Work.seed (p i) (y i)))
    (fun i => (Work.seed (p i) (y i)).generators)
    (fun i => (Work.seed (p i) (y i)).generates) h.displayed.1 h.displayed.2

theorem missed : Num Γ (fun i => bit (Work.detected (p i) (y i) = none)) := by
  apply (bit_isZero h.detected).congr
  intro i
  cases e : Work.detected (p i) (y i) with
  | none => simp [bit]
  | some v =>
    let w := Work.seed (p i) (y i)
    let _ := w.equality
    have hv := ((Detect.recognize_iff (Factors.domain w) w.generators w.generates).mp e).1
    rw [Option.getD_some,bit_false (by omega),bit_false (Option.some_ne_none _)]

end Data

end GI.LogSquared.Wide.Wire.FactorPlay
end
