module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Distinguish

@[expose] public section

/-! # The natural alternating branch is decidable from the original input -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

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

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.RAM.First.Quartic GI.RAM.ShortRead
open GI.Graph.FirstPlans.Frame.Layers (columns header)
open GI.Abelian.Realize GI.Height.Compute GI.Tables.Label.Decode
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

theorem reject {m : ℕ} (c : SmallAlt.Plan m) :
    Num Γ (fun i => bit (Work.small (p i) (y i) c = none)) := by
  let v := fun i => FactorPlay.Display.image (Work.part (p i) (y i)) (Work.seed (p i) (y i))
  let s : ∀ i, List (v i).G := fun i => (Work.seed (p i) (y i)).generators
  have fin : ∀ i, Finite (v i).G := fun i => Finite.of_injective _ (v i).faithful
  have showList : FactorPlay.Small.ScanList Γ v s := ⟨h.displayed.1,h.displayed.2⟩
  exact showList.reject c (fun i => (Work.seed (p i) (y i)).generates)

theorem other : Num Γ (fun i => bit (¬Work.letters (p i) (y i))) :=
  (bit_and h.missed (bit_and (h.reject SmallAlt.seven) (h.reject SmallAlt.eight))).congr
    (fun i => congrArg bit (propext (Work.excluded (p i) (y i))))

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
