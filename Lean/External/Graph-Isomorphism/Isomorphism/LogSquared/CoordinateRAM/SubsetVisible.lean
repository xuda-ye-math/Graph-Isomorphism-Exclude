module

public import Isomorphism.LogSquared.CoordinateRAM.Radix
public import Isomorphism.LogSquared.CoordinateRAM.Recover

@[expose] public section

/-! # The four subset digits have unconditional readable radices -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

include h in
theorem subsets : ActiveValues Γ y (fun b => subWidth (y b)) := by
  let n := fun b => (y b).D.activeRows.length
  exact radixRead ((layers h).liftFin n) (fun z => (y z.1).D.activeRows.get z.2)
    ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩ (h.degree.liftFin n)

def ExtraVisible : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob),
    ChartData Γ y → ActiveValues Γ y (fun b => extraWidth (y b))

theorem sizes (extra : ExtraVisible) : SizesVisible :=
  fun y h => ⟨subsets h,extra y h⟩

theorem recover_extra (extra : ExtraVisible) (test : MovingVisible) (f : FixedVisible) :
    Renders := recover_table (sizes extra) test f

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
