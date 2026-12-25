module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionReadUnit

@[expose] public section

/-! # Gather one matrix unit per active address in the listed order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart
open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.FiniteAlgebra.ExtensionRows
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))


open JobTape

variable (j k : ∀ b, DigitVector (y b) (i b))
    (hj : TensorEntry.Digits (w := fun b => Radices (y b) (i b))
      (fun b => slotOrder_spec (y b)) Γ j)
    (hk : TensorEntry.Digits (w := fun b => Radices (y b) (i b))
      (fun b => slotOrder_spec (y b)) Γ k)

include h hi hj hk in
theorem gatherUnits (read : ReadsUnits) :
    ∃ A : ∀ b a, Physical.ActiveEnd (y b).D a,
      (∀ b a, Tape.Implements (y b).D (y b).covers (y b).main (i b) (j b) (k b) a (A b a)) ∧
      ActiveTables Γ (y := y) A := by
  let n := fun b => (y b).D.activeRows.length
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have ha := activeAddress (Γ := Γ.bindFin n) (fun z => y z.1) Sigma.snd (Num.finIndex Γ n)
  have t := read _ (h.pull _ inc) (fun z => i z.1) (hi.liftFin n)
    (fun z => (y z.1).D.activeRows.get z.2) ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩
    (fun z => j z.1) (fun z => k z.1) (hj inc _ ha) (hk inc _ ha)
  choose A eq using fun b => assembleListed (F := Physical.ActiveEnd (y b).D)
    (y b).D.activeRows (y b).D.activeRows_spec.nodup (y b).D.activeRows_spec.full
    (fun r => t.choose ⟨b,r⟩)
  refine ⟨A,?_,?_⟩
  · intro b a
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp ((y b).D.activeRows_spec.full a)
    rw [eq]
    exact t.choose_spec.1 ⟨b,r⟩
  unfold ActiveTables
  apply Word.congr t.choose_spec.2
  intro z
  dsimp only
  rw [eq z.1 z.2]

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
