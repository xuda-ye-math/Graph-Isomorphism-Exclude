module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepAddress

@[expose] public section

/-! # Compute an arbitrary step coefficient from the original local table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape

def LocalCells : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    ∀ a : ∀ b, Block (y b) (i b), Spectral.At Γ (fun b => addresses (y b) (i b)) a →
    ∀ k : ∀ b, Fin (cellCount (y b) (i b) (a b)), Num Γ (fun b => (k b).val) →
    ∀ r : ∀ b, Fin (cellWidth (y b) (i b) (a b)), Num Γ (fun b => (r b).val) →
    ∀ s : ∀ b, Fin (cellWidth (y b) (i b) (a b)), Num Γ (fun b => (s b).val) →
    TensorPlay.Scalar Γ (fun b => (y b).D.scalarBasis)
      (fun b => cellAt (y b) (i b) (a b) (k b) (r b) (s b))

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (cut : PermList Γ (fun b => cutRows (y b) (i b)))
    (g : ∀ b, Tape.Element (ambientBoard (y b) (i b)))
    (x : ∀ b, (tensorGrid (y b) (i b) (g b)).X)
    (hx : SlotKnown Γ y (fun b => gridSlot (y b) (i b) (g b) (x b)))
    (p : ∀ b, Placed (y b) (i b) (gridSlot (y b) (i b) (g b) (x b)))
variable (hg : AmbientView Γ (fun b => ambientBoard (y b) (i b)) g)
local notation "w₀" => fun b => passage (y b) (i b) (g b) (x b) (p b)

include h hi cut hx hg in
theorem measuredStep (l : LocalCells)
    (r : ∀ b, Fin ((w₀) b).target.m) (hr : Num Γ (fun b => (r b).val))
    (s : ∀ b, Fin ((w₀) b).source.m) (hs : Num Γ (fun b => (s b).val)) :
    TensorPlay.Scalar Γ (fun b => (y b).D.scalarBasis)
      (fun b => ((w₀) b).target.rep.repr (((w₀) b).step (((w₀) b).source.rep (s b))) (r b)) := by
  have ha := repAddress h i hi cut g x hx p
  obtain ⟨m,hm,q⟩ := sourceIndex h i hi g x hx p hg
  choose k t u hk ht hu he using fun b =>
    stepReading (y b) (i b) (g b) (x b) (p b) (m b) (q b) (r b) (s b)
  unfold LocalCells at l
  have f := l y h i hi (fun b => repAt (y b) (i b) (g b) (x b) (p b)) ha
    k (hm.congr fun b => (hk b).symm) t (hr.congr fun b => (ht b).symm)
    u (hs.congr fun b => (hu b).symm)
  with_reducible_and_instances
    exact (congrArg (TensorPlay.Scalar Γ (fun b => (y b).D.scalarBasis)) (funext he)).mpr f

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
