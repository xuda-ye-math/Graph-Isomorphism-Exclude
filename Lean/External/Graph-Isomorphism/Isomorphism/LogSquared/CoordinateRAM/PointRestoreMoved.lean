module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreAmbient

@[expose] public section

/-! # Shift the target by the inverse operator and then the full trial tail -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan GI.FiniteAlgebra.ExtensionRows
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq
variable {x : α → PointBoard} {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {u : ∀ i, Stored (d i)}
    {w : ∀ i, ProductWork (u i)} (s : ∀ i, Setup (w i))

open PointBoard.Correction GI.RAM.ShortRead
variable (t : ∀ i, (x i).upper) (z : ∀ i, GeneratorCoset (x i).fixedGroup)
    (a : Acts s Γ) (f : Arithmetic s Γ) (v : Seeds s Γ)
    (hm : Num Γ (fun i => (x i).points.length))
    (ht : Scan.Table Γ (fun i => (x i).faithfulAction (t i)))
    (hz : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (z i)))
include a f v hm ht hz

theorem targetReader :
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  Moved z (fun i => (u i).model) (fun i => (s i).basis) (fun i => (u i).right) t
    (fun i => (s i).field) Γ := by
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  let _ : ∀ i, IsScalarTower (ZMod (x i).p) (u i).F (u i).V :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have op := forward s a f (fun i => (t i).val) ht
  unfold Seeds at v
  unfold Arithmetic at f
  have ys := (applyBoth (fun i => (s i).basis) f.2 f.1
    (fun i => (Reached.space (u i)).move (t i).val 1) op (fun i => (u i).right) v.2).2
  unfold coded at ys
  dsimp only
  intro β Δ j inc g hg
  have r := backTable (fun i => z (j i)) (hm.weaken inc) (hz.weaken inc) g hg
  have shift := a inc (fun i => back (fun i => z (j i)) i (g i)) r
    (fun i => ((Reached.space (u (j i))).move (t (j i)).val 1).symm (u (j i)).right) (ys.weaken inc)
  intro γ Θ e nxt
  exact viaTower (fun i => (s (j i)).basis) (f.2.weaken inc)
    (fun i => destination (x (j i)) (z (j i)) (u (j i)).model (u (j i)).right (t (j i)) (g i))
    shift nxt

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
