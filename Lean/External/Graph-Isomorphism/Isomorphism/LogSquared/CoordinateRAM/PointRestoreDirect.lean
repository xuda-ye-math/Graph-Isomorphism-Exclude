module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreMoved

@[expose] public section

/-! # Solve a reached trial using only its kernel and subgroup lists -/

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

theorem solveTrial
    (hl : Correction.Lists (fun i => (d i).layout) (fun i => (s i).main) z Γ)
    (hs : PermList Γ (fun i => (selected (x i) (d i).layout (s i).main (z i)).generators.map
      (perm z i))) :
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Finite (u i).F := fun i => (s i).finite
  let _ : ∀ i, DecidableEq (u i).F := fun i => (s i).decidable
  Word Γ (fun i => Solvable.reply (x i).stabilizerAction
    (((x i).installedPlan (u i).model (d i).layout (s i).main (s i).basis
      (u i).left (u i).right (s i).covers (s i).polar (s i).field).correction (t i) (z i))) := by
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  let _ : ∀ i, IsScalarTower (ZMod (x i).p) (u i).F (u i).V :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let _ : ∀ i, Finite (u i).F := fun i => (s i).finite
  let _ : ∀ i, DecidableEq (u i).F := fun i => (s i).decidable
  have target : Moved z (fun i => (u i).model) (fun i => (s i).basis) (fun i => (u i).right)
      t (fun i => (s i).field) Γ := targetReader s t z a f v hm ht hz
  have act : BothActions (fun i => (u i).model) (fun i => (s i).basis)
      (fun i => (s i).field) Γ := actionReaders s a f
  unfold Seeds at v
  unfold Arithmetic at f
  have source : ValueAccess (fun i => (s i).field) (fun i => (s i).basis)
      Γ (fun i => (u i).left) := viaTower (fun i => (s i).basis) f.2 (fun i => (u i).left) v.1
  exact orderedAnswers (fun i => (d i).layout) (fun i => (s i).main) z
    (fun i => (u i).model) (fun i => (s i).basis) (fun i => (u i).left)
    (fun i => (u i).right) t (fun i => (s i).covers) (fun i => (s i).polar)
    (fun i => (s i).field) f.2 f.1 hm hz hl hs act source target

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
