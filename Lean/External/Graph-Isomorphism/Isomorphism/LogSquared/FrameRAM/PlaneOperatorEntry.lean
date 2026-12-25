module

public import Isomorphism.LogSquared.FrameRAM.PlaneOperators
public import Isomorphism.LogSquared.FrameRAM.StackTransform

@[expose] public section

/-! # Evaluate a basis endomorphism without enumerating field elements -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Positions GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.ShortRead
namespace Plane
open Summand.Assembly.Primary.Operators
open GI.FiniteAlgebra.Dispatch
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}
variable (h : Read Γ d)
include h

theorem Read.opShown : Shown Γ (fun i => (d i).opRows) :=
  ⟨h.base.prime,(h.chart.size.mul h.chart.size).mul h.scalars.field.size⟩

theorem Read.opEntry (t : ∀ i, Fin ((d i).width*(d i).width*(d i).e))
    (ht : Num Γ (fun i => (t i).val)) (x : ∀ i, (d i).V)
    (hx : Word Γ (fun i => (d i).put (x i))) :
    Word Γ (fun i => (d i).put ((d i).opRows (t i) (x i))) := by
  have inc : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  let a := fun i => (finProdFinEquiv.symm (t i)).1
  let b := fun i => (finProdFinEquiv.symm (t i)).2
  let j := fun i => (finProdFinEquiv.symm (a i)).1
  let k := fun i => (finProdFinEquiv.symm (a i)).2
  obtain ⟨ha,hb⟩ := TowerReduction.splitIndex h.scalars.field.size t ht
  obtain ⟨hj,hk⟩ := TowerReduction.splitIndex h.chart.size a ha
  have c := h.coord (v := x) hx (j := k) hk
  have d' := h.scalars.act inc (fun i => (d i).basis.equivFun (x i) (k i))
    (fun i => (d i).basis (j i)) c (h.basisVector (j := j) hj)
  have m : Shown Γ (fun i => (d i).b) := ⟨h.base.prime,h.scalars.field.size⟩
  apply (h.scalars.act inc (fun i => (d i).b (b i)) _ (m.entry b hb) d').congr
  intro i
  apply congrArg (d i).put
  have eq := (d i).evalOp (a i) (b i) (x i)
  rwa [show finProdFinEquiv (a i,b i) = t i from finProdFinEquiv.apply_symm_apply _,
    eq_comm] at eq
end Plane

end Node

end GI.LogSquared.FrameRAM
end
