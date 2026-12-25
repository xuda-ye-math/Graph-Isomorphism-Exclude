module

public import Isomorphism.LogSquared.FrameRAM.Certified
public import GITheory.Auxiliary.SingleExponential.Projection.Coefficients
public import Isomorphism.SingleExponential.Auxiliary.Basis.Ring

@[expose] public section

/-! # Construct the endomorphism of an arbitrary coefficient in prime coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.Auxiliary.SingleExponential
attribute [local instance] coeffAlg coeffTower oppTower

open GI.RAM.Auxiliary.SingleExponential.BasisRAM

abbrev native (v : Node) := ExtensionRows.tower v.B.field v.B.space
abbrev coeffMap (v : Node) := GI.Auxiliary.SingleExponential.Model.coeff v.Z v.C v.V

namespace Data
variable (h : Data Γ a)
include h

theorem source : Shown Γ (fun i => (a i).scalarBasis) :=
  ⟨h.field.prime,h.m.mul h.field.size⟩

theorem target : Shown Γ (fun i => (a i).native) :=
  ⟨h.field.prime,h.n.mul h.field.size⟩

theorem actValue (u : ∀ i, (a i).C) (x : ∀ i, (a i).V)
    (hu : Word Γ (fun i => vector (a i).scalarBasis (u i)))
    (hx : Word Γ (fun i => (a i).put (x i))) :
    Word Γ (fun i => (a i).put (MulOpposite.op (u i) • x i)) := by
  have f : BasisRAM.Map Γ (fun i => (a i).scalarBasis) (fun i => (a i).native)
      (fun i => cyclicMap (a i).Z (a i).C (x i)) :=
    ⟨h.source,h.target,h.primeOrbit x hx⟩
  exact f.apply u hu

theorem operatorWord (u : ∀ i, (a i).C)
    (hu : Word Γ (fun i => vector (a i).scalarBasis (u i))) :
    Word Γ (fun i => vector (rowEndBasis (a i).native) ((a i).coeffMap (u i))) := by
  let n := fun i => (a i).B.n * (a i).B.e
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply h.target.pack
  apply h.target.collect (fun i => (a i).native)
    (fun i => ((a i).coeffMap (u i)).unop)
  exact (h.pull inc).actValue (fun z => u z.1) (fun z => (a z.1).native z.2)
    (hu.liftFin n) ((h.target.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

end Data

end Node

end GI.LogSquared.FrameRAM
end
