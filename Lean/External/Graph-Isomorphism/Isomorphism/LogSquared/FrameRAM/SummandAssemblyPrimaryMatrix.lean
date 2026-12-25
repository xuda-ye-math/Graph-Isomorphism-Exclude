module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationSolve
public import GIReduce.Algebra.Finite.Subspace.Lift
public import Isomorphism.SingleExponential.Auxiliary.Basis.Unpack

@[expose] public section

/-! # Evaluate maps of operators from their two displayed multipliers -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Operators
abbrev basis {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (b : Basis (Fin n) (ZMod p) V) := EvaluationRAM.Rectangle.basis b b

variable {p n : α → ℕ} [∀ i, Fact (p i).Prime] {V : α → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
  {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
variable {a c : ∀ i, End (ZMod (p i)) (V i)}

theorem sandwich (u : BasisRAM.Map Γ b b a) (v : BasisRAM.Map Γ b b c) :
    BasisRAM.Map Γ (fun i => basis (b i)) (fun i => basis (b i))
      (fun i => LinearMap.mulLeftRight (ZMod (p i)) (a i,c i)) := by
  let m := fun i => n i*n i
  have h := u.source
  have e := h.linear h
  refine ⟨e,e,e.collect _ _ ?_⟩
  have f := h.liftFin m
  have t := f.linearMap f (fun z => basis (b z.1) z.2)
    ((e.liftFin m).entry Sigma.snd (Num.finIndex Γ m))
  exact (((v.liftFin m).thenMap t).thenMap (u.liftFin m)).packed

theorem diff (u : BasisRAM.Map Γ b b a) (v : BasisRAM.Map Γ b b c) :
    BasisRAM.Map Γ b b (fun i => a i - c i) := by
  have h := u.source
  exact h.linearMap h _ (Elimination.sub_row h.prime u.packed v.packed)

theorem combine (u : BasisRAM.Map Γ b b a) (v : BasisRAM.Map Γ b b c) :
    BasisRAM.Map Γ b (fun i => productBasis (b i) (b i))
      (fun i => (a i).prod (c i)) := by
  have h := u.source
  refine ⟨h,LinearizationRAM.Product.shown h h,h.collect _ _ ?_⟩
  exact LinearizationRAM.Product.pair ((u.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n))
    ((v.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n))

variable (h : BasisRAM.Shown Γ b)
include h

theorem reduce (r : ∀ i, List (V i)) (hr : Word Γ (fun i => matrix (b i) (r i))) :
    BasisRAM.Map Γ b b (fun i => reduceRows (r i) (BasisRAM.axes (b i)).tests) := by
  refine ⟨h,h,h.collect _ _ ?_⟩
  have z := Elimination.reduceRows (Γ := Γ.bindFin n) (p := fun z => p z.1) (V := fun z => V z.1)
    (fun z => (BasisRAM.axes (b z.1)).tests) (fun z => r z.1) (fun z => b z.1 z.2)
    (h.prime.liftFin n) (h.width.liftFin n) (hr.liftFin n)
    ((h.liftFin n).entry Sigma.snd (Num.finIndex Γ n))
  exact z

theorem constraintMap (r t : ∀ i, List (V i))
    (hr : Word Γ (fun i => matrix (b i) (r i))) (ht : Word Γ (fun i => matrix (b i) (t i))) :
    BasisRAM.Map Γ (fun i => basis (b i)) (fun i => basis (b i))
      (fun i => constraint (BasisRAM.axes (b i)) (r i) (t i)) :=
  sandwich (reduce h t ht) (diff (BasisRAM.Map.identity h) (reduce h r hr))
end Operators
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
