module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRowsPiece

@[expose] public section

/-! # Coordinate encoding and detection by a single nonzero vector -/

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
open Blocks.Sections GI.RAM.Auxiliary.SingleExponential.BasisRAM
open scoped GI.LogSquared.Positions.Mixed.Stack
open Double.Base
namespace Rows
variable {w : Route} {s : Source w} {d : Equation s} (r : Rows d)
attribute [local instance] Equation.finite Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower

theorem stored (x : (Fin r.count → ZMod w.p) →ₗ[ZMod w.p] d.V) :
    vector r.frame x = r.piece.node.put x :=
  (BasisRAM.singleton_vector r.frame x).symm.trans
    (Stacks.tower_eq (Double.Base.prime w.p) r.frame x)

theorem detects (hn : d.n ≠ 0) : Function.Injective r.piece.node.coeffMap := by
  intro x y h
  change End (ZMod w.p) (Fin r.count → ZMod w.p) at x y
  let j : Fin d.n := ⟨0,Nat.pos_of_ne_zero hn⟩
  apply LinearMap.ext
  intro v
  funext i
  let A : (Fin r.count → ZMod w.p) →ₗ[ZMod w.p] d.V :=
    (LinearMap.proj i).smulRight (d.b j)
  have e : A.comp x = A.comp y := DFunLike.congr_fun (congrArg MulOpposite.unop h) A
  have a : x v i • d.b j = y v i • d.b j := DFunLike.congr_fun e v
  simpa using congrArg (fun z => d.b.repr z j) a

theorem vacant (hn : d.n = 0) : r.hit = Set.univ := by
  have : Subsingleton d.V := by
    apply (finrank_zero_iff (R := ZMod w.p)).mp
    rw [finrank_eq_card_basis d.b,Fintype.card_fin,hn]
  exact Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
