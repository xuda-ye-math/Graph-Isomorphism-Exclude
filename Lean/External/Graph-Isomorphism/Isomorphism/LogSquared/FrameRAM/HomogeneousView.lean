module

public import Isomorphism.LogSquared.FrameRAM.HomogeneousCall

@[expose] public section

/-! # Charged input fields for the homogeneous child -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.Auxiliary.SingleExponential.Linearization
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections Double.Base
namespace Homogeneous

namespace Call
variable (a : Call)

structure View (Γ : Formula.Context α) (a : α → Call) : Prop where
  modulus : Num Γ (fun i => (a i).p)
  size : Num Γ (fun i => (a i).n)
  degree : Num Γ (fun i => (a i).u.degree)
  seeds : PermList Γ (fun i => (a i).u.seeds.entries.map (a i).u.act)
  first : Word Γ (fun i => vector (joined (a i).b) ((0,1) : (a i).V))
  last : Word Γ (fun i => vector (joined (a i).b) (((a i).goal,1) : (a i).V))
  motion : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (g : ∀ i, (a (e i)).G) (x : ∀ i, (a (e i)).V),
      Scan.Table Δ (fun i => (a (e i)).u.act (g i)) →
      Word Δ (fun i => vector (joined (a (e i)).b) (x i)) →
      Word Δ (fun i => vector (joined (a (e i)).b) ((a (e i)).move.act (g i) (x i)))

end Call
end Homogeneous

end GI.LogSquared.FrameRAM
end
