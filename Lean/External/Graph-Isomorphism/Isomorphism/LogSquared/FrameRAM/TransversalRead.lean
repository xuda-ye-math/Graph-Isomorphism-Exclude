module

public import Isomorphism.LogSquared.FrameRAM.GradeInput
public import Isomorphism.LogSquared.FrameRAM.TransversalTicket
public import Isomorphism.LogSquared.FrameRAM.TransversalCap

@[expose] public section

/-! # Enumerate actual quotient representatives from generators and the bounded batch mass -/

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

open GI.Service GI.LogSquared.Positions Blocks.Sections
open scoped _root_.Classical
namespace Sheet
attribute [local instance] residue_normal finiteImage

variable {b : α → Sheet} {x : ∀ i, (b i).Mark} (u : ∀ i, Numbering (x i))
    (c : ∀ i, GeneratorCoset (image (x i)))
    (hn : Num Γ (fun i => (u i).degree))
    (hc : PermList Γ (fun i => (c i).generators.map (u i).act))
    (hr : PermList Γ (fun i => (residualGens (x i)).map (u i).act))
    (hb : Num Γ (fun i => (b i).costCap))
include hn hc hr hb

theorem Numbering.readReps :
    PermList Γ (fun i => ((u i).representatives (c i)).map (fun g => (u i).act g.val)) :=
  Transversal.rows (fun i => (u i).act) (fun i => (u i).faithful) c hn hc
    (fun i => residue (x i)) (fun i => residualGens (x i)) (fun i => residual_eq (x i)) hr
    (fun i => (u i).domain.member) (fun i => (u i).domain.member_iff)
    (fun i => memberAt (u i).domain (residualGens (x i)) (Tail.group (c i)))
    (fun i => memberAt_iff _ (u i).domain _ (residual_eq (x i)) _)
    hb (fun i => transversalBound (x := x i) (c i))

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
