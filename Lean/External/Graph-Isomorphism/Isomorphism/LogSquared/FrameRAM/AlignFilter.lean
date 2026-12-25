module

public import Isomorphism.LogSquared.FrameRAM.AlignInput
public import Isomorphism.LogSquared.FrameRAM.AlignRestore
public import Isomorphism.LogSquared.FrameRAM.SharedShift

@[expose] public section

/-! # Read the batch filter from one family result on a successful comparison -/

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

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical


namespace Sheet
variable {b : α → Sheet}

variable (w : ∀ i, (b i).Hit) (r : ∀ i, TestResult (w i))

abbrev code (b : Sheet) := Solvable.reply (b.node.act.comp b.group.subtype)

theorem Read.filter (h : Read Γ b) (main : CFSG)
    (hr : Word Γ (fun i => (b i).code (r i).answer)) :
    Word Γ (fun i => (b i).node.output ((r i).filtered main).answer) := by
  have v := sharedShift (fun i => (b i).node.act) (fun i => (b i).group.subtype)
    (fun i => (w i).success.tail) (fun i => (r i).answer) h.data.degree (h.parts w).2 hr
  exact h.data.packWord (fun i => (b i).B) (fun i => (r i).translated)
    (fun i => (r i).necessary) (fun i => (r i).checked main) v

variable (t : Sheet)

def run (main : CFSG) (f : ∀ z : t.Hit, TestResult z) : t.node.Filtered t.B :=
  match e : t.reply.answer with
  | none => ⟨none,by rw [t.reject e]; exact Set.empty_subset _,
      fun _ _ _ _ hx => False.elim hx,Nat.zero_le _⟩
  | some c => (f ⟨c,e⟩).filtered main

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
