module

public import Isomorphism.LogSquared.FrameRAM.CascadeYield

@[expose] public section

/-! # Batched requests tracked in the original enumeration order -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

open GI.RAM.Auxiliary.SingleExponential.Double
variable {n : α → ℕ} {f : α → Policy} {r : α → Root} {b : α → Sheet}
    {a : (Σ i, Fin (n i)) → Node}

abbrev batch (n : α → ℕ) (w : (Σ i, Fin (n i)) → Bits) :=
  fun i => series fun j => w ⟨i,j⟩

theorem flatten {ι : Type} (f : Policy) (t : ι → List Ticket) (l : List ι) :
    l.flatMap (fun x => dialogue f (t x)) = dialogue f (l.flatMap t) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ih]
    exact List.map_append.symm

theorem batchAsk (hn : Num Γ n)
    (u : Issued (Γ.bindFin n) (r ∘ Sigma.fst) (b ∘ Sigma.fst) a (f ∘ Sigma.fst)) :
    ∃ (l : α → List Ticket) (z : ∀ i, Stack.Reply (a i).solutions),
      Stage Γ (fun i => dialogue (f i) (l i)) (batch n (fun i => (a i).output (z i).answer)) ∧
        ∀ i, Bill (r i) (b i) (l i) (List.ofFn fun j => (a ⟨i,j⟩).v.d) := by
  obtain ⟨s,z,h,g⟩ := u
  let t := fun i (j : Fin (n i)) => s ⟨i,j⟩
  exact ⟨fun i => (List.finRange (n i)).flatMap (t i),z,
    weaken (vector hn h) (fun i => flatten (f i) (t i) _) (fun _ => rfl),
    fun i => Bill.indexed (fun j => g ⟨i,j⟩)⟩
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
