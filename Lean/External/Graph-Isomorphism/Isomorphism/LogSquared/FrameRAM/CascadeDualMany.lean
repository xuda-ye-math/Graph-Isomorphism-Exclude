module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualPaid
public import Isomorphism.LogSquared.FrameRAM.CascadeList

@[expose] public section

/-! # Finite batches of paid calls with dependent return types -/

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

open DualAxis FrameTree FrameTree.Levels
namespace Dual
open GI.RAM.Auxiliary.SingleExponential.Double

theorem StrictBill.collect {I : Type} (l : List I) {c : Control} {w : ℕ}
    {t : I → List Ticket} {m : I → ℕ}
    (h : ∀ i, StrictBill c w (m i) (t i)) :
    StrictBill c w (l.map m).sum (l.flatMap t) := by
  induction l with
  | nil => exact StrictBill.empty
  | cons x l ih => exact (h x).append ih

universe u
variable {c : α → Control} {w : α → ℕ} {f : α → Policy} {n : α → ℕ}
    {Y : (Σ i, Fin (n i)) → Type u} {put : ∀ i, Y i → Bits}
    {m : (Σ i, Fin (n i)) → ℕ}

theorem Paid.many (hn : Num Γ n)
    (u : Paid (Γ.bindFin n) (c ∘ Sigma.fst) (w ∘ Sigma.fst) (f ∘ Sigma.fst) m put) :
    Paid Γ c w f (fun i => ((List.finRange (n i)).map (fun j => m ⟨i,j⟩)).sum)
      (Y := fun i => ∀ j : Fin (n i), Y ⟨i,j⟩)
      (fun i y => series fun j => put ⟨i,j⟩ (y j)) := by
  obtain ⟨s,z,h,g⟩ := u
  let t := fun i (j : Fin (n i)) => s ⟨i,j⟩
  exact ⟨fun i => (List.finRange (n i)).flatMap (t i),fun i j => z ⟨i,j⟩,
    weaken (vector hn h) (fun i => flatten (f i) (t i) _) (fun _ => rfl),
    fun i => StrictBill.collect _ (fun j => g ⟨i,j⟩)⟩
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
