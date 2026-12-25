module

public import Isomorphism.LogSquared.FrameRAM.CascadeStep

@[expose] public section

/-! # Charging issued requests against the certified visit list -/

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

abbrev fee (b : Sheet) (n : ℕ) := (b.node.v.P.without b.B).reserve n 0

def Bill (r : Root) (b : Sheet) (l : List Ticket) (ds : List ℕ) : Prop :=
  (∀ d ∈ ds, d ≤ b.node.v.d) →
    (∀ t ∈ l, Valid r t) ∧ debit l ≤ (ds.map (fee b)).sum

namespace Bill
variable {r : Root} {b : Sheet} {s t : List Ticket} {ds es : List ℕ}

theorem empty : Bill r b [] ds :=
  fun _ => ⟨fun _ h => (List.not_mem_nil h).elim,Nat.zero_le _⟩

theorem append (h : Bill r b s ds) (k : Bill r b t es) : Bill r b (s ++ t) (ds ++ es) := by
  intro z
  obtain ⟨a,c⟩ := h (fun d hd => z d (List.mem_append_left _ hd))
  obtain ⟨w,y⟩ := k (fun d hd => z d (List.mem_append_right _ hd))
  refine ⟨fun t ht => (List.mem_append.mp ht).elim (a t) (w t),?_⟩
  simp only [debit,List.map_append,List.sum_append]
  exact Nat.add_le_add c y

theorem collect {ι : Type} (l : List ι) {p : ι → List Ticket} {q : ι → List ℕ}
    (h : ∀ x, Bill r b (p x) (q x)) : Bill r b (l.flatMap p) (l.flatMap q) := by
  induction l with
  | nil => exact empty
  | cons x l ih => exact (h x).append ih

theorem indexed {n : ℕ} {p : Fin n → List Ticket} {q : Fin n → ℕ}
    (h : ∀ x, Bill r b (p x) [q x]) :
    Bill r b ((List.finRange n).flatMap p) (List.ofFn q) := by
  have u := collect (List.finRange n) h
  have eql (l : List (Fin n)) : (l.flatMap fun x => [q x]) = l.map q := by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.flatMap_cons,ih,List.map_cons,List.singleton_append]
  rw [List.ofFn_eq_map]
  rwa [eql] at u
end Bill
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
