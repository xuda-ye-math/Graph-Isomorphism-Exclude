module

public import Isomorphism.LogSquared.FrameRAM.MarkStage

@[expose] public section

/-! # Use a single saved matrix in every branch and count all separate intersections -/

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

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : α → Sheet}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
variable {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}

variable {w : ∀ i, (b i).Hit} {M : ∀ i, Matrix (D i) (w i)}

variable {f : ∀ i, (b i).node.Meets}

theorem Display.shared (h : Display Γ (b := b) D) (c : Cells Γ M)
    (meet : Intersections Γ (a := fun i => (b i).node) f)
    (n : α → ℕ) (hn : Num Γ n) (hi : ∀ i, (b i).K.index ≤ n i) :
    Word Γ (fun i => (b i).code ((M i).result (f i) (n i) (hi i)).answer) := by
  let v := fun i => GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead.book (roster (b := b i) (D i)) (M i).line
  let Δ := Γ.adjoin v
  have inc : Inclusion Γ Δ id := ⟨some,fun _ _ => rfl⟩
  have saved : Word Γ v := h.save c
  have use : Saved Δ M := Word.input Δ none
  have d : Display Δ (b := b) D := h.pull inc
  have resumed : Intersections Δ (a := fun i => (b i).node) f :=
    Intersections.pull (a := fun i => (b i).node) (f := f) meet inc
  exact saved.letWord (d.result (f := f) use resumed n (hn.weaken inc) hi)

open Coupling
variable {s : Sheet} {u : List s.node.v.P.I} {d : s.node.Book u} {z : s.Hit}

def Matrix.meets (m : Matrix d z) (F : ∀ p : Pair s.group, p.Reply) (n : ℕ) :=
  (z.reps n).flatMap fun g =>
    (Coupling.combine (some ⟨s.kernel,g⟩)
      ((roster (b := s) d).map fun x => m.entry x g)).requests F

theorem Matrix.count (m : Matrix d z) (F : ∀ p : Pair s.group, p.Reply)
    (n : ℕ) (hn : s.K.index ≤ n) : (m.meets F n).length ≤ n * size s d := by
  rw [Matrix.meets,List.length_flatMap]
  apply (List.sum_le_length_nsmul _ (size s d) ?_).trans
  · rw [List.length_map,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (z.cover n hn).1
  intro k hk
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hk
  exact (combine_count F _ _).trans_eq (List.length_map _)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
