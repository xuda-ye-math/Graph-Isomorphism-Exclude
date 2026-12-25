module

public import Isomorphism.LogSquared.FrameRAM.MovesSelect
public import Isomorphism.LogSquared.FrameRAM.MovesTest

@[expose] public section

/-! # Obtain a uniform row list, including the zero-dimensional case -/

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
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
namespace Moves
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {a : ∀ i, Moves (p i)}
variable (h : Read Γ a)
include h

theorem Read.extract (hn : ∀ i, 0 < (a i).frame.dimension) :
    Word Γ (fun i => BasisRAM.matrix (a i).b (a i).cut) := by
  have u := h.selector hn
  apply (u.iteTop (u.drop (Num.const _ 1)) (Word.const _ (Codec.nat.list.list.put []))).congr
  intro i
  rw [cut,dite_eq_left (hn i)]
  cases (a i).frame.select (hn i) <;> rfl

theorem Read.cut : Word Γ (fun i => BasisRAM.matrix (a i).b (a i).cut) := by
  apply cases_word (bit_isZero h.base.size)
  · apply (Word.const _ (Codec.nat.list.list.put [])).congr
    intro i
    rw [Moves.cut,dite_eq_right (by rw [(a i.val).dimension,i.property];exact Nat.lt_irrefl _)]
    rfl
  let e := @Subtype.val α (fun i => (a i).n ≠ 0)
  exact (h.pull (e := e) (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩).extract
    (fun i => by rw [(a (e i)).dimension];exact Nat.pos_of_ne_zero i.property)
end Moves

end Node

end GI.LogSquared.FrameRAM
end
