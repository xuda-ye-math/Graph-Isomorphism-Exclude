module

public import Isomorphism.LogSquared.FrameRAM.MovesData

@[expose] public section

/-! # Run the single-exponential selector with a constant label stream -/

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

theorem Read.pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Read Δ (fun i => a (e i)) :=
  ⟨h.base.weaken inc,h.size.weaken inc,h.written.weaken inc⟩

theorem Read.input :
    Affine.Data Γ (fun i => (1 : (a i).frame.G →* Perm 0)) (fun i => (a i).empty) := by
  have k := h.size.congr fun i => (a i).count.symm
  have z := Elimination.zero_row _ h.base.width
  let s := fun i => (a i).frame.gens
  refine ⟨h.base.prime,Num.const _ 0,h.base.width,?_,h.base.basis,?_,?_,z⟩
  · exact Affine.collect (Codec.permutation 0) s (fun _ _ => 1) k
      (Word.const _ ((Codec.permutation 0).put 1))
  · exact Elimination.map_rows (p := p) (V := fun i => (a i).V)
      (cs := fun i => (BasisRAM.axes (a i).b).tests) (l := s)
      (fun _ _ => 0) k (z.liftFin _)
  exact h.written.congr fun i => (a i).matrices_eq.symm

theorem Read.selector (hn : ∀ i, 0 < (a i).frame.dimension) :
    Word Γ (fun i => Affine.decision (a i).frame ((a i).frame.select (hn i))) :=
  h.input.select Nonunit.twisted hn
end Moves

end Node

end GI.LogSquared.FrameRAM
end
