module

public import Isomorphism.LogSquared.FrameRAM.MovesSpace

@[expose] public section

/-! # Detect an invariant cut or certify simplicity, including dimension zero -/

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
variable {p : ℕ} [Fact p.Prime] (a : Moves p)

theorem dimension_zero (e : a.n = 0) : Subsingleton a.V := by
  have h : finrank (ZMod p) a.V = 0 :=
    (finrank_eq_card_basis a.b).trans ((Fintype.card_fin _).trans e)
  exact Module.finrank_zero_iff.mp h

theorem no_cut (e : a.cut = []) : a.action.Simple := by
  rcases Nat.eq_zero_or_pos a.n with hn|hn
  · let _ := a.dimension_zero hn
    intro U _
    exact Or.inl (Subsingleton.elim _ _)
  rcases a.dichotomy hn with h|h
  · exact h.2
  exact (h.2.1 (by simp [block,e,rowSpan])).elim

theorem cut_strict (e : a.cut ≠ []) :
    a.Keeps a.block ∧ a.block ≠ ⊥ ∧ a.block ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos a.n with hn|hn
  · exact (e (by simp [cut,a.dimension,hn])).elim
  rcases a.dichotomy hn with h|h
  · exact (e h.1).elim
  exact ⟨a.keeps h.1,h.2⟩

theorem stop (e : a.cut = []) (W : Submodule (ZMod p) a.V) (k : a.Keeps W) :
    W = ⊥ ∨ W = ⊤ :=
  a.no_cut e W (fun g => (a.stable k g).le)
end Moves

end Node

end GI.LogSquared.FrameRAM
end
