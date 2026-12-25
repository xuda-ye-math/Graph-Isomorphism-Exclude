module

public import Isomorphism.LogSquared.FrameRAM.AdjustUnit
public import Isomorphism.LogSquared.FrameRAM.AdjustScan

@[expose] public section

/-! # Changing the two ordered column bases preserves the entire answer coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Adjust
open Blocks
variable {K G : Type} [Field K] [Group G] {c e r : ℕ}
    (q : Comparison K G c e r)
    (b : Basis (Fin r) K (columns q.source q.pivot))
    (d : Basis (Fin r) K (columns q.target q.pivot))

def rebase : Comparison K G c e r :=
  { q with correction := correction q.T q.pivot, first := b, last := d }

theorem same : (rebase q b d).request = q.request := by
  rw [Comparison.request_eq,Comparison.request_eq]
  rfl

def restore (a : Stack.Reply (rebase q b d).request) : Stack.Reply q.request :=
  ⟨a.answer,a.sound.trans (same q b d),a.short⟩

theorem action (g : G) (v : Fin c → K) :
    (Twisted.projective (rebase q b d).correction q.pivot).act g v =
      (q.T.act g (Blocks.place q.pivot v)).col (column q.T q.pivot g) :=
  apply q.T q.pivot g v

end Adjust

end GI.LogSquared.FrameRAM
end
