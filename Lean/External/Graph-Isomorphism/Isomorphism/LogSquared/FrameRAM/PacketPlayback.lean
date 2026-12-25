module

public import Isomorphism.LogSquared.FrameRAM.PacketRestore

@[expose] public section

/-! # Read a positive-dimensional question from its stored word -/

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
open GI.RAM.Auxiliary.SingleExponential GI.Position.Batches
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic.Aligned.Common
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Packet
open BasisRAM
open GI.RAM.Auxiliary.SingleExponential.Double
variable {a : α → Node}

namespace Read
variable (h : Read Γ a) (p : Num Γ (fun i => (a i).p))
    (m : Num Γ (fun i => (a i).degree)) (z : ∀ i, 0 < (a i).B.n)
include h p

include m z in
theorem data : Data Γ (fun i => replace (a i) (z i)) := by
  refine ⟨h.scalars p,h.native,h.coeffWidth,m,h.seeds,h.left,h.right,?_,?_⟩
  · intro β Δ e inc g x hg hx
    let y := fun i => model (a (e i)) (z (e i))
    have b : Lifts.Input.Ready Δ y := (h.ready p m z).pull _ _ inc.value
    have w : Scan.Table Δ (fun i => (y i).v.act (g i)) :=
      Word.congr hg fun i => congrArg (Codec.permutation (a (e i)).degree).put
        (DFunLike.congr_fun (Lifts.view_act (a (e i)).act (a (e i)).faithful).symm (g i))
    exact b.space.opEval (fun i => (y i).choice.matrix (g i)) (b.choice g w) x hx
  intro β Δ e inc j x hj hx
  have t : Read Δ (a ∘ e) := read (h.pack.weaken inc)
  exact t.coefficient (p.weaken inc) j hj x hx

end Read

theorem fits_native (v : Node) (h : 0 < v.v.d) : 0 < v.B.n :=
  (Nat.pos_of_mul_pos_left (by rw [dimension]; exact h : 0 < v.B.e * v.B.n))
end Packet

end Node

end GI.LogSquared.FrameRAM
end
