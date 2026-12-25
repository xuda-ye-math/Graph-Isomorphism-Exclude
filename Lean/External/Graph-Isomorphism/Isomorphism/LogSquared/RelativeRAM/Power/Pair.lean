module

public import Isomorphism.LogSquared.RelativeRAM.Power.Visit

@[expose] public section

/-! # Preparing both operands from the original alignment packet -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.RAM.First.Blocks.Greedy
namespace Selected
variable {v : α → Visit} (h : Selected Γ v)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Selected Δ (fun i => v (e i)) :=
  ⟨h.phys.pull inc,h.coord.pull inc,h.raw.weaken inc,Word.weaken h.tops inc⟩

theorem board : ScanGrid Γ (fun i => (v i).b) := by
  let y := fun i => source (v i).raw
  have w : Word Γ (fun i => (y i).wire) := h.raw
  have k := arity_num w
  refine ⟨h.coord.size,k,?_⟩
  intro β Δ e inc j l hj hl
  exact Focus.grid_cell (R := fun i => (v (e i)).x.D.base)
    (M := fun i => (v (e i)).grid.cell) (h.coord.size.weaken inc) (k.weaken inc)
    ((matrix_word w).weaken inc) j l hj hl

variable (z : ∀ i, (v i).b.Match) (hz : Scan.Table Γ (fun i => (v i).b.key (z i)))
include hz

theorem right :
    Word Γ (fun i => Pullback.coset (v i).b.action (v i).right) := by
  let y := fun i => source (v i).raw
  let c := fun i => Blocks.aligned (v i).x.D.base (v i).p (v i).a (v i).c (v i).u (z i)
  have w : Word Γ (fun i => (y i).wire) := h.raw
  have g : Scan.Table Γ (fun i => (z i).σ) :=
    Word.congr (hz.inv h.board.count) fun i => congrArg (Codec.permutation _).put (inv_inv _)
  have data : Word Γ (fun i => (c i).encode) :=
    ((leading_word w).append (Word.append g (body_word w))).congr fun i => by
      simp only [Instance.leading,List.append_assoc]
      rfl
  apply (Blocks.right_word (Blocks.readable data)).congr
  intro i
  rw [Blocks.inspect_eq]
  exact Blocks.right_eq (v i).x.D.base (v i).p (v i).a (v i).u (c i) rfl rfl

theorem ready (hm : ∀ i, z i ∈ (v i).choices) :
    Ready Γ (fun i => (v i).cross (z i) (hm i)) :=
  ⟨h.phys,h.coord,h.board.count,h.board.left z hz (fun i => (v i).tops) h.tops,h.right z hz⟩

end Selected

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
