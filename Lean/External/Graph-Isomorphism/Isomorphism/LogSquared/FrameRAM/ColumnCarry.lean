module

public import Isomorphism.LogSquared.FrameRAM.ColumnEnds

@[expose] public section

/-! # Read all transported target rows in the source band -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open Blocks Blocks.Motion Blocks.Sections
namespace Bands
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}

theorem Visible.carried (h : Visible Γ d) (g : ∀ i, G i)
    (ht : Word Γ (fun i => (d i).targetWord))
    (act : ∀ m : α → ℕ, Action (Γ.bindFin m) (fun z => d z.1) (fun z => (g z.1)⁻¹)) :
    Word Γ (fun i => matrix (d i).basis ((d i).carried (g i))) := by
  let m := fun i => (d i).lastRows.length
  have w := (h.embed.source.liftFin m).get (l := fun z => (d z.1).lastRows)
    (ht.liftFin m) Sigma.snd (Num.finIndex Γ m)
  exact Elimination.map_rows (p := p) (V := fun i => Motion.band (M i))
    (cs := fun i => (axes (d i).basis).tests) (l := fun i => (d i).lastRows)
    (fun i => (bandAction (M i)).act (g i)⁻¹)
    (Elimination.count ht) (act m _ w)

end Bands

end GI.LogSquared.FrameRAM
end
