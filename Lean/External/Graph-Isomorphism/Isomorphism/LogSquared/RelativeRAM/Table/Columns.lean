module

public import Isomorphism.First.Caller.Align.Exact
public import Isomorphism.LogSquared.RelativeRAM.Table.Solve
public import Isomorphism.LogSquared.LocalRAM.TableAction

@[expose] public section

/-! # The old partition and the new generators have distinct roles -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun
open TablesRun (action_on strip_header)

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.Graph.FirstPlans.Frame.Layers (rowInput legend parentData header packet rows_eq parent_header)
variable {α : Type} {Γ : Formula.Context α} {x : α → Atlas} {z : ∀ i, (x i).Task}
    {b : ∀ i, (x i).Board (z i)}

variable {main : GI.CFSG} {r : Rates}
open GI.Graph.FirstPlans.Frame.Layers (columns alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.ShortRead

theorem packet_columns {G : α → Type} [∀ i, Group (G i)] {d s k : α → ℕ}
    (R : ∀ i, Numbered (d i) (s i) (G i)) (ρ : ∀ i, RightAction (G i) (Fin (k i)))
    (c : ∀ i, Cells (G i) (k i))
    (hs : Num Γ s) (hk : Num Γ k) (cols : Scan.Batch Γ (fun i => columns (R i) (ρ i)))
    (grid : Word Γ (fun i => Focus.grid (R i) (c i))) :
    Word Γ (fun i => (Graph.FirstPlans.Frame.Layers.packet (R i) (ρ i) (c i)).encode) :=
  hs.put.append (hk.put.append (Word.append cols grid))

variable (u : ContextData Γ x z) (w : Word Γ (fun i => (b i).word))
    (h : ∀ i, 2 ≤ (b i).n)
include u w

theorem rebase :
    Word Γ (fun i => (Graph.FirstPlans.Frame.Layers.packet (x i).self.D.base
      (b i).action (b i).cell).encode) := by
  let a := u.source.arena
  let q := fun i => (b i).table
  have hn := Atlas.Board.rows (b := b) w
  have col := action_on (fun i => (x i).E.base) (fun i => (b i).action)
    (fun i => (x i).self.D.base.gens) a.degree hn
    (Restrict.columns_word (t := q) w) a.gens
  exact packet_columns (fun i => (x i).self.D.base) (fun i => (b i).action)
    (fun i => (b i).cell) a.degree hn col (Restrict.matrix_word (t := q) w)

include h in
theorem parent_columns :
    Scan.Batch Γ (fun i => columns (x i).self.D.base ((b i).upper (h i))) := by
  have hn := Atlas.Board.count (b := b) w h
  have a := u.source.arena
  exact action_on (fun i => (x i).E.base) (fun i => (b i).upper (h i))
    (fun i => (x i).self.D.base.gens) a.degree hn
    (strip_header (p := fun i => columns (x i).E.base ((b i).upper (h i)))
      a.degree hn (Atlas.Board.induced (b := b) w h)) a.gens

end GI.LogSquared.Wide.Wire.RelativeRun
end
