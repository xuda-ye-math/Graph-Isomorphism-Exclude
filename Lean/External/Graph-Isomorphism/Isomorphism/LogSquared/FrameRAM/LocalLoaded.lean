module

public import Isomorphism.LogSquared.FrameRAM.LocalInheritance
public import Isomorphism.LogSquared.FrameRAM.TrailRank

@[expose] public section

/-! # Read access to the front sites and passive list of a frame -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service
variable {r W u : α → ℕ} {v : α → Node} {l : ∀ i, List (v i).v.P.I}
  {m : ∀ i, (v i).Model} {t : ∀ i, Inventory (v i).profile (r i) (W i) (u i)}

structure ListRead (Γ : Formula.Context α) (z : α → List Tables) : Prop where
  count : Num Γ (fun i => (z i).length)
  atIndex : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (z (e i)).length, Num Δ (fun i => (j i).val) →
    Seen Δ (fun i => (z (e i)).get (j i))

structure Loaded (Γ : Formula.Context α) {v : α → Node} (l : ∀ i, List (v i).v.P.I)
    (m : ∀ i, (v i).Model) (t : ∀ i, Inventory (v i).profile (r i) (W i) (u i)) : Prop where
  front : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (l (e i)).length, Num Δ (fun i => (j i).val) →
    Seen Δ (fun i => (t (e i)).front ((l (e i)).get (j i)))
  label : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (l (e i)).length, Num Δ (fun i => (j i).val) →
    ∀ g : ∀ i, (v (e i)).Universe, Scan.Table Δ (fun i => (m (e i)).perm (g i)) →
    Num Δ (fun i => Roster.rank ((t (e i)).labels ((l (e i)).get (j i)))
      ((g i).1 ((l (e i)).get (j i))))
  pool : ListRead Γ (fun i => (t i).pool)
  back : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (g : ∀ i, (v (e i)).Universe) (hg : ∀ i, (g i).2 ∈ (v (e i)).passiveImage),
    Scan.Table Δ (fun i => (m (e i)).perm (g i)) →
    Word Δ (fun i => Codec.nat.list.put ((t (e i)).code ⟨(g i).2,hg i⟩))
end Local

end Node

end GI.LogSquared.FrameRAM
end
