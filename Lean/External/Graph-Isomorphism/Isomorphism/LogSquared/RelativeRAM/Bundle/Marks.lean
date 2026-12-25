module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Names

@[expose] public section

/-! # Selecting incidences in the prescribed product order -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeBundlePlay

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
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic
open GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.RAM.First.Affine.Chart.Letters
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.Flags
variable {k j : α → ℕ}

theorem pair_name {a : ∀ i, Name (k i) (j i+1) × Fin (k i)}
    (h : Word Γ (fun i => pairCode (a i))) : Word Γ (fun i => nameCode (a i).1) :=
  (h.afterFields (Num.const _ 1)).congr (fun _ => First.Restrict.after_one _ _)

theorem pair_slot {a : ∀ i, Name (k i) (j i+1) × Fin (k i)}
    (h : Word Γ (fun i => pairCode (a i))) : Num Γ (fun i => (a i).2.val) :=
  h.headField.congr (fun _ => field_zero _ _)

theorem pair_list (hk : Num Γ k) (hp : Num Γ (fun i => 2^k i)) (hj : Num Γ j) :
    Archive.Visible Γ (fun _ => pairCode) (fun i => names (k i) (j i+1) ×ˢ List.finRange (k i)) := by
  let a := fun i => names (k i) (j i+1)
  let l := fun i => List.finRange (k i)
  let m := fun i : Σ i, Fin (a i).length => (l i.1).length
  have b := name_list hk hp (hj.add (Num.const _ 1))
  have w : Archive.Visible Γ (fun _ => pairCode) (fun i => a i ×ˢ l i) := by
    have n : Num Γ (fun i => (l i).length) :=
      hk.congr (fun _ => List.length_finRange.symm)
    apply Archive.Visible.congr (Archive.product (f := fun _ => pairCode)
      a l (fun _ => id) b.count n ?_) (fun _ => List.map_id _)
    apply ((Num.finIndex _ m).put.append (b.entries.liftFin m)).congr
    intro i
    simp only [pairCode,id_eq,l,a,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  exact w

theorem pair_member {a : ∀ i, Name (k i) (j i+1) × Fin (k i)}
    (h : Word Γ (fun i => pairCode (a i))) :
    Num Γ (fun i => bit ((a i).2 ∈ (a i).1.val)) :=
  Selector.mem_number (n := k) (J := fun i => (a i).1.val) (pair_name h)
    (fun i => (a i).2) (pair_slot h)

theorem marked_filter (l : ∀ i, List (Name (k i) (j i+1) × Fin (k i)))
    (w : Archive.Visible Γ (fun _ => pairCode) l) :
    Archive.Visible Γ (fun _ => markCode) (fun i =>
      Star.Flags.select (l i) (fun p => p.2 ∈ p.1.val)) := by
  have t := pair_member (k := fun i => k i.1) (j := fun i => j i.1)
    (a := fun i : Σ x, Fin (l x).length => (l i.1).get i.2) w.entries
  exact selected_keys (f := fun _ => pairCode) (l := l) w (fun _ p => p.2 ∈ p.1.val) t

theorem mark_list (hk : Num Γ k) (hp : Num Γ (fun i => 2^k i)) (hj : Num Γ j) :
    Archive.Visible Γ (fun _ => markCode) (fun i => marks (k i) (j i)) :=
  marked_filter (k := k) (j := j)
    (fun i => names (k i) (j i+1) ×ˢ List.finRange (k i)) (pair_list hk hp hj)

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
