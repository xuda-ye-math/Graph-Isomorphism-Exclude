module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Header

@[expose] public section

/-! # Enumerating the factor sets of a fixed size -/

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
theorem selected_keys {X : α → Type} {f : ∀ i, X i → Bits} {l : ∀ i, List (X i)}
    (h : Archive.Visible Γ f l) (p : ∀ i, X i → Prop) [∀ i, DecidablePred (p i)]
    (w : Num (Γ.bindFin fun i => (l i).length)
      (fun z => bit (p z.1 ((l z.1).get z.2)))) :
    Archive.Visible Γ (fun i a => f i a.val)
      (fun i => Star.Flags.select (l i) (p i)) := by
  have a := h.filter (fun i x => decide (p i x))
    (w.congr fun _ => congrArg bit (propext decide_eq_true_iff).symm)
  apply Archive.Records.congr a
  intro i
  simp [Star.Flags.select]

variable {k j : α → ℕ}

abbrev nameCode {k j : ℕ} (a : Name k j) := (Selector.numbers k).code a.val

abbrev pairCode {k j : ℕ} (a : Name k (j+1) × Fin k) :=
  Codec.nat.put a.2.val ++ nameCode a.1

abbrev markCode {k j : ℕ} (a : Mark k j) := pairCode a.val

theorem name_list (hk : Num Γ k) (hp : Num Γ (fun i => 2^k i)) (hj : Num Γ j) :
    Archive.Visible Γ (fun _ => nameCode) (fun i => names (k i) (j i)) := by
  have a := Selector.indexed hk hp hj
  let n := fun i => (Subset.choices (List.finRange (k i)) (j i)).length
  apply selected_keys a (fun i I => I.card = j i)
  have l := Cover.Shown.card (A := fun i : Σ a, Fin (n a) => Selector.numbers (k i.1))
    (Archive.Visible.entries a)
  apply (l.iteEq (hj.liftFin n) (Num.const _ 1) (Num.const _ 0)).congr
  intro i
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
