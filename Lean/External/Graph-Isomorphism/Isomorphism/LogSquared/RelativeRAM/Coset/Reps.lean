module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Readable

@[expose] public section

/-! # Compute the final occurrence of each quotient class and read its lift -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCosetPlay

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
theorem lastRows {X Y : α → Type} (xs : ∀ a, List (X a)) (f : ∀ a, X a → Y a)
    (hl : Num Γ (fun a => (xs a).length))
    (he : Num ((Γ.bindFin fun a => (xs a).length).bindFin fun z => (xs z.1).length)
      (fun z => bit (f z.1.1 ((xs z.1.1).get z.1.2) = f z.1.1 ((xs z.1.1).get z.2)))) :
    Num (Γ.bindFin fun a => (xs a).length)
      (fun z => bit (Last.fresh (f z.1) (xs z.1) z.2)) := by
  let n := fun a => (xs a).length
  let Δ := Γ.bindFin n
  let m := fun z : Σ a, Fin (n a) => n z.1
  have less : Num (Δ.bindFin m) (fun z => bit (z.1.2 < z.2)) := by
    apply (((Num.finIndex Γ n).liftFin m).iteLt (Num.finIndex Δ m)
      (Num.const _ 1) (Num.const _ 0)).congr
    intro z
    by_cases lt : z.1.2.val < z.2.val
    · exact (ite_eq_left lt).trans (bit_true (show z.1.2 < z.2 from lt)).symm
    · exact (ite_eq_right lt).trans (bit_false (show ¬z.1.2 < z.2 from lt)).symm
  apply (noneFin (hl.liftFin n)
    (p := fun z j => z.2 < j ∧ f z.1 ((xs z.1).get z.2) =
      f z.1 ((xs z.1).get j)) (bit_and less he)).congr
  intro z
  simp only [Last.fresh, not_and, ne_eq]

variable {d : α → Domain}
namespace Readable
variable (h : Readable Γ d)
include h

theorem reps : PermList Γ (fun i => (d i).reps.map (d i).act) := by
  let n := fun i => (d i).values.length
  let m := fun i : Σ i, Fin (n i) => n i.1
  have t := Atom.Probe.entries (l := fun i => (d i).values) (f := fun i => ⇑(d i).act) h.list h.size
  apply keep_column (l := fun i => (d i).values) (fun i => (d i).label)
    (fun i => (d i).act) h.size h.list
  apply lastRows _ (fun i => (d i).label) h.length
  exact ((h.lift n).lift m).equal (fun i => (d i.1.1).values.get i.1.2)
    (fun i => (d i.1.1).values.get i.2) (Word.liftFin t m)
    (Atom.Probe.entries (l := fun i : Σ i, Fin (n i) => (d i.1).values)
      (f := fun i => ⇑(d i.1).act) (h.list.liftFin n) (h.size.liftFin n))

theorem count : Num Γ (fun i => (d i).size) :=
  h.reps.count.congr (fun i => (List.length_map _).trans (d i).length)

theorem rep (j : ∀ i, (d i).row) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (d i).act ((d i).rep (j i))) :=
  Atom.Probe.get (l := fun i => (d i).reps) (f := fun i => ⇑(d i).act)
    h.reps h.size (i := fun i => Fin.cast (d i).length.symm (j i)) hj

end Readable

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
