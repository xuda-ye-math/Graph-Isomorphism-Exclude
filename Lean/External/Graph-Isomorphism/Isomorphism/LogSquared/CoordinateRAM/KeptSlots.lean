module

public import Isomorphism.LogSquared.CoordinateRAM.Permission

@[expose] public section

/-! # Check only the retained uncompressed positions, at their orbit representatives -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

open GI.RAM.First.Quartic.Inflation.Affine GI.RAM.First.Quartic.LabelScheme

variable (g : ∀ b, (y b).N.G) (hg : Scan.Table Γ (fun b => (y b).act (g b)))
    (a : ∀ b, (y b).D.activeSlots) (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)

include h hg ha

theorem plainGate (plain : ∀ b, ¬compress (y b).D (a b)) :
    Num Γ (fun b => bit (Physical.keptTest (y b).D (g b) (a b))) := by
  let r := fun b => Physical.first (y b).D (a b)
  have hr := (orbitData (layers h) a ha).1
  have hplain := fun b => Physical.firstPlain (y b).D (a b) (plain b)
  have chosen := extraFlag (layers h) r hr (fun b => (y b).main) h.scale hplain
  have ok := permittedWord (layers h) r hr (fun b => (y b).main) h.scale hplain
    (fun b => Physical.stepAt (y b).D (g b) (a b)) (loopTable h g hg a ha)
  apply (bit_not (bit_and (bit_not chosen) (bit_not ok))).congr
  intro b
  apply congrArg bit
  apply propext
  unfold Physical.keptTest
  rw [imp_iff_right (plain b),not_and,not_not]

theorem keptSlot :
    Num Γ (fun b => bit (Physical.keptTest (y b).D (g b) (a b))) := by
  let L := fun b => compress (y b).D (a b)
  apply ChiefScan.Layers.Axes.branch (P := L) (compression (layers h) a ha)
  · apply (Num.const _ 1).congr
    intro z
    exact (bit_true (show Physical.keptTest _ _ _ from fun h => (h z.property).elim)).symm
  let e := @Subtype.val α (fun b => ¬L b)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  exact plainGate (h.pull e inc) (fun b => g (e b)) (Word.reindex hg e)
    (fun b => a (e b)) (ha.weaken inc) (fun z => z.property)

omit ha in
theorem allKept :
    Num Γ (fun b => bit (∀ i, Physical.keptTest (y b).D (g b) i)) := by
  let n := fun b => (y b).D.activeRows.length
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let p := fun b => Physical.keptTest (y b).D (g b)
  have each := keptSlot (h.pull _ inc) (fun z => g z.1) (Word.liftFin hg n)
    (fun z => (y z.1).D.activeRows.get z.2) ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩
  apply (bit_forall (q := fun b k => p b ((y b).D.activeRows.get k))
    (layers h).activeLength each).congr
  exact fun b => congrArg bit (propext (listed_all (y b).D.activeRows_spec (p b)))

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
