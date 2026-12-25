module

public import Isomorphism.LogSquared.CoordinateRAM.RowLarge
public import GIReduce.LogSquared.Coordinates.AtomGate

@[expose] public section

/-! # Only fixed large positions need the local observation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule


open GI.RAM.First.Quartic.Inflation.Affine GI.RAM.First.Quartic.LabelScheme

def ReadsObservation : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ r : ∀ i, Index (y i), Num Γ (fun i => (r i).val) →
    ∀ g : ∀ i, stabilizerAt (y i) (r i), Scan.Table Γ (fun i => rowAct (y i) (r i) (g i)) →
    ∀ a : ∀ i, (y i).D.activeSlots, Spectral.At Γ (fun i => (y i).D.activeRows) a →
    ∀ hc : ∀ i, compress (y i).D (a i), ∀ hf : ∀ i, (y i).D.activePerm (g i).val (a i) = a i,
    Num Γ (fun i => bit ((Native.original (y i).D (y i).covers (y i).main
      (atRow (y i) (r i))).passesAt (g i) (a i) (hc i) (hf i)))

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (g : ∀ i, stabilizerAt (y i) (r i)) (hg : Scan.Table Γ (fun i => rowAct (y i) (r i) (g i)))
    (a : ∀ i, (y i).D.activeSlots) (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)

include h hg ha

theorem fixesSlot :
    Num Γ (fun i => bit ((y i).D.activePerm (g i).val (a i) = a i)) := by
  obtain ⟨k,hk,ek⟩ := (layers h).activePerm a ha (fun i => (g i).val) hg
  obtain ⟨l,hl,el⟩ := ha
  apply (bit_eq_num hk hl).congr
  intro i
  apply congrArg bit
  apply propext
  rw [← Fin.ext_iff,← (y i).D.activeRows_spec.nodup.get_inj_iff,ek,el]

include hr

abbrev rankedRow (b : α) := Native.original (y b).D (y b).covers (y b).main (atRow (y b) (r b))

theorem atLarge (read : ReadsObservation) (big : ∀ i, (rankedRow r i).large (a i)) :
    Num Γ (fun i => bit ((rankedRow r i).requiresAt (g i) (a i))) := by
  let L := fun i => (y i).D.activePerm (g i).val (a i) = a i
  apply ChiefScan.Layers.Axes.branch (P := L) (fixesSlot h r g hg a ha)
  · let e := @Subtype.val α L
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    have t := read _ (h.pull e inc) (fun z => r (e z)) (hr.weaken inc)
      (fun z => g (e z)) (Word.reindex hg e) (fun z => a (e z)) (ha.weaken inc)
      (fun z => (big (e z)).choose) (fun z => z.property)
    apply t.congr
    intro z
    exact congrArg bit (propext ((rankedRow r (e z)).fixed_required (g (e z)) (a (e z))
      (big (e z)) z.property).symm)
  apply (Num.const _ 0).congr
  intro z
  symm
  apply bit_false
  exact fun f => z.property (f (big z.val)).choose

theorem requiresFlag (read : ReadsObservation) :
    Num Γ (fun i => bit ((rankedRow r i).requiresAt (g i) (a i))) := by
  let L := fun i => (rankedRow r i).large (a i)
  apply ChiefScan.Layers.Axes.branch (P := L) (largeAt h r hr a ha)
  · let e := @Subtype.val α L
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact atLarge (h.pull e inc) (fun z => r (e z)) (hr.weaken inc) (fun z => g (e z))
      (Word.reindex hg e) (fun z => a (e z)) (ha.weaken inc) read (fun z => z.property)
  apply (Num.const _ 1).congr
  intro z
  symm
  apply bit_true
  exact fun hz => (z.property hz).elim

omit h hg ha hr in
theorem atomsFromObservations (read : ReadsObservation) : ReadsAtoms := by
  intro α Γ y h _ r hr g hg
  let n := fun i => (y i).D.activeRows.length
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let p := fun i => (rankedRow r i).requiresAt (g i)
  have each := requiresFlag (h.pull _ inc) (fun z => r z.1) (hr.liftFin n)
    (fun z => g z.1) (Word.liftFin hg n) (fun z => (y z.1).D.activeRows.get z.2)
    ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩ read
  apply (bit_forall (q := fun i k => p i ((y i).D.activeRows.get k))
    (layers h).activeLength each).congr
  intro i
  exact congrArg bit (propext ((listed_all (y i).D.activeRows_spec (p i)).trans
    ((rankedRow r i).atom_tests (g i)).symm))

omit h hg ha hr in
theorem render_observed (read : ReadsObservation) (branch : ReadsBranch) : Renders :=
  render_restricted (atomsFromObservations read) branch

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
