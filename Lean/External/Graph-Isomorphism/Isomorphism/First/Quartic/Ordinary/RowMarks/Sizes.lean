module

public import Isomorphism.SingleExponential.Ordinary.Alphabet.Visible
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Access
public import Isomorphism.First.Quartic.Ordinary.RowMarks.AlphabetSize
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Letters
public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# Reading all natural and regular alphabet lengths

The embedding controls the number of letters, including the regular
case. Slot and projection indices come from the active-position columns.
The algorithm reads the group order only for a regular alphabet.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.Inflation.Affine.Height

variable {α : Type} {Γ : Formula.Context α} {x : α → Layers.Input}
    (h : Layers.Given Γ x) (hp : ∀ i, FrameTable.Pointwise (x i).F)
    (o : First.Quartic.Inflation.Affine.Height.Operations)
    (hw : Num Γ (fun i => Timing.work (x i).d))

theorem atom_bound {d : ℕ} {j : Internal d} (F : Frame j) (a : F.Axis) :
    Nat.card (F.Atom a) ≤ GI.Enumeration.workScale d :=
  (F.atom_embeds a).card.trans (GI.Enumeration.factorial_le_work d)

section

variable {d : ℕ} {j : Internal d} (F : Frame j) (a : F.Axis)

abbrev catalogue : Catalogue where
  v := model F a
  finite := inferInstanceAs (Finite (F.Atom a))
  simple := inferInstanceAs (IsSimpleGroup (F.Atom a))
  perfect := inferInstanceAs (Group.IsPerfect (F.Atom a))
  s := F.atomGens a
  hs := F.atom_generated a
  cap := GI.Enumeration.workScale d
  bound := atom_bound F a

end

include h hp o hw

theorem catalogue_data (a : ∀ i, (x i).F.Axis)
    (hk : Num Γ (fun i => (a i).1.val)) (ht : Num Γ (fun i => (a i).2.val)) :
    Catalogue.Display Γ (fun i => catalogue (x i).F (a i)) := by
  obtain ⟨hn,hl⟩ := target_data h hp o a hk ht
  exact Catalogue.display (fun i => (x i).d) hw hn hl
    (fun i => (x i).F.atom_embeds (a i)) (fun _ => rfl)

theorem alphabet (a : ∀ i, (x i).F.Axis)
    (hk : Num Γ (fun i => (a i).1.val)) (ht : Num Γ (fun i => (a i).2.val)) :
    Num Γ (fun i => ((x i).F.alphabet (a i)).points.length) :=
  (catalogue_data h hp o hw a hk ht).size

theorem sizes (b : Bool) : Sizes Γ (fun i => (x i).F) b := by
  let n := fun i => (x i).F.positionCount b
  have h' := lift_given h n
  have hp' := fun z : Σ i, Fin (n i) => hp z.1
  have e := axes h' hp' o b
  have k := Num.finIndex Γ n
  exact ⟨count h hp o b,
    alphabet h' hp' o (hw.liftFin n)
      (fun z => (((x z.1).F.positionNumber b).symm z.2).val)
      (e.slot Sigma.snd k) (e.part Sigma.snd k)⟩

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
