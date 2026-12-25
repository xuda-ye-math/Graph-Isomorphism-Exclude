module

public import Isomorphism.LogSquared.PerfectRAM.Element
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Address

@[expose] public section

/-! # Locating a marked image in a numbered roster -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.RAM.First.Quartic.Inflation.Affine.Height
variable (v : α → Atom.View) {n : α → ℕ} (e : ∀ i, (v i).G ≃ Fin (n i))

theorem index (x : ∀ i, (v i).G) (hn : Num Γ n)
    (size : Num Γ (fun i => (v i).n))
    (ls : Shown Γ v (fun i => List.ofFn (e i).symm))
    (hx : Scan.Table Γ (fun i => (v i).act (x i))) :
    Num Γ (fun i => (e i (x i)).val) := by
  let l := fun i => List.ofFn (e i).symm
  let k := fun i : Σ i, Fin (n i) => i.2.cast
    (show n i.1 = (l i.1).length from List.length_ofFn.symm)
  have tab := Atom.Probe.get (Γ := Γ.bindFin n) (l := fun i => l i.1) (f := fun i => (v i.1).act)
    (i := k) (Word.liftFin ls n) (size.liftFin n) (Num.finIndex Γ n)
  apply Rows.RowMarks.locate hn
  apply (Profile.equal (Γ := Γ.bindFin n) (v := fun i => v i.1) (x := fun i => (l i.1).get (k i))
    (y := fun i => x i.1) (size.liftFin n) tab (hx.liftFin n)).congr
  intro i
  apply congrArg bit
  apply propext
  simp only [l,k,List.get_eq_getElem,List.getElem_ofFn,Equiv.symm_apply_eq]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
