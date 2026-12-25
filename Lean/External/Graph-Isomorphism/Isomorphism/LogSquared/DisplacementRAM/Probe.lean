module

public import Isomorphism.LogSquared.DisplacementRAM.Transversal

@[expose] public section

/-! # Testing every ordered translate of the representative -/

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


open GI.LogSquared.Affine (Marker select)
open GI.RAM.First.Affine.Chart.Seed (stages)
open GI.Vector.Affine.Job (Seed)

namespace Data


variable {u : α → Source} (h : Data Γ u) (main : GI.CFSG)
include h


variable (a : ∀ i, ((u i).orbit main).Index) (ha : Num Γ (fun i => (a i).val))
include ha


variable (b : ∀ i, ((u i).orbit main).Index) (hb : Num Γ (fun i => (b i).val))
include hb

variable (l : ∀ i, List (u i).N.G) (g : ∀ i, (u i).N.G)
    (hl : PermList Γ (fun i => (l i).map (u i).act))
    (hg : Scan.Table Γ (fun i => (u i).act (g i)))
include hl hg

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

theorem test :
    Num (Γ.bindFin fun i => (l i).length) (fun z => bit
      (decide (((u z.1).rows main).action.act (a z.1) ((l z.1).get z.2 * g z.1) = b z.1) = true)) := by
  let k := fun i => (l i).length
  have ht := h.pull (Δ := Γ.bindFin k) Sigma.fst some (fun _ _ => rfl)
  have hv : Scan.Table (Γ.bindFin k) (fun z => (u z.1).act ((l z.1).get z.2 * g z.1)) := by
    apply Word.congr ((Atom.Probe.entries (l := l) (f := fun i => (u i).act)
      hl h.seed.degree).mul (hg.liftFin k) (h.seed.degree.liftFin k))
    intro z
    simp only [map_mul]
  apply (bit_eq_num (ht.moved main (fun z => a z.1) (ha.liftFin k)
    (fun z => (l z.1).get z.2 * g z.1) hv) (hb.liftFin k)).congr
  intro z
  rw [decide_eq_true_eq]
  exact congrArg bit (propext Fin.val_inj)

end Data

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
