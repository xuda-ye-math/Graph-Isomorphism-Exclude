module

public import Isomorphism.Enumeration.Chief.Columns.Run
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Cell

@[expose] public section

/-!
# Mixed coordinates at the current coset representative

Measure the source directly and the target after applying the inverse
of the chosen representative. The target uses its genuine action.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open Mixed.EvaluationRAM ChiefScan.Layers
open scoped Classical

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

set_option maxHeartbeats 1100000

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z)
    (r : ∀ i, (z i).Row) (hr : Num Γ (fun i => (r i).val))
    (g : ∀ i, ((z i).atom (r i)).group)

include w hr

theorem Shown.dimension :
    Num Γ (fun i => ((z i).evalCell (r i) (g i)).n) := by
  obtain ⟨_,h⟩ := w.layers.jointColumns (fun i => (z i).hd) w.degree w.scale
    (fun i => (z i).main) r hr
  exact h.chart.size

theorem Shown.feed (hg : Scan.Table Γ (fun i => (z i).rowAct (r i) (g i)))
    (lifts : Lifts Γ (fun i => (z i).evalCell (r i) (g i))) :
    Feed Γ (fun i => (z i).evalCell (r i) (g i)) := by
  obtain ⟨_,h⟩ := w.layers.jointColumns (fun i => (z i).hd) w.degree w.scale
    (fun i => (z i).main) r hr
  let n := fun i => ((z i).atom (r i)).columns.size
  have hs := h.powerRow (v := fun i => (z i).y.source) w.left
  have ht := h.genuineRow (v := fun i => (z i).y.target) w.right (fun i => (g i)⁻¹)
    (Word.congr (hg.inv w.data.degree) fun i => by
      exact congrArg (Codec.permutation (z i).m).put
        (map_inv ((z i).rowAct (r i)) (g i)).symm)
  have a := h.chart.liftFin n
  exact ⟨w.data.scalarBasis (fun i => (z i).C),h.chart.size,
    a.coefficient (v := fun i => ((z i.1).evalCell (r i.1) (g i.1)).source)
      (hs.liftFin n) (r := Sigma.snd) (Num.finIndex Γ n),
    a.coefficient (v := fun i => ((z i.1).evalCell (r i.1) (g i.1)).target)
      (ht.liftFin n) (r := Sigma.snd) (Num.finIndex Γ n),lifts⟩

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

end
