module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Tile
public import GIReduce.Auxiliary.SingleExponential.Forest.Select

@[expose] public section

/-!
# Finding classes to split

The tests use the ordered list of certified top vertices. A wide
class is frozen by checking each individual child of the reference
vertex for setwise stability.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open First.Quartic.LabelScheme First.Affine.Chart.Letters TreeWire
open scoped Classical

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame Forest.history (q i)}

abbrev leaders {q : Instance} (x : Frame Forest.history q) := Forest.Order.entries q (Forest.Top x)

abbrev Failures (Γ : Context α) {q : α → Instance} (x : ∀ i, Frame Forest.history (q i))
    (p : ∀ i, Forest.Top (x i) → Prop) :=
  Archive.Visible Γ (fun i u => (board (q i)).code (Subtype.val u))
    (fun i => Forest.failures (x i) (p i))

namespace Input

variable (v : Input Γ x)
include v

theorem filter (p : ∀ i, Forest.Top (x i) → Prop)
    (t : Num (Γ.bindFin fun i => (leaders (x i)).length)
      (fun z => bit (p z.1 ((leaders (x z.1)).get z.2)))) :
    Failures Γ x p :=
  Archive.Visible.filter (Family.typed v.tops) (fun i u => decide (¬p i u))
    ((bit_not t).congr fun _ => by rw [decide_eq_true_eq])

variable (R : ∀ i, Forest.Crown (x i))

theorem widthFailures : Failures Γ x (fun i => (R i).Thin) := by
  let n := fun i => (leaders (x i)).length
  exact v.filter _ ((v.liftFin n).thin (fun z => R z.1)
    (fun z => (leaders (x z.1)).get z.2) (Archive.Visible.entries (Family.typed v.tops)))

theorem sizeFailures : Failures Γ x (fun i => Forest.Small (R i)) := by
  let n := fun i => (leaders (x i)).length
  exact v.filter _ ((v.liftFin n).small (fun z => R z.1)
    (fun z => (leaders (x z.1)).get z.2) (Archive.Visible.entries (Family.typed v.tops)))

theorem frozen (u : ∀ i, Forest.Top (x i))
    (hu : Cover.Shown Γ (fun i => board (q i)) (fun i => (u i).val))
    (g : ∀ i, (x i).K) (hg : Scan.Table Γ (fun i => action (q i) (g i).val)) :
    Num Γ (fun i => bit (∀ a ∈ TreeOrder.children (q i) (Forest.tree (x i)) (u i).val,
      Forest.regions (q i).X ((q i).π (g i).val) a = a)) := by
  let l := fun i => TreeOrder.children (q i) (Forest.tree (x i)) (u i).val
  let n := fun i => (l i).length
  have h := children q _ _ v.forest hu
  have mv := transport (fun z : Σ i, Fin (n i) => q z.1) (fun z => (l z.1).get z.2)
    (Archive.Visible.entries h) (fun z => (g z.1).val) (hg.liftFin n)
  exact every (l := l) (p := fun i a => Forest.regions (q i).X ((q i).π (g i).val) a = a)
    (Archive.Visible.count h) (Cover.Shown.equal mv (Archive.Visible.entries h))

theorem broad (u : ∀ i, Forest.Top (x i))
    (hu : Cover.Shown Γ (fun i => board (q i)) (fun i => (u i).val))
    (w : ∀ i, ¬(R i).Thin (u i)) : Physical Γ x (fun i => Forest.broad (R i) (u i) (w i)) := by
  refine ⟨v.forest,?_⟩
  intro β Δ e k he g hg
  apply ((v.pull e k he).frozen (fun i => u (e i)) (hu.pull e k he) g hg).congr
  exact fun _ => congrArg bit (propext (Forest.mem_broad _ _ _ _).symm)

end Input
end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
