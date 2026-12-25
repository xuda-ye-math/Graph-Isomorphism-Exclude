module

public import Isomorphism.SingleExponential.Chief.Render.Cell
public import GIMachine.Quartic.Affine.Change.Action
public import GIMachine.Quartic.Solvable.Evaluate.Affine

@[expose] public section

/-!
# Separating the ordered label action from the operations on one coordinate
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate

namespace Point

variable {d : ℕ} (z : Point d)

open GI.RAM.Auxiliary.SingleExponential

abbrev chart :=
  letI := z.C.nontrivial
  z.C.orderedChart z.main

abbrev installedTable (aux : Solver) :=
  letI := z.C.nontrivial
  z.C.shortOrderedPlan aux z.hd z.main

abbrev installedGrid (aux : Solver) :=
  letI := Frame.Chief.shortCells aux
  z.grid

abbrev Label := Fin z.chart.count
abbrev act := z.chart.labels
abbrev gens := z.M.gens.map z.act.toPerm

def back (g : z.M.G) : Point d :=
  {z with y := Chart.back z.y g}

abbrev fixed (aux : Solver) (i : z.Label) := ((z.installedTable aux).localSolve z.y i).reply
abbrev restricted (i : z.Label) := z.u.comp (z.act.stabilizer i).subtype
abbrev mover (i j : z.Label) := z.chart.mover i j

end Point

structure Labels {α : Type} (Γ : Context α) {d : α → ℕ} (z : ∀ i, Point (d i)) : Prop where
  count : Num Γ (fun i => (z i).chart.count)
  gens : PermList Γ (fun i => (z i).gens)

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}

theorem Labels.pull (w : Labels Γ z) {β : Type} {Δ : Context β} (e : β → α)
    (a : Γ.Key → Δ.Key) (he : ∀ k b, Δ.val (a k) b = Γ.val k (e b)) :
    Labels Δ (fun b => z (e b)) :=
  ⟨w.count.pull e a he,Word.pull w.gens e a he⟩

theorem Labels.reindex (w : Labels Γ z) {β : Type} (e : β → α) :
    Labels (Γ.reindex e) (fun b => z (e b)) :=
  w.pull e id (fun _ _ => rfl)

theorem Labels.back (w : Labels Γ z) (g : ∀ i, (z i).M.G) :
    Labels Γ (fun i => (z i).back (g i)) := ⟨w.count,w.gens⟩

theorem Shown.back (w : Shown Γ z) (g : ∀ i, (z i).M.G)
    (hg : Scan.Table Γ (fun i => (z i).u (g i))) :
    Shown Γ (fun i => (z i).back (g i)) := by
  refine ⟨w.degree,w.scale,w.data,w.survey,w.left,?_,w.weight⟩
  let f := fun i => (g i)⁻¹
  have inv : Scan.Table Γ (fun i => (z i).u (f i)) := by
    apply Word.congr (hg.inv w.data.degree)
    intro i
    simp only [f,map_inv]
  have hi := (w.data.evaluate (fun i => (z i).view.faithful) f inv).1
  exact Change.on_vector w.data f (fun i => (z i).y.target) hi w.right

/-- The row count and paired generator list use the same ordered index set. -/
def LabelsVisible : Prop :=
  ∀ {α : Type} {Γ : Context α} {d : α → ℕ} (z : ∀ i, Point (d i)),
    Shown Γ z → Labels Γ z

/-- A stabilizer call needs only the index of the row to be held fixed. -/
def FixedVisible (aux : GI.RAM.Auxiliary.SingleExponential.Solver) : Prop :=
  ∀ {α : Type} {Γ : Context α} {d : α → ℕ} (z : ∀ i, Point (d i)),
    Shown Γ z → Labels Γ z → ∀ i : ∀ b, (z b).Label, Num Γ (fun b => (i b).val) →
    Word Γ (fun b => Solvable.reply ((z b).restricted (i b)) ((z b).fixed aux (i b)))

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
