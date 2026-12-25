module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutJobs
public import Isomorphism.LogSquared.CoordinateRAM.PointCutSaved
public import Isomorphism.LogSquared.CoordinateRAM.PointJobCaps

@[expose] public section

/-! # Reduce the native table reader to the reached section computations -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
attribute [local instance] pointType ambientEq
variable [∀ i, Fintype (x i).I]
    {F V : α → Type} [∀ i, Field (F i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (F i) (V i)]
    (M : ∀ i, LineModel (x i).A (F i) (V i)) {r : α → ℕ}
    (l : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p)
    (v z : ∀ i, V i)
    (src : ∀ i, Source (x i).D (M i) (l i) (x i).s (v i) (z i))
    (t : ∀ i, (x i).upper)

def SectionReader (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ k j : ∀ i, (x (e i)).ShortRow (r (e i)),
      LightMask Δ (fun i => x (e i)) (fun i => (k i).val) →
      LightMask Δ (fun i => x (e i)) (fun i => (j i).val) →
      CutRow.ReadsSection (b := fun i => (x (e i)).cutRow (l (e i)) (k i)) j
        (fun i => (x (e i)).sectionResult (M (e i)) (l (e i)) (v (e i)) (z (e i))
          (src (e i)) (t (e i)) (k i) (j i)) Δ

set_option maxHeartbeats 750000 in
theorem savedReader (h : Names Γ x) (c : CutRow.Colors Γ x) (cap : JobTape.HasRoom Γ x)
    (g : PermList Γ (fun i => ((x i).initialList (l i).slots).map (x i).stabilizerAction))
    (read : SectionReader M l v z src t Γ) :
    CellReader Γ x r (fun i => (x i).savedCells (M i) (l i) (v i) (z i) (src i) (t i)) := by
  intro β Δ e inc k j hk hj
  have d : CutRow.Display Δ (fun i => (x (e i)).cutRow (l (e i)) (k i)) :=
    ⟨h.pull inc,(h.lightPower cap).weaken inc,Word.weaken g inc,hk⟩
  obtain ⟨m,hm,hb⟩ := cap
  have s := d.scanCut (c.pull inc) ⟨_,hm.weaken inc,fun i => hb (e i)⟩
  have a := CutRow.ScanCut.merge (b := fun i => (x (e i)).cutRow (l (e i)) (k i)) j (fun i => (x (e i)).sectionResult (M (e i)) (l (e i))
    (v (e i)) (z (e i)) (src (e i)) (t (e i)) (k i) (j i)) s hj (read inc k j hk hj)
  exact a.congr fun i => congrArg (Solvable.reply (x (e i)).stabilizerAction)
    ((x (e i)).saved_merge (M (e i)) (l (e i)) (v (e i)) (z (e i))
      (src (e i)) (t (e i)) (k i) (j i)).symm

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
