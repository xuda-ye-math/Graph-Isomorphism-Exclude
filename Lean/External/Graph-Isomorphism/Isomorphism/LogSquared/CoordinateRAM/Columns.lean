module

public import Isomorphism.LogSquared.CoordinateRAM.Label
public import GIMachine.First.Align.OnList
public import GIMachine.First.Direct.Extension.Stabilizer
public import GIMachine.Quartic.Affine.Change.Action
public import GIMachine.Quartic.Solvable.Evaluate.Affine

@[expose] public section

/-! # Action columns and fixed-row questions on the actual comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

structure Columns (Γ : Formula.Context α) (y : α → ChiefJob) : Prop where
  count : Num Γ (fun b => (positions (y b)).length)
  gens : PermList Γ (fun b => (y b).N.gens.map (action (y b)).toPerm)

variable {y : α → ChiefJob}
    (h : ChartData Γ y) (l : Columns Γ y)
    (i j : ∀ b, Index (y b))
    (hi : Num Γ (fun b => (i b).val)) (hj : Num Γ (fun b => (j b).val))

theorem Columns.pull {β : Type} {Δ : Formula.Context β} (l : Columns Γ y)
    (e : β → α) (inc : Inclusion Γ Δ e) : Columns Δ (fun b => y (e b)) :=
  ⟨l.count.weaken inc, Word.weaken l.gens inc⟩

def LabelsVisible : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y

abbrev restriction (y : ChiefJob) (i : Index y) :=
  ((family y).labels.stabilizer (atRow y i)).subtype

def FixedVisible : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ (q : ∀ b, (y b).N.VectorPair),
      Word Γ (fun b => (y b).row (q b).source) →
      Word Γ (fun b => (y b).row (q b).target) →
      ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
        Word Γ (fun b => Solvable.reply ((y b).act.comp (restriction (y b) (i b)))
          (fixed (y b) (q b) (i b)))

include h in
theorem backwards (q : ∀ b, (y b).N.VectorPair)
    (hr : Word Γ (fun b => (y b).row (q b).target)) (g : ∀ b, (y b).N.G)
    (hg : Scan.Table Γ (fun b => (y b).act (g b))) :
    Word Γ (fun b => (y b).row (GI.Vector.Affine.Frame.Coordinate.Chart.back (q b) (g b)).target) := by
  let f := fun b => (g b)⁻¹
  have inv : Scan.Table Γ (fun b => (y b).act (f b)) := by
    apply Word.congr (hg.inv h.data.degree)
    intro b
    simp only [f,map_inv]
  have ev := (h.data.evaluate (fun b => (y b).view.faithful) f inv).1
  exact Affine.Change.on_vector h.data f (fun b => (q b).target) ev hr

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
