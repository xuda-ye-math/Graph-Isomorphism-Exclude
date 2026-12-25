module

public import Isomorphism.LogSquared.ModelRAM.Regular

@[expose] public section

/-! # Faithful matrix coordinates for the ordered regular action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

structure RepresentationOf (b : Format) (k : ℕ) (d : Presentation) where
  matrix : d.G →* Matrix (Fin k) (Fin k) b.K
  inj : Function.Injective matrix

structure CoordinateTable (Γ : Formula.Context α) (u : α → Format) (m : α → ℕ)
    (d : α → Presentation) (r : ∀ i, RepresentationOf (u i) (m i) (d i)) : Prop where
  space : Space Γ u m
  rows : Archive.Visible Γ (fun i g => (u i).matrix ((r i).matrix g))
    (fun i => (d i).rows)

variable {u : α → Format} {m : α → ℕ} {d : α → Presentation}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)} {x y : ∀ i, (d i).G}

theorem CoordinateTable.lift (w : CoordinateTable Γ u m d r) (n : α → ℕ) :
    CoordinateTable (Γ.bindFin n) (fun z => u z.1) (fun z => m z.1)
      (fun z => d z.1) (fun z => r z.1) :=
  ⟨w.space.lift n,w.rows.liftFin n⟩

theorem CoordinateTable.entries (w : CoordinateTable Γ u m d r) :
    Grid (Γ.bindFin fun i => (d i).n) (fun z => u z.1) (fun z => m z.1)
      (fun z => (r z.1).matrix ((d z.1).rows.get z.2)) := w.rows.entries

theorem CoordinateTable.index (w : CoordinateTable Γ u m d r)
    (h : Grid Γ u m (fun i => (r i).matrix (x i))) :
    Num Γ (fun i => ((d i).rank (x i)).val) := by
  let n := fun i => (d i).n
  have test := w.entries.eq (h.lift n) (w.space.lift n)
  apply firstFin (p := fun i j => (r i).matrix ((d i).rows.get j) = (r i).matrix (x i))
    w.rows.count test (fun i => (d i).rank (x i))
  · intro i
    exact congrArg (r i).matrix ((d i).rank.symm_apply_apply (x i))
  · intro i j hj e
    have g : (d i).rank.symm j = x i := (r i).inj e
    exact hj.ne (congrArg Fin.val ((d i).rank.symm_apply_eq.mp g))

end GI.LogSquared.Wide.Wire.ModelPlay
end
