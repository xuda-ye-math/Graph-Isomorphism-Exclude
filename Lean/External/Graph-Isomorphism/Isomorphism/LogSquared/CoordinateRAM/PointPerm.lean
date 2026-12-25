module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairs
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Pivot
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-! # Tabulate an inverse action by its graph on repeated input rows -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointTape

variable {X : α → Type} [∀ i, DecidableEq (X i)] {l : ∀ i, List (X i)}

theorem turn (a : sheet Γ l) (g : ∀ i, X i → X i)
    (p : ∀ i, Perm (l i).dedup.length)
    (law : ∀ i j, g i ((l i).dedup.get j) = (l i).dedup.get ((p i)⁻¹ j))
    (m : links ((Γ.bindFin fun i => (l i).dedup.length).bindFin fun z => (l z.1).dedup.length)
      (fun z => l z.1.1) (fun z => g z.1.1)) :
    Scan.Table Γ p := by
  let n := fun i => (l i).dedup.length
  have hn : Num Γ n := Archive.Visible.count (l := fun i => (l i).dedup)
    (f := fun i => key (l i)) a
  have e := pairs (l := l) (g := g) a m
  have back : Scan.Table Γ (fun i => (p i)⁻¹) := by
    apply Scan.table hn
    apply Solvable.uniqueValue (hn.liftFin n) (fun z => ((p z.1)⁻¹ z.2).isLt)
    apply e.congr
    intro z
    apply congrArg bit
    rw [law,Fin.val_inj]
    apply propext
    constructor
    · intro he
      exact ((List.nodup_dedup _).get_inj_iff.mp he).symm
    · exact fun he => congrArg _ he.symm
  exact Word.congr (back.inv hn) fun i => congrArg (Codec.permutation _).put (inv_inv (p i))

end PointTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
