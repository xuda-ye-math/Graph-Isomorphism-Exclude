module

public import Isomorphism.LogSquared.CoordinateRAM.PointFirstEffect

@[expose] public section

/-! # Read the ordered outer action and compare translated anchors from the same table -/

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
open GI.Position.Equalizer GI.RAM.First.Quartic.LabelScheme
variable (a : PointBoard)

open GI.RAM.First.Affine.Chart

theorem Lengths.outerTable (h : Lengths Γ x) (g : ∀ i, (x i).D.lifted.ambient)
    (hg : Scan.Table Γ (fun i => (x i).fullAction (g i))) :
    Scan.Table Γ (fun i => (x i).visibleOuter (g i)) := by
  let n := fun i => Fintype.card (x i).X
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have d := h.pull inc
  have k := d.first Sigma.snd (Num.finIndex Γ n)
  let j := fun z : Σ i, Fin (n i) => ((x z.1).fullAction (g z.1))⁻¹ ((x z.1).firstIndex z.2)
  have t := (d.locate j (((hg.inv h.total).liftFin n).apply
    (j := fun z => (x z.1).firstIndex z.2) k)).site
  have p : Scan.Table Γ (fun i => ((x i).visibleOuter (g i))⁻¹) := by
    apply Scan.table h.places
    exact t.congr fun z => (x z.1).back_position z.2 (g z.1)
  exact Word.congr (p.inv h.places) fun i =>
    congrArg (Codec.permutation _).put (inv_inv _)

theorem Lengths.compare (h : Lengths Γ x) (k : ∀ i, (x i).Place)
    (hk : Num Γ (fun i => (k i).val)) (g u : ∀ i, (x i).D.lifted.ambient)
    (hg : Scan.Table Γ (fun i => (x i).fullAction (g i)))
    (hu : Scan.Table Γ (fun i => (x i).fullAction (u i))) :
    Num Γ (fun i => bit ((x i).D.lifted.mixedAction.act
      ((x i).D.lifted.identityPoint (Ordered.slot (x i).places (k i))) (g i) =
      (x i).D.lifted.mixedAction.act
      ((x i).D.lifted.identityPoint (Ordered.slot (x i).places (k i))) (u i))) := by
  let t := fun i => (x i).firstIndex (k i)
  have ht := h.first k hk
  exact (bit_eq_num ((hg.inv h.total).apply (j := t) ht)
    ((hu.inv h.total).apply (j := t) ht)).congr fun i =>
      congrArg bit (propext ((x i).compare_first (k i) (g i) (u i)))

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
