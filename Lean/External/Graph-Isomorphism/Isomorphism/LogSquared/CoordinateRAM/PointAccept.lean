module

public import Isomorphism.LogSquared.CoordinateRAM.PointRead
public import Isomorphism.LogSquared.CoordinateRAM.PointPatterns

@[expose] public section

/-! # Construct the marked-letter list from the four membership columns -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape
variable {z : α → Input}

theorem acceptance {n : α → ℕ} (B : ∀ i, Fin 4 → Finset (Fin (n i)))
    (seen : ∀ j, Num (Γ.bindFin n) (fun z => bit (z.2 ∈ B z.1 j))) (hn : Num Γ n) :
    Num (Γ.bindFin n) (fun z => bit (accepted (B z.1) z.2)) := by
  let P := fun (z : Σ i, Fin (n i)) (b : Atoms.Color) =>
    Atoms.pattern (B z.1) z.2 = b.val ∧ 5 ≤ Fintype.card (Atoms.Atom (B z.1) b)
  have f (b : Atoms.Color) : Num (Γ.bindFin n) (fun z => bit (P z b)) := by
    have size := colorCount B seen b hn
    have big : Num Γ (fun i => bit (5 ≤ Fintype.card (Atoms.Atom (B i) b))) :=
      (bit_isZero ((Num.const Γ 5).sub size)).congr fun _ =>
        congrArg bit (propext Nat.sub_eq_zero_iff_le)
    exact bit_and (colorBits B seen b) (big.liftFin n)
  apply (bit_not (fixedFamily (fun z b => ¬ P z b) (fun b => bit_not (f b)))).congr
  intro z
  simp only [not_forall,not_not,RowPoints.accepted,P]

theorem fromColumns (a : ∀ i, (z i).R.Big)
    (ha : Num Γ (fun i => (activeId (C := (z i).C) (a i).val).val))
    (hn : Num Γ (fun i => (z i).width (a i)))
    (seen : ∀ k, Num (Γ.bindFin fun i => (z i).width (a i))
      (fun j => bit (j.2 ∈ (z j.1).R.labels (a j.1) k))) :
    Band Γ z (fun i => (a i).val) :=
  largeBand a ha hn (acceptance (fun i => (z i).R.labels (a i)) seen hn)

end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
