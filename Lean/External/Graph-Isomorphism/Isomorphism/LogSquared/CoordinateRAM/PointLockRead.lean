module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockMark

@[expose] public section

/-! # Compare the marked rank with the index in the ordered heavy list -/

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
open GI.RAM.First.Affine.Chart GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.ShortRead PrefixRead

theorem Names.lockRead [∀ i, Fintype (x i).I] (h : Names Γ x)
    (g : ∀ i, (x i).D.lifted.ambient) (hg : Scan.Table Γ (fun i => (x i).fullAction (g i)))
    (k : ∀ i, Option (Heavy (x i).A (x i).w (x i).u))
    (hk : Num Γ (fun i => (x i).markNumber (k i))) :
    Num Γ (fun i => bit ((x i).lockAt (g i) (k i))) := by
  let n := fun i => (heavyOrder (x i).D).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have t := (h.toLengths.pull inc).idle (fun z => g z.1) (hg.liftFin n)
    (fun z => ((heavyOrder (x z.1).D).get z.2).val) h.heavyList.entries
  have eq := bit_eq_num (hk.liftFin n) ((Num.finIndex Γ n).add (Num.const _ 2))
  apply Num.congr (bit_forall (q := fun i j =>
    ¬ ((x i).markNumber (k i) = j.val + 2 ∧
       ¬ (x i).idleAt (g i) ((heavyOrder (x i).D).get j).val))
    h.heavyList.count (bit_not (bit_and eq (bit_not t))))
  exact fun i => congrArg bit (propext ((x i).marked_iff (g i) (k i)))

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
