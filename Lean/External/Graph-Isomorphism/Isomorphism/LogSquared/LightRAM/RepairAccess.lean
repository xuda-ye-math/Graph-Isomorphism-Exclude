module

public import Isomorphism.LogSquared.LightRAM.RepairDigits

@[expose] public section

/-! # Read the row and coordinate indices of rectangular rank-one operators -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination
open GI.RAM.Auxiliary.SingleExponential

namespace Repair

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows MulOpposite

variable {α : Type} {Γ : Formula.Context α} {t : α → Patch} {aux : Solver}
open GI.LogSquared.Wide.Wire.CoordinatePlay

namespace Data

variable (h : Data aux Γ t)
include h

theorem rectangular {v : ∀ i, Fin (t i).x.N.m → (t i).x.N.V} (hv : Values Γ t v)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (j : ∀ i, Fin ((t (e i)).x.N.m * (t (e i)).x.N.n))
    (k : ∀ i, Fin ((t (e i)).x.N.n * (t (e i)).x.N.n))
    (hj : Num Δ (fun i => (j i).val)) (hk : Num Δ (fun i => (k i).val)) :
    Word Δ (fun i => Elimination.row (Coordinates.fromBasis (t (e i)).x.B.e).tests
      (if (j i).modNat.val = (k i).modNat.val then
        (t (e i)).b.repr (v (e i) (j i).divNat) (k i).divNat else 0)) := by
  have n := h.visible.data.n.weaken inc
  obtain ⟨jr,jc⟩ := TowerReduction.splitIndex n j hj
  obtain ⟨kr,kc⟩ := TowerReduction.splitIndex n k hk
  apply Word.congr (Word.iteEq jc kc
    (hv inc (fun i => (j i).divNat) (fun i => (k i).divNat) jr kr)
    (h.visible.field.weaken inc).zero)
  intro i
  have eq : (finProdFinEquiv.symm (j i)).2.val = (j i).modNat.val := rfl
  have eq' : (finProdFinEquiv.symm (k i)).2.val = (k i).modNat.val := rfl
  rw [eq,eq']
  split <;> rfl

end Data
end Repair

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
