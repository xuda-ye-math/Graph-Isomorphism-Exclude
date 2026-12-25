module

public import Isomorphism.LogSquared.LightRAM.Post

@[expose] public section

/-! # Read the sparse output action using the coefficient columns of the current frame -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

open PointBoard.Correction
attribute [local instance] Job.baseModule Job.baseTower

namespace Visible

variable (h : Visible aux Γ x)
include h

theorem postEntries (a : ∀ i, Fin ((x i).B.k * (x i).N.m))
    (ha : Num Γ (fun i => (a i).val)) :
    NativeEntries (fun i => (x i).B.e) (fun i => unitsBasis (x i).N.b) Γ
      (fun i r => (x i).post (a i) (unitsBasis (x i).N.b r)) := by
  obtain ⟨ak,am⟩ := TowerReduction.splitIndex h.data.m a ha
  have c := Nonunit.basis_row (fun i => (x i).B.e) (fun i => (a i).divNat)
    h.field.prime h.field.size ak
  intro β Δ e inc j r hj hr
  have v := h.pull (Δ := Δ) e inc.port inc.value
  obtain ⟨jr,jc⟩ := TowerReduction.splitIndex v.data.n j hj
  obtain ⟨rr,rc⟩ := TowerReduction.splitIndex v.data.n r hr
  have w := v.data.coefficientAt v.field.size (fun i => (a (e i)).modNat)
    (fun i => (j i).divNat) (am.weaken inc) jr
  have d := v.digit (fun i => (x (e i)).coefficient (a (e i)).modNat (j i).divNat)
    w (fun i => (r i).divNat) rr
  have prod := v.field.mul _ _ (c.weaken inc) d
  apply (Word.iteEq jc rc prod v.field.zero).congr
  intro i
  dsimp only
  rw [Job.post_entry]
  change (if (j i).modNat.val = (r i).modNat.val then _ else _) = _
  split <;> rfl

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
