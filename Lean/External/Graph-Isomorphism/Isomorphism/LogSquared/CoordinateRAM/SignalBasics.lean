module

public import Isomorphism.LogSquared.CoordinateRAM.PointPatterns
public import Isomorphism.LogSquared.CoordinateRAM.RowMasks
public import GIMachine.First.Affine.Single.Letters.Sign

@[expose] public section

/-! # Constant finite conjunctions and tests on permutation tables -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native GI.Vector.Source
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical

variable {n : α → ℕ} {f : ∀ i, Equiv.Perm (Fin (n i))}
    (hn : Num Γ n) (hf : Scan.Table Γ f)

include hn hf

open GI.Tables.Label.Letters

theorem evenTable : Num Γ (fun i => bit ((f i).sign = 1)) := by
  have t := First.Affine.Single.Letters.orientation_num hn hf (j := fun _ => 0)
    (Num.const Γ 0)
  apply (bit_isZero t).congr
  intro i
  apply congrArg bit
  apply propext
  change (signCode ((f i).sign * signCode.symm 0)).val = (0 : Fin 2).val ↔ _
  rw [← Fin.ext_iff,show signCode.symm 0 = 1 by decide,mul_one]
  exact ⟨fun e => signCode.injective (e.trans (show 0 = signCode 1 by decide)),
    fun e => by rw [e]; decide⟩

theorem identityTable : Num Γ (fun i => bit (f i = 1)) :=
  (bit_isZero (hf.distance_num (Scan.Table.identity hn) hn)).congr fun _ =>
    congrArg bit (propext (Scan.distance_eq _ _))

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
