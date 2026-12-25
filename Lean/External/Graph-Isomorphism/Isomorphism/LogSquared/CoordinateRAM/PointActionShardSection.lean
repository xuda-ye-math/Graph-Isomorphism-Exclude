module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionShardFlip

@[expose] public section

/-! # The exact signed representative of a projected letter permutation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Vector.Source GI.RAM.First.Affine.Chart
open scoped _root_.Classical

namespace Support
variable {n : α → ℕ} (B : ∀ i, Fin 4 → Finset (Fin (n i)))
    (hn : Num Γ n) (seen : Visible Γ B)

include hn seen in
theorem recoverTable (J : ∀ i, Subgroup (Perm (n i)))
    (u : ∀ i, Atoms.stabilizer (B i) (J i)) (hu : Scan.Table Γ (fun i => (u i).val)) :
    Scan.Table Γ (fun i => Atoms.recover (B i) (List.finRange (n i))
      (Atoms.read (B i) (J i) (u i))) := by
  let v := fun i => Atoms.plain (B i) (Atoms.read (B i) (J i) (u i))
  have hv : Scan.Table Γ v := plainTable B hn seen J u hu
  let P := fun i => (v i).sign = (Atoms.read (B i) (J i) (u i)).2
  have b : Num Γ (fun i => bit (P i)) := by
    apply (evenTable hn (hv.mul (hu.inv hn) hn)).congr
    intro i
    apply congrArg bit
    rw [map_mul,map_inv,mul_inv_eq_one]
    rfl
  apply cases_word (P := P) b
  · apply Word.congr (Word.reindex hv (@Subtype.val α P))
    intro i
    exact congrArg (Codec.permutation _).put (ite_eq_left i.property).symm
  have hm := hv.mul (flipTable B hn seen) hn
  apply Word.congr (Word.reindex hm (@Subtype.val α (fun i => ¬P i)))
  intro i
  exact congrArg (Codec.permutation _).put (ite_eq_right i.property).symm

end Support

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
