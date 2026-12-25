module

public import Isomorphism.LogSquared.LeafRAM.SlotPack

@[expose] public section

/-! # Transposing precisely the operators paired with the letter generators -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Module GI.Vector.Coordinates.Alternating GI.LogSquared.Alphabet
open scoped Root

namespace AlternatingRow
variable (u : AlternatingRow)
open GI.RAM.First.Atom GI.LogSquared.QuotientChief

variable {z : α → AlternatingRow}

abbrev dim := u.root.localSize u.a
abbrev dualMap (g : u.group) := (u.operator g).dualMap.toLinearMap

theorem transpose (g : u.group) (r s : Fin u.dim) :
    u.axes.dualBasis.repr (u.dualMap g (u.axes.dualBasis s)) r =
      SlotFrame.entry u.root.chief u.a (u.root.chief.upperFix u.a g) s r := by
  rw [u.root.entry_matrix,LinearMap.toMatrix_apply,Module.Basis.dualBasis_repr]
  exact u.axes.dualBasis_apply s (u.operator g (u.axes r))

def encoded (g : u.group) := u.dual.board.encode
  (LinearMap.GeneralLinearGroup.ofLinearEquiv (u.operator g).dualMap)

namespace Access
variable (h : Access Γ z)
include h

theorem weaken {e : β → α} (j : Inclusion Γ Δ e) : Access Δ (fun i => z (e i)) :=
  ⟨h.word.weaken j,h.index.weaken j⟩

theorem base : Nonunit.Visible Γ (fun i => (z i).root.basis) :=
  (Root.layers (z := fun i => (z i).root) h.word).data.scalarBasis (fun i => (z i).root.chief)

theorem dim : Num Γ (fun i => (z i).dim) :=
  slotDim (Root.layers (z := fun i => (z i).root) h.word) (fun i => (z i).a) h.selected

theorem encode (g : ∀ i, (z i).group)
    (hg : Scan.Table Γ (fun i => (z i).root.underlying (z i).a (g i))) :
    Word Γ (fun i => (z i).encoded (g i)) := by
  apply LetterRead.pack (fun i => (z i).axes.dualBasis) (fun i => (z i).dualMap (g i))
    h.base h.dim
  intro β Δ e inc r hr s hs
  let w := h.weaken inc
  have t := Root.layers (z := fun i => (z (e i)).root) w.word
  have cell := slotEntry t (fun i => (z (e i)).a) w.selected
    (fun i => (z (e i)).root.chief.upperFix (z (e i)).a (g (e i)))
    (Word.weaken hg inc) s r hs hr
  exact cell.congr fun i => congrArg (z (e i)).root.row
    ((z (e i)).transpose (g (e i)) (r i) (s i)).symm

theorem encodedList :
    Word Γ (fun i => fields ((z i).dual.matrices.map (z i).dual.board.encode)) := by
  let l := fun i => (z i).generators
  let n := fun i => (l i).length
  have entries := (h.bind n).encode (fun v => (l v.1).get v.2) h.entries
  apply Word.congr (Fields.tabulate (n := n)
    (f := fun i j => (z i).encoded ((l i).get j)) h.count entries)
  intro i
  rw [matrices]
  erw [List.map_map]
  exact congrArg Aligned.Common.fields (List.ofFn_getElem_eq_map (l i) (z i).encoded)

end Access
end AlternatingRow

end GI.LogSquared.Wide.Wire.LeafPlay
end
