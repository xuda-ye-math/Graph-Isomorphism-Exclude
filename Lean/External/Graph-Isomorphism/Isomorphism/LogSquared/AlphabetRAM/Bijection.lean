module

public import Isomorphism.LogSquared.AlphabetRAM.Presentation
public import GITheory.Group.Simple.Alternating.Natural

@[expose] public section

/-! # Functorial bijections between independently numbered natural letter sets -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


structure NaturalModel (T : Type) [Group T] where
  count : ℕ
  seven : 7 ≤ count
  ident : T ≃* alternatingGroup (Fin count)

def lettering (h : large c.denote) : NaturalModel c.denote :=
  ⟨degree c h, (by decide : 7 ≤ 9).trans (nine c h), coordinates c h⟩

namespace NaturalModel
variable {T U V : Type} [Group T] [Group U] [Group V]
    (s : NaturalModel T) (t : NaturalModel U) (r : NaturalModel V)
    (e : T ≃* U) (f : U ≃* V)

abbrev onGroups := (s.ident.symm.trans e).trans t.ident

theorem lower : 7 ≤ Nat.card (Fin s.count) := by rw [Nat.card_fin]; exact s.seven

theorem unique :
    ∃! b : Fin s.count ≃ Fin t.count, b.altCongrHom = s.onGroups t e :=
  GI.Alternating.natural s.lower (GI.Alternating.same_degree
    (by have := s.lower; omega) (by have := t.lower; omega) (s.onGroups t e)) _

def induced := (s.unique t e).exists.choose

theorem induced_eq : (s.induced t e).altCongrHom = s.onGroups t e :=
  (s.unique t e).exists.choose_spec

theorem identity : s.induced s (MulEquiv.refl T) = Equiv.refl _ := by
  apply GI.Alternating.relabel_unique (by have := s.lower; omega)
  rw [induced_eq]
  ext g x
  simp [onGroups, Equiv.altCongrHom_apply_coe]

theorem composition :
    s.induced r (e.trans f) = (s.induced t e).trans (t.induced r f) := by
  apply GI.Alternating.relabel_unique (by have := r.lower; omega)
  have h : ((s.induced t e).trans (t.induced r f)).altCongrHom =
      (s.induced t e).altCongrHom.trans (t.induced r f).altCongrHom := by
    ext g x
    simp [Equiv.altCongrHom_apply_coe, Equiv.permCongr_apply]
  rw [h,induced_eq,induced_eq,induced_eq]
  ext g
  simp [onGroups]

end NaturalModel

end GI.LogSquared.Alphabet
end
