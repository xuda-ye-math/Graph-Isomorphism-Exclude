module

public import Isomorphism.LogSquared.FrameRAM.RegularCuts
public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixBlockIndices
public import GIReduce.LogSquared.Positions.ChartFrames

@[expose] public section

/-! # Number all local groups in order and append the passive points -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
structure RegularOrder {I : Type} (T : I → Type) (Y : Type) where
  sites : CoverTable I
  labels : ∀ j, CoverTable (T j)
  tail : CoverTable Y

namespace RegularOrder
variable {I : Type} {T : I → Type} {Y : Type} (u : RegularOrder T Y)

def number {A : Type} (s : CoverTable A) : A ≃ Fin s.rows.length where
  toFun := Roster.position s
  invFun := s.rows.get
  left_inv := Roster.retrieve s
  right_inv j := Fin.ext (Roster.rank_at s j)

abbrev front := GI.LogSquared.Positions.Mixed.Chart.together
  u.sites.rows u.sites.all u.sites.unique u.labels

abbrev degree := u.front.rows.length + u.tail.rows.length

def slot : Points T Y ≃ Fin u.degree :=
  (Equiv.sumCongr (number u.front) (number u.tail)).trans finSumFinEquiv

theorem left (j : I) (x : T j) :
    (u.slot (.inl ⟨j,x⟩)).val = Roster.rank u.front ⟨j,x⟩ := by
  change (finSumFinEquiv (Sum.inl (number u.front ⟨j,x⟩)) :
    Fin (u.front.rows.length + u.tail.rows.length)).val = _
  rw [finSumFinEquiv_apply_left,Fin.val_castAdd]
  rfl

theorem right (y : Y) :
    (u.slot (.inr y)).val = u.front.rows.length + Roster.rank u.tail y := by
  change (finSumFinEquiv (Sum.inr (number u.tail y)) :
    Fin (u.front.rows.length + u.tail.rows.length)).val = _
  rw [finSumFinEquiv_apply_right,Fin.val_natAdd]
  rfl

theorem atLabel (j : I) (x : Fin (u.labels j).rows.length) :
    (u.slot (.inl ⟨j,(u.labels j).rows.get x⟩)).val =
      Roster.offset u.sites.rows (fun a => (u.labels a).rows.length)
        (Roster.rank u.sites j) + x.val :=
  (u.left _ _).trans (Roster.block_code u.sites u.labels u.front rfl j x)

variable [∀ i, Group (T i)]

def action : Full T Y →* Perm u.degree :=
  u.slot.permCongrHom.toMonoidHom.comp (onPoints T Y).toPerm

theorem faithful : Function.Injective u.action :=
  u.slot.permCongrHom.injective.comp (Passive.detects T Y)

theorem move (g : Full T Y) (j : I) (x : T j) :
    u.action g (u.slot (.inl ⟨j,x⟩)) = u.slot (.inl ⟨j,x * (g.1 j)⁻¹⟩) := by
  change u.slot.permCongr ((onPoints T Y).toPerm g) _ = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem passive (g : Full T Y) (y : Y) :
    u.action g (u.slot (.inr y)) = u.slot (.inr (g.2 y)) := by
  change u.slot.permCongr ((onPoints T Y).toPerm g) _ = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

end RegularOrder

end Node

end GI.LogSquared.FrameRAM
end
