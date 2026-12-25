module

public import Isomorphism.LogSquared.FrameRAM.LocalAtomPick
public import GIReduce.LogSquared.Positions.TreeDualDetectSelection

@[expose] public section

/-! # A first complementary subspace and the induced pair of restriction tables -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open GI.Linear
variable {t : ∀ i, Flag.Index (a i).F (a i).V}

namespace Space
variable (b : Space) (n : Flag.Index b.F b.V)
def complement (P : b.Flat) := n.select (IsCompl P) (Submodule.exists_isCompl _)

theorem splitAt (P : b.Flat) : IsCompl P (b.complement n P) :=
  n.valid _ (Submodule.exists_isCompl _)

abbrev constituent (W : Submodule (Family.algebra b.act) b.V) :=
  b.subspace (Detect.scalar_stable b.act W)

end Space

namespace Indexed
variable (z : Indexed Γ (a := a) t)
include z

theorem complement (d : Read Γ a) (u : Known Γ U) :
    Known Γ (a := a) (fun i => (a i).complement (t i) (U i)) := by
  let n := fun i => (t i).n
  exact z.choose (fun i => IsCompl (U i)) (fun _ => Submodule.exists_isCompl _)
    (Known.complement (d.lift n) (u.lift n) z.columns)

theorem constituent (d : Paired Γ f)
    (W : ∀ i, Submodule (Family.algebra (a i).act) (a i).V)
    (u : Known Γ (a := a) (fun i => (W i).restrictScalars (a i).F)) :
    Paired Γ (a := fun i => (a i).constituent (W i))
      (fun i => (a i).partForms (f i) ((a i).splitAt (t i)
        ((W i).restrictScalars (a i).F))) :=
  u.restrict (z.complement d.toRead u) d (fun i => Detect.scalar_stable (a i).act (W i))
    (fun i => (a i).splitAt (t i) _)

end Indexed
end Local

end Node

end GI.LogSquared.FrameRAM
end
