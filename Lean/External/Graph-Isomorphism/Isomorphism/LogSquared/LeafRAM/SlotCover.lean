module

public import Isomorphism.LogSquared.LeafRAM.SlotCatalog
public import GITheory.Group.Cover

@[expose] public section

/-! # The quotient presentation read from a slot record

Present the simple group on the original permutation points. The two lists
used for the numerator and denominator are precisely those written by the
survey. None of the points, representatives or group elements depend on a
chosen isomorphism with a standard simple group.
-/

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

namespace Root
open GI.Abelian.Heavy

variable (x : Root) (a : x.chief.activeSlots)

abbrev high := x.chief.activeSeries.upper a.1.val

def underlying : x.high a →* Perm x.s :=
  (x.act.comp x.last.embed).comp (x.high a).subtype

theorem faithful : Function.Injective (x.underlying a) :=
  (x.view.faithful.comp x.last.faithful).comp Subtype.val_injective

abbrev renumber := MonoidHom.ofInjective (x.faithful a)

def simpleProjection : (x.underlying a).range →* x.chief.movingType a :=
  (x.chief.upperRead a).comp (x.renumber a).symm.toMonoidHom

theorem onto : Function.Surjective (x.simpleProjection a) :=
  (x.chief.upperRead_onto a).comp (x.renumber a).symm.surjective

abbrev relations : List (x.high a) :=
  let i := x.chief.activeRead.symm a
  x.chief.activeRoots i.1 i.2

theorem defines : listGroup (x.relations a) = (x.chief.upperRead a).ker := by
  refine (x.chief.activeRoots_eq (x.chief.activeRead.symm a).1
    (x.chief.activeRead.symm a).2).trans ?_
  apply Subgroup.ext
  intro g
  exact x.chief.active_test a.1.val (x.chief.activeRead.symm a).2 g |>.trans
    (by
      simp only [Frame.Chief.activeRead,Equiv.coe_fn_symm_mk,Equiv.apply_symm_apply]
      rfl)

theorem relations_exact :
    listGroup ((x.relations a).map (x.renumber a).toMonoidHom) = (x.simpleProjection a).ker := by
  rw [listGroup_map,x.defines]
  apply Subgroup.ext
  intro g
  constructor
  · rintro ⟨u,hu,rfl⟩
    change x.chief.upperRead a ((x.renumber a).symm (x.renumber a u)) = 1
    rw [MulEquiv.symm_apply_apply]
    exact hu
  · exact fun h => ⟨(x.renumber a).symm g,h,(x.renumber a).apply_symm_apply g⟩

def slotCover : GI.Cover (Fin x.s) where
  group := (x.underlying a).range
  generators := (x.upperList a).map (x.renumber a).toMonoidHom
  generated := by
    have top : listGroup (x.upperList a) = ⊤ := Compute.generated _
    rw [listGroup_map,top]
    exact Subgroup.map_top_of_surjective (x.renumber a).toMonoidHom (x.renumber a).surjective
  denominator := (x.simpleProjection a).ker
  normal := inferInstance
  relations := (x.relations a).map (x.renumber a).toMonoidHom
  denominator_generated := x.relations_exact a

def slotIso : (x.slotCover a).denote ≃* x.chief.movingType a :=
  QuotientGroup.quotientKerEquivOfSurjective (x.simpleProjection a) (x.onto a)

theorem slotLabel (u : x.high a) :
    x.slotIso a ((x.slotCover a).project (x.renumber a u)) = x.chief.upperRead a u := by
  change x.chief.upperRead a ((x.renumber a).symm (x.renumber a u)) = _
  rw [MulEquiv.symm_apply_apply]

theorem generator_word :
    (x.slotCover a).generators.map (x.slotCover a).group.subtype =
    (x.innerList a).map (x.onPoints a) := by
  change ((x.upperList a).map (x.renumber a).toMonoidHom).map (x.underlying a).range.subtype = _
  rw [List.map_map,innerList,List.map_map]
  rfl

theorem relation_word :
    (x.slotCover a).relations.map (x.slotCover a).group.subtype = x.kernelList a := by
  change ((x.relations a).map (x.renumber a).toMonoidHom).map (x.underlying a).range.subtype = _
  erw [List.map_map,kernelList,Frame.Chief.activeDenominator,List.map_map]
  rfl

end Root

end GI.LogSquared.Wide.Wire.LeafPlay
end
