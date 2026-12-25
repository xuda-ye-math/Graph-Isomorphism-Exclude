module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Kernels
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.LayerOrder
public import GIReduce.Abelian.Heavy.Nodes

@[expose] public section

/-!
# Numbering the active slots by the computed simple kernels

The outer enumeration follows the chief chain, and each inner list
uses the projections of the displayed upper group with the lower
group in their kernel. Only the interpretation of an index uses
the abstract decomposition into a power of a simple group.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates Decompose.Effective
open GI.Height.Compute GI.Abelian.Heavy.Compute

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]

def activeMaps (j : C.ActivePerfect) :
    Enumeration (C.activeSeries.project j) (Fintype.card P) :=
  let B := C.lower j.val
  let U := C.upper j.val
  enumerate (N.domain.restrict U.group) (GI.Abelian.Heavy.Compute.full U) (GI.Abelian.Heavy.Compute.generated U)
    (C.activeSeries.project j) (inside B U (C.step j.val).strict.le)
    (Subgroup.ext fun x => (C.activeSeries.project_ker j x).symm)

abbrev ActiveKey := Σ j : C.ActivePerfect, (C.activeMaps j).Index

abbrev activeIndex (j : C.ActivePerfect) : (C.activeMaps j).Index ≃ Fin (C.activeSeries.r j) :=
  (C.activeMaps j).powerEquiv (C.activeSeries.onto j)

def activeRead : C.ActiveKey ≃ C.activeSlots where
  toFun x := ⟨⟨x.1,Finset.mem_univ _⟩,C.activeIndex x.1 x.2⟩
  invFun x := ⟨x.1.val,(C.activeIndex x.1.val).symm x.2⟩
  left_inv := by
    rintro ⟨j,x⟩
    exact congrArg (Sigma.mk j) ((C.activeIndex j).symm_apply_apply x)
  right_inv := by
    rintro ⟨j,x⟩
    exact congrArg (Sigma.mk j) ((C.activeIndex j.val).apply_symm_apply x)

theorem active_test (j : C.ActivePerfect) (k : (C.activeMaps j).Index)
    (x : (C.upper j.val).group) :
    (C.activeMaps j).p k x = 1 ↔ C.activeSeries.project j x (C.activeIndex j k) = 1 :=
  (C.activeMaps j).coordinate_test (C.activeSeries.onto j) k x

def activeKeys : List C.ActiveKey :=
  C.factorSlots.sigma fun j => List.finRange (C.activeMaps j).maps.length

theorem activeKeys_spec : Listing C.activeKeys := by
  refine ⟨C.factorSlots_spec.nodup.sigma (fun _ => List.nodup_finRange _),?_⟩
  rintro ⟨j,k⟩
  exact List.mem_sigma.mpr ⟨C.factorSlots_spec.full j,List.mem_finRange k⟩

def activeRows : List C.activeSlots := C.activeKeys.map C.activeRead

theorem activeRows_spec : Listing C.activeRows :=
  ⟨C.activeKeys_spec.nodup.map C.activeRead.injective,fun x =>
    List.mem_map.mpr ⟨_,C.activeKeys_spec.full (C.activeRead.symm x),C.activeRead.apply_symm_apply x⟩⟩

end GI.Vector.Affine.Frame.Chief

