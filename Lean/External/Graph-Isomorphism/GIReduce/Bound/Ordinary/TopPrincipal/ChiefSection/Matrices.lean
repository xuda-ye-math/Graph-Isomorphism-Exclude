module

public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Shape
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Implement
public import GIReduce.Algebra.Finite.ExtensionRows

@[expose] public section

/-!
# A deterministic list of ambient matrices

The representative of each quotient element is specified by the same
transversal used in the machine computation. Reading a matrix in the
ordered native basis needs no coordinates on an abstract simple module.
-/

noncomputable section

namespace GI.Vector.Coordinates.ChiefSection.Order

open GI.ChiefStep

variable {G : Type} [Group G] [Finite G] (L H : Subgroup G) [L.Normal]
    (s : List G) (hs : listGroup s = H)

def pick := (exists_reps L H s hs).choose

theorem pick_project (i : sectionGroup L H) : project L H (pick L H s hs i) = i :=
  (exists_reps L H s hs).choose_spec.1 i

theorem pick_rows : (elements L H s hs).map (pick L H s hs) = lifts L H s hs :=
  (exists_reps L H s hs).choose_spec.2

end GI.Vector.Coordinates.ChiefSection.Order

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module GI.ChiefStep GI.Vector.Coordinates
open ChiefSection.Order

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] (N : Frame.{0,0} p P d)

abbrev ambientIndex := Fin (ExtensionRows.select N.powerBase.K N.coords.gens).length

def ambientBasis : Basis N.ambientIndex N.powerBase.K N.V :=
  ExtensionRows.basis N.powerBase.K N.coords

namespace Chief

variable {N} (C : N.Chief) (i : Fin C.n) (ha : 2 ≤ C.nativeDim i)

abbrev quotientSlot := sectionGroup (C.lower i).group (C.upper i).group

def slotOrder := elements (C.lower i).group (C.upper i).group (C.upper i).gens (C.upper i).generated

def slotRep := pick (C.lower i).group (C.upper i).group (C.upper i).gens (C.upper i).generated

def slotMatrix (x : C.quotientSlot i) : Matrix N.ambientIndex N.ambientIndex N.powerBase.K :=
  LinearMap.toMatrixAlgEquiv N.ambientBasis
    (C.nativeLift i (C.slotRep i x).val ha)

theorem slotMatrix_project (x : C.quotientSlot i) :
    ∃ a : N.powerBase.Kˣ, C.slotMatrix i ha x = LinearMap.toMatrixAlgEquiv N.ambientBasis
      ((a : N.powerBase.K) • C.nativeMap i (Isotropic.lift (C.nativeAction i ha).τ x)) := by
  obtain ⟨a,he⟩ := C.nativeLift_project i ha (C.slotRep i x)
  refine ⟨a,?_⟩
  rw [slotMatrix,he,slotRep,pick_project]

theorem slotOrder_pick :
    (C.slotOrder i).map (C.slotRep i) =
      lifts (C.lower i).group (C.upper i).group (C.upper i).gens (C.upper i).generated :=
  pick_rows _ _ _ _

end Chief
end GI.Vector.Affine.Frame
