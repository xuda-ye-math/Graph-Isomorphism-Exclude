module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Refinement
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.NativeSystem
public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Skipped

@[expose] public section

/-!
# The refined indices of a chief series

The active perfect layers are replaced by their simple components.
All remaining layers have one fixed index, including the inactive
ones of dimension one.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates.Decompose
open scoped TensorProduct

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

abbrev otherSlots := {i : Fin C.n // ¬ (2 ≤ C.nativeDim i ∧
  Group.IsPerfect (GI.ChiefStep.sectionGroup (C.lower i).group (C.upper i).group))}

instance otherSlotsFintype : Fintype C.otherSlots := Fintype.ofFinite _

abbrev activeIndices := (Finset.univ : Finset C.ActivePerfect)

def activePerm : N.G →* Equiv.Perm C.activeSlots :=
  (Equiv.Perm.sigmaCongrRightHom (fun j : C.activeIndices => Fin (C.activeSeries.r j.val))).comp
    (MonoidHom.pi fun j => GI.Simple.factorPerm.comp (C.activeSeries.action j.val))

def refinedPerm : N.G →* Equiv.Perm (C.activeSlots ⊕ C.otherSlots) :=
  (Equiv.Perm.sumCongrHom _ _).comp (C.activePerm.prod 1)

theorem refinedPerm_left (g : N.G) (j : C.activeIndices) (y : Fin (C.activeSeries.r j.val)) :
    C.refinedPerm g (.inl ⟨j,y⟩) =
      .inl ⟨j,GI.Simple.factorPerm (C.activeSeries.action j.val g) y⟩ := rfl

theorem refinedPerm_right (g : N.G) (j : C.otherSlots) :
    C.refinedPerm g (.inr j) = .inr j := rfl

theorem other_abelian (j : C.otherSlots) (ha : 2 ≤ C.nativeDim j.val) :
    IsMulCommutative (GI.ChiefStep.sectionGroup (C.lower j.val).group (C.upper j.val).group) :=
  (C.kind j.val).resolve_right (fun h => j.property ⟨ha,h.1⟩)

theorem refine_cover (i : Fin C.n) :
    (∃ j : C.activeIndices, j.val.val = i) ∨ ∃ b : C.otherSlots, b.val = i := by
  by_cases h : 2 ≤ C.nativeDim i ∧
      Group.IsPerfect (GI.ChiefStep.sectionGroup (C.lower i).group (C.upper i).group)
  · exact Or.inl ⟨⟨⟨i,h⟩,Finset.mem_univ _⟩,rfl⟩
  exact Or.inr ⟨⟨i,h⟩,rfl⟩

end GI.Vector.Affine.Frame.Chief
