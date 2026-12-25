module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Invariant
public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.SlotList
public import GITheory.Vector.Affine.Principal.LayerProduct

@[expose] public section

/-!
# Centralizing an ordered kernel inside a native slot

Take the kernel from the simple quotient list, viewed in the original
permutation group. Its layer rows include the entire commutant field.
Centralizing these rows inside the native slot gives exactly the
restriction of one active matrix algebra to the prime field.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates Decompose.Effective
open GI.Height.Compute GI.Abelian.Heavy.Compute

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]

include C in
omit [DecidableEq P] in
theorem centralizes_list (H : Subgroup N.G) (T : End N.powerBase.K N.V) :
    (∀ A ∈ (N.action.layerAlgebra H).toSubmodule,
      A * T.restrictScalars (ZMod p) = T.restrictScalars (ZMod p) * A) ↔
    ∀ g ∈ H, N.powerBase.representation.onEnd.act g T = T := by
  constructor
  · intro h g hg
    apply (N.powerBase.representation.conjugate_fixed g T).mpr
    exact LinearMap.ext fun x => LinearMap.congr_fun (h _ (N.action.layer_mem hg)) x
  intro h
  apply N.action.centralizes_layer
  · intro a ha
    rw [← N.action.commutant_eq N.opBasis] at ha
    let c : N.action.commutant N.opBasis := ⟨a,ha⟩
    apply LinearMap.ext
    intro x
    change c.val (T x) = T (c.val x)
    rw [← C.scalars_apply,← C.scalars_apply,map_smul]
  intro g hg
  exact LinearMap.ext fun x => LinearMap.congr_fun
    ((N.powerBase.representation.conjugate_fixed g T).mp (h g hg)) x

variable (j : C.ActivePerfect) (k : (C.activeMaps j).Index)

def activeDenominator : List N.G :=
  (C.activeRoots j k).map (C.upper j.val).group.subtype

theorem activeDenominator_eq :
    listGroup (C.activeDenominator j k) =
      ((C.activeMaps j).p k).ker.map (C.upper j.val).group.subtype := by
  rw [activeDenominator,listGroup_map,C.activeRoots_eq]

def activeBlock : List (End (ZMod p) N.V) :=
  Matrix.central N.coords.endomorphisms (C.slotRows j.val)
    (N.layerRows (C.activeDenominator j k))

theorem activeBlock_iff (A : End (ZMod p) N.V) :
    A ∈ rowSpan (ZMod p) (C.activeBlock j k) ↔
      ∃ T ∈ (C.refinement.algebra (.inl (C.activeRead ⟨j,k⟩))).range,
        T.restrictScalars (ZMod p) = A := by
  rw [activeBlock,Matrix.central_iff,C.slotRows_iff,N.layerRows_span,
    C.activeDenominator_eq]
  constructor
  · rintro ⟨⟨_,⟨z,rfl⟩,rfl⟩,h⟩
    have hz := (C.centralizes_list _ _).mp h
    have hm : z ∈ (C.simpleFactor j (C.activeIndex j k)).sub.range :=
      (C.active_invariant j k z).mpr (fun x hx => hz _ ⟨x,hx,rfl⟩)
    obtain ⟨v,rfl⟩ := hm
    exact ⟨_,⟨v,rfl⟩,rfl⟩
  rintro ⟨_,⟨v,rfl⟩,rfl⟩
  let z := (C.simpleFactor j (C.activeIndex j k)).sub v
  refine ⟨⟨_,⟨z,rfl⟩,rfl⟩,(C.centralizes_list _ _).mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (C.active_invariant j k z).mp ⟨v,rfl⟩ x hx

def activeAlgebra (x : C.activeSlots) : List (End (ZMod p) N.V) :=
  C.activeBlock (C.activeRead.symm x).1 (C.activeRead.symm x).2

theorem activeAlgebra_iff (x : C.activeSlots) (A : End (ZMod p) N.V) :
    A ∈ rowSpan (ZMod p) (C.activeAlgebra x) ↔
      ∃ T ∈ (C.refinement.algebra (.inl x)).range, T.restrictScalars (ZMod p) = A := by
  rw [activeAlgebra,C.activeBlock_iff,Sigma.eta,Equiv.apply_symm_apply]

end GI.Vector.Affine.Frame.Chief

