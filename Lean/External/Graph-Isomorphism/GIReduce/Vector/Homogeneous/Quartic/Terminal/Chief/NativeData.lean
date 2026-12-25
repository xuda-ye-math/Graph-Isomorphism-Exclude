module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.ProductSlots

@[expose] public section

/-!
# Construct the local coordinates from the two slot lists

No bases of the endomorphism spaces or tensor products are supplied
as inputs. Moving positions use the standard coordinate vectors.
Nonmoving positions use the scalar coordinate of the chosen line.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.Vector.Coordinates GI.FiniteAlgebra Decompose.Effective

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

theorem both {X Y : Type} {s : List X} {t : List Y} (hs : Listing s) (ht : Listing t) :
    Listing (s.map (Sum.inl (β := Y)) ++ t.map Sum.inr) := by
  refine ⟨List.nodup_append.mpr ⟨hs.nodup.map Sum.inl_injective,
    ht.nodup.map Sum.inr_injective, ?_⟩,?_⟩
  · intro i hi j hj h
    subst j
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,_,h⟩ := List.mem_map.mp hj
    cases h
  · rintro (x|y)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,hs.full x,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨y,ht.full y,rfl⟩)

variable {p d k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] (C : N.Chief)
    (e : Basis (Fin k) (ZMod p) N.powerBase.K) (lines : ∀ j, C.NativeLines j)
    (s : List C.activeSlots) (t : List C.otherSlots) (hs : Listing s) (ht : Listing t)

def nativeSlots :
    (Join.Quartic.scheme (π := C.activePerm) (C.refined N.powerBase.K) lines).OrderedSlots := by
  let n := fun i : C.activeSlots => C.refinement.dim (.inl i)
  letI : ∀ i, NeZero (n i) :=
    fun i => ⟨((by decide : 0 < 2).trans_le (C.refinement_degree i).1).ne'⟩
  exact Join.Quartic.orderedSlots (π := C.activePerm) (C.refined N.powerBase.K) lines
    (n := n) (fun i => Pi.basisFun N.powerBase.K (Fin (n i))) _ (both hs ht)

def nativeData : C.Displayed (k := k) where
  fields := e
  lines := lines
  labels := (C.nativeSlots lines s t hs ht).labels
  order := s
  full := hs.full
  unique := hs.nodup
  rank i := C.refinement.dim (.inl i) * C.refinement.dim (.inl i)
  linear i := (Pi.basisFun N.powerBase.K (Fin (C.refinement.dim (.inl i)))).end.reindex
    finProdFinEquiv

end GI.Vector.Affine.Frame.Chief
