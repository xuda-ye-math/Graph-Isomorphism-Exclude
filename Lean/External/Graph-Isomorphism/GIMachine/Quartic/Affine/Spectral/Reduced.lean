module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Spectral

@[expose] public section

/-!
# Reducedness of the algebra used by the ambient split

The native commuting algebra is a product of fields. Its faithful
image remains reduced, including when the ambient representation
contains multiple copies of a native eigenspace. The equivalence
below certifies the split cost and is never supplied as an input.
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral

open Module GI.FiniteAlgebra

open GI.Vector.Coordinates GI.Vector.Affine.Frame GI.ChiefStep
open Isotropic Decompose Decompose.Effective Decompose.Effective.Spectrum

private theorem reduced_ambient {K G U X R : Type} [Field K] [Finite K] [Group G]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    {L H : Subgroup G} [L.Normal] [H.Normal] [Fintype (sectionGroup L H)]
    {ρ : LinearRight K G U} {f : End K X →ₐ[K] End K U}
    (A : ChiefSection.Action ρ L H f) (h : ChiefStep L H) (hf : Function.Injective f)
    {r : ℕ} [Fact r.Prime] (B : Isotropic.Chief A.τ r)
    [Fintype R] [DecidableEq R] (b : Basis R K U) (Q : sectionGroup L H → Matrix R R K)
    (hQ : ∀ i, ∃ c : Kˣ, Q i = LinearMap.toMatrixAlgEquiv b ((c : K) • f (lift A.τ i)))
    (xs : List (sectionGroup L H)) (hx : Listing xs) (ys : List R) (hy : Listing ys) :
    IsReduced (algebra (family ys r Q)) := by
  let _ := section_normal (B := L) (U := H)
  have : Nontrivial (sectionGroup L H) :=
    (sectionGroup L H).nontrivial_iff_ne_bot.mpr h.section_minimal.nontrivial
  have : Nontrivial X := B.nontrivial
  choose c hc using hQ
  let a := finBasis K X
  let M := fun i => LinearMap.toMatrixAlgEquiv a (lift A.τ i)
  let rs := List.finRange (finrank K X)
  have hr : Listing rs := ⟨List.nodup_finRange _,List.mem_finRange⟩
  let D := familyEmbedding f a b hf r (lift A.τ) M Q rs ys hr hy (fun i => rfl) c hc
  obtain ⟨_,_,W,_,he⟩ := chief_product A h B a M (fun i => rfl) xs hx rs hr
  let E := (coordinates (fourBasis a) W.b (family rs r M) he).trans D.transfer
  exact isReduced_of_injective E.symm E.symm.injective

open scoped Classical

set_option maxHeartbeats 600000 in
theorem profiles_reduced {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} [Nontrivial N.V] (C : N.Chief)
    (j : C.otherSlots) (ha : 2 ≤ C.nativeDim j.val) :
    IsReduced (algebra (C.profiles j ha)) := by
  let _ : Fintype (C.quotientSlot j.val) := Fintype.ofFinite _
  have : Fact (Nat.minFac (C.nativeDim j.val ^ 2)).Prime := ⟨(C.section_exponent j ha).1⟩
  have hx : Listing (C.slotOrder j.val) := ChiefSection.Order.listing _ _ _ _
  exact reduced_ambient (C.nativeAction j.val ha) (C.step j.val) (C.native_injective j.val)
    (C.section_model j ha) N.ambientBasis (C.slotMatrix j.val ha)
    (C.slotMatrix_project j.val ha) (C.slotOrder j.val) hx N.ambientRows N.ambientRows_spec

end GI.RAM.Quartic.Spectral

